"""
Zero-float rigorous verification (Layer 1, AST (0,0,0)) for:
  Exact-Threshold Resolution of the Milman, Barthe-Koldobsky (2003),
  and Konig Minimal Slab Conjectures for the Real Cube and Complex Polydisc
  (AIM Problem 1.48).

Uses exclusively exact Python integers, fractions.Fraction, and python-flint
outward-rounded Arb/Acb ball arithmetic (flint.arb, flint.acb).
Zero float literals, zero float() calls, and zero floating-point library
imports (AST = (0, 0, 0)).
"""

from fractions import Fraction
import ast
import json
from pathlib import Path
import sys
from flint import arb, acb, ctx

ctx.dps = 35


def q_to_arb(q: Fraction) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def iv(lo: arb, hi: arb) -> arb:
    assert lo.lower() <= hi.upper(), f"Invalid interval: {lo} > {hi}"
    return lo.union(hi)


def q_iv(lo: Fraction, hi: Fraction) -> arb:
    return iv(q_to_arb(lo), q_to_arb(hi))


def assert_unit_interior(y: arb, label: str) -> None:
    one = arb(1)
    assert y.lower() > -one and y.upper() < one, f"|y|<1 violated at {label}: {y}"


def sinc_ball(x: arb) -> arb:
    """Rigorous Arb enclosure of sin(x)/x for x >= 0 (safe at x = 0)."""
    small = arb(1) / arb(2)
    if x.upper() <= small:
        x2 = x * x
        lo = arb(1) - x2 / arb(6)
        hi = arb(1) - x2 / arb(6) + (x2 * x2) / arb(120)
        return iv(lo.lower(), hi.upper())
    return x.sin() / x


def sinc_prime_ball(x: arb) -> arb:
    """Rigorous Arb enclosure of d/dx(sin(x)/x) for x >= 0."""
    small = arb(1) / arb(2)
    if x.upper() <= small:
        lo = -x / arb(3)
        hi = -x / arb(3) + (x ** 3) / arb(30)
        return iv(lo.lower(), hi.upper())
    return (x * x.cos() - x.sin()) / (x * x)


def bessel_j_mvt(n: int, x: arb) -> arb:
    """
    Rigorous MVT enclosure of J_n(x) for integer n >= 1:
    Since J_n'(t) = (J_{n-1}(t) - J_{n+1}(t)) / 2 and |J_k(t)| <= 1 for all k in Z, t in R,
    we have |J_n'(t)| <= 1 everywhere, hence J_n(x) in J_n(mid(x)) +/- rad(x).
    """
    m = x.mid()
    r = x.rad()
    val_m = m.bessel_j(arb(n))
    return iv(val_m.lower() - r, val_m.upper() + r)


def jinc_ball(x: arb) -> arb:
    """Rigorous Arb enclosure of 2*J_1(x)/x for x >= 0 (safe at x = 0)."""
    small = arb(1) / arb(2)
    if x.upper() <= small:
        x2 = x * x
        lo = arb(1) - x2 / arb(8)
        hi = arb(1) - x2 / arb(8) + (x2 * x2) / arb(192)
        return iv(lo.lower(), hi.upper())
    return (arb(2) * bessel_j_mvt(1, x)) / x


def jinc_prime_ball(x: arb) -> arb:
    """Rigorous Arb enclosure of d/dx(2*J_1(x)/x) = -2*J_2(x)/x for x >= 0."""
    small = arb(1) / arb(2)
    if x.upper() <= small:
        lo = -x / arb(4)
        hi = -x / arb(4) + (x ** 3) / arb(48)
        return iv(lo.lower(), hi.upper())
    return -(arb(2) * bessel_j_mvt(2, x)) / x


def riemann_sum_upper(fn, lo: arb, hi: arb, n_steps: int) -> arb:
    """Rigorous upper bound for int_lo^hi fn(x) dx via Arb interval Riemann sum."""
    h = (hi - lo) / arb(n_steps)
    acc = arb(0)
    for k in range(n_steps):
        a = lo + arb(k) * h
        b = lo + arb(k + 1) * h
        box = iv(a, b)
        val = fn(box)
        acc += val.upper() * h
    return acc


def real_env_upper(M: arb, s2_min: arb, x_box: arb) -> arb:
    """
    Rigorous upper bound for sup_{s in (0, M]} |sinc(s x)|^{s2/s^2} on x_box >= pi/M:
      max(exp(-s2_min * x^2 / 6), min(11/50, 1/(M*x))^{s2_min / M^2}).
    """
    x_lo = x_box.lower()
    g = (-s2_min * x_lo * x_lo / arb(6)).exp()
    c11 = arb(11) / arb(50)
    inv_mx = arb(1) / (M * x_lo)
    base = c11.min(inv_mx)
    b_up = base.upper()
    p_lo = (s2_min / (M * M)).lower()
    assert b_up > arb(0) and b_up < arb(1)
    assert p_lo > arb(0)
    t_term = b_up ** p_lo
    return g.upper().max(t_term.upper())


def complex_env_upper(M: arb, s2_min: arb, r_box: arb) -> arb:
    """
    Rigorous upper bound for sup_{s in (0, M]} |2 J_1(s r)/(s r)|^{s2/s^2} on r_box >= j_{1,1}/M:
      max(exp(-s2_min * r^2 / 8), min(7/50, 81/(50*(M*r)^(3/2)))^{s2_min / M^2}).
    """
    r_lo = r_box.lower()
    g = (-s2_min * r_lo * r_lo / arb(8)).exp()
    c7 = arb(7) / arb(50)
    mr = M * r_lo
    nich = (arb(81) / arb(50)) / (mr * mr.sqrt())
    base = c7.min(nich)
    b_up = base.upper()
    p_lo = (s2_min / (M * M)).lower()
    assert b_up > arb(0) and b_up < arb(1)
    assert p_lo > arb(0)
    t_term = b_up ** p_lo
    return g.upper().max(t_term.upper())


def acb_sinc(z: acb) -> acb:
    return z.sin() / z


def acb_jinc(z: acb) -> acb:
    return (acb(2) * z.bessel_j(acb(1))) / z


# ============================================================================
# CERTIFICATE A: Exact Thresholds, AIM Typo Diagnosis, and Log-Concave Barrier
# ============================================================================

def certify_constants_and_barrier() -> dict:
    sqrt2 = arb(2).sqrt()
    t_R = arb(2) * (sqrt2 - arb(1))
    assert t_R.lower() > arb(3) / arb(4)
    assert t_R.upper() < arb(83) / arb(100)
    resid_R = t_R * t_R + arb(4) * t_R - arb(4)
    assert abs(resid_R).upper() < arb(1) / arb(10**30)

    pi = arb.pi()

    def F_complex(t: arb) -> arb:
        sq = (arb(2) - t * t).sqrt()
        arg = t * sq
        assert_unit_interior(arg, "F_complex arcsin")
        return (arb(2) * t * t - arb(1)) * arg.asin() + t * (t * t + arb(1)) * sq - pi * t * t

    def F_prime(t: arb) -> arb:
        sq = (arb(2) - t * t).sqrt()
        c_arg = arb(1) - t * t
        assert_unit_interior(c_arg, "F_prime arccos")
        return arb(4) * t * c_arg.acos() + arb(4) * t * t * sq - arb(2) * pi * t

    t_C_lo = arb(8671146218586029) / arb(10**16)
    t_C_hi = arb(8671146218586030) / arb(10**16)
    assert F_complex(t_C_lo).upper() < arb(0)
    assert F_complex(t_C_hi).lower() > arb(0)

    lo_m = arb(4) / arb(5)
    hi_m = arb(99) / arb(100)
    for k in range(40):
        a = lo_m + arb(k) * (hi_m - lo_m) / arb(40)
        b = lo_m + arb(k + 1) * (hi_m - lo_m) / arb(40)
        assert F_prime(iv(a, b)).lower() > arb(0), f"F' not > 0 on [{a}, {b}]"
    t_C = iv(t_C_lo, t_C_hi)

    sq_c = (arb(2) - t_C * t_C).sqrt()
    arg_c = t_C * sq_c
    assert_unit_interior(arg_c, "AIM typo check")
    aim_typo_val = (
        t_C * (t_C * t_C - arb(1)) * sq_c
        + (arb(2) * t_C * t_C - arb(1)) * arg_c.asin()
        - pi * t_C * t_C
    )
    assert aim_typo_val.upper() < -arb(19) / arb(10)

    j11_lo = arb(38317059702075) / arb(10**13)
    j11_hi = arb(38317059702076) / arb(10**13)
    assert j11_lo.bessel_j(arb(1)).lower() > arb(0)
    assert j11_hi.bessel_j(arb(1)).upper() < arb(0)
    j11 = iv(j11_lo, j11_hi)

    # Certify zeros j_{1,1} .. j_{1,15} of J_1(x) for piecewise holomorphic integration
    j1_zero_brackets = [
        (38317059702075, 38317059702076, 13),
        (70155866698156, 70155866698157, 13),
        (101734681350627, 101734681350628, 13),
        (133236919363142, 133236919363143, 13),
        (164706300508776, 164706300508777, 13),
        (196158585104682, 196158585104683, 13),
        (227600843805927, 227600843805928, 13),
        (259036720876183, 259036720876184, 13),
        (290468285349168, 290468285349169, 13),
        (321896799109744, 321896799109745, 13),
        (353323075500838, 353323075500839, 13),
        (384747662347716, 384747662347717, 13),
        (416170942128144, 416170942128145, 13),
        (447593189976528, 447593189976529, 13),
        (479014608871854, 479014608871855, 13),
    ]
    j1_zeros = []
    for idx_z, (zl, zh, dec) in enumerate(j1_zero_brackets):
        zlo = arb(zl) / arb(10**dec)
        zhi = arb(zh) / arb(10**dec)
        if idx_z % 2 == 0:
            assert zlo.bessel_j(arb(1)).lower() > arb(0)
            assert zhi.bessel_j(arb(1)).upper() < arb(0)
        else:
            assert zlo.bessel_j(arb(1)).upper() < arb(0)
            assert zhi.bessel_j(arb(1)).lower() > arb(0)
        j1_zeros.append(iv(zlo, zhi))

    barrier_witnesses = {}
    for d in (1, 2, 3, 4):
        t_w = arb(d + 2) / arb(d + 3) + arb(1) / arb(100)
        u = arb(1) / arb(5)

        def lower_gamma_int(k: int, z: arb) -> arb:
            fact = 1
            s = arb(0)
            for j in range(k):
                if j > 0:
                    fact *= j
                s += (z ** j) / arb(fact)
            return arb(fact) * (arb(1) - (-z).exp() * s)

        gd = lower_gamma_int(d, u)
        gd2 = lower_gamma_int(d + 2, u)
        R = ((arb(d) / arb(d + 2)) * (u * u) * gd / gd2).sqrt()
        assert t_w.upper() < R.lower()
        prob = lower_gamma_int(d, u * t_w / R) / gd
        deficit = (t_w ** d) - prob
        assert deficit.lower() > arb(0), f"Log-concave barrier witness failed for d={d}"
        barrier_witnesses[f"d={d}"] = str(deficit.lower())

    return {
        "t_R": t_R,
        "t_C": t_C,
        "j11": j11,
        "j1_zeros": j1_zeros,
        "aim_typo_upper": str(aim_typo_val.upper()),
        "barrier_witnesses": barrier_witnesses,
    }


# ============================================================================
# CERTIFICATE B: Real Cube [-1, 1]^n — All 4 Regimes (Theorem 2)
# ============================================================================

def certify_real_cube(t_R: arb) -> dict:
    pi = arb.pi()
    tol_int = arb(1) / arb(10**6)

    # B0. Certify Lemma R-Env and Lipschitz derivative bound |sinc'(u)| <= 1/2
    c11 = arb(11) / arb(50)
    u_hi = arb(50) / arb(11)
    for k in range(80):
        a = pi + arb(k) * (u_hi - pi) / arb(80)
        b = pi + arb(k + 1) * (u_hi - pi) / arb(80)
        assert abs(sinc_ball(iv(a, b))).upper() < c11
    # |sinc'(u)| <= 1/u + 1/u^2 <= 5/16 < 1/2 for u >= 4; certify on [0, 4]
    for k in range(200):
        a = arb(k) * arb(4) / arb(200)
        b = arb(k + 1) * arb(4) / arb(200)
        assert abs(sinc_prime_ball(iv(a, b))).upper() < arb(1) / arb(2)

    # B1. Regime R1: a_1 <= M0 = 13/20 = 0.65
    M0 = arb(13) / arb(20)
    p0 = arb(1) / (M0 * M0)
    X_lobe = pi / t_R
    X_zero = pi / M0
    X_max = arb(22)
    assert (M0 * X_lobe).upper() < pi.lower()

    eps = arb(1) / arb(10)
    I_pos_0 = t_R * (eps - (t_R * t_R + arb(1)) * (eps ** 3) / arb(18))
    I_pos_1 = acb.integral(
        lambda z, a: ((acb(t_R) * z).sin() / z) * (acb_sinc(acb(M0) * z) ** acb(p0)),
        acb(eps),
        acb(X_lobe.lower()),
        rel_tol=tol_int,
    ).real
    I_pos = (arb(2) / pi) * (I_pos_0 + I_pos_1)

    I_neg1 = (arb(2) / pi) * acb.integral(
        lambda z, a: (-(acb(t_R) * z).sin() / z) * (-z * z / acb(6)).exp(),
        acb(X_lobe.lower()),
        acb(X_zero.upper()),
        rel_tol=tol_int,
    ).real

    T_far = (arb(2) / pi) * (
        (arb(3) / (X_max * X_max)) * (-X_max * X_max / arb(6)).exp()
        + arb(1) / (p0 * ((M0 * X_max) ** p0))
    )
    s_cut = (pi / X_max).lower()
    tail_small = (arb(2) / pi) * riemann_sum_upper(
        lambda x: (abs((t_R * x).sin()) / x) * (-x.lower() * x.lower() / arb(6)).exp(),
        X_zero.lower(),
        X_max,
        200,
    )
    worst_tail = tail_small + T_far

    Ns = 30
    hs = (M0 - s_cut) / arb(Ns)
    for j in range(Ns):
        sa = s_cut + arb(j) * hs
        sb = s_cut + arb(j + 1) * hs
        S_box = iv(sa, sb)
        p_lo = (arb(1) / (sb * sb)).lower()

        def fn_s_tail(x: arb) -> arb:
            u = S_box * x
            if u.upper() <= pi.lower():
                fac = (-x.lower() * x.lower() / arb(6)).exp().upper()
            else:
                sc_up = abs(sinc_ball(u)).upper().min(arb(1))
                fac = sc_up ** p_lo
            return (abs((t_R * x).sin()) / x).upper() * fac

        tot_j = (arb(2) / pi) * riemann_sum_upper(fn_s_tail, X_zero.lower(), X_max, 220) + T_far
        if tot_j.upper() > worst_tail.upper():
            worst_tail = tot_j

    LB_R1 = I_pos - I_neg1 - worst_tail
    margin_R1 = (LB_R1 - t_R).lower()
    assert margin_R1 > arb(0), f"Regime R1 failed: margin={margin_R1}"

    # B2. Regime R2: a_1 in [13/20, 97/100] and a_2 <= 9/20 = 0.45
    # Exact midpoint acb.integral on [0, X0] + certified Lipschitz error Delta * sqrt(3/(2*pi*s2_min))!
    # 64 boxes of width 1/200 (Delta = 1/400) for [13/20, 97/100]
    # Wait: near a_1 = 97/100, s2_min = 0.0591, so use narrower width 1/400 on [85/100, 97/100]!
    r2_intervals = [
        (Fraction(13, 20) + Fraction(j, 200), Fraction(13, 20) + Fraction(j + 1, 200))
        for j in range(40)
    ]  # [0.65, 0.85]
    r2_intervals += [
        (Fraction(17, 20) + Fraction(j, 800), Fraction(17, 20) + Fraction(j + 1, 800))
        for j in range(96)
    ]  # [0.85, 0.97]
    M2_cap = Fraction(9, 20)
    min_margin_R2 = arb(1)
    min_box_R2 = ""
    X_max_R2 = arb(24)

    for j, (u_lo_q, u_hi_q) in enumerate(r2_intervals):
        u_lo = q_to_arb(u_lo_q)
        u_hi = q_to_arb(u_hi_q)
        a1_mid = (u_lo + u_hi) / arb(2)
        delta_a = (u_hi - u_lo) / arb(2)
        s2_min = arb(1) - u_hi * u_hi
        s2_max = arb(1) - u_lo * u_lo
        assert s2_min.lower() > arb(0)
        M = q_to_arb(M2_cap).min(s2_max.sqrt().upper())
        X0 = (pi / M).lower()
        p_hi = (s2_max / (M * M)).upper()

        # Split [0, X0] at zeros of sin(t_R x) and sin(a1_mid x), keeping a tiny collar eps=1/10 at 0
        # and stopping strictly below X0 by eps_end = 1/100 (since integrand >= -g_up near X0, bound [X0-eps_end, X0] directly!)
        eps_r2 = arb(1) / arb(10)
        eps_end = arb(1) / arb(50)
        X0_safe = X0 - eps_end
        # Collect interior sign-change breakpoints in (eps_r2, X0_safe)
        assert (arb(10) * pi).lower() > (t_R * X0_safe).upper()
        assert (arb(10) * pi).lower() > (a1_mid * X0_safe).upper()
        bps = [eps_r2, X0_safe]
        for k_z in range(1, 10):
            z1 = (arb(k_z) * pi / t_R).mid()
            if z1 > eps_r2 and z1 < X0_safe:
                bps.append(z1)
            z2 = (arb(k_z) * pi / a1_mid).mid()
            if z2 > eps_r2 and z2 < X0_safe:
                bps.append(z2)
        bps.sort(key=lambda v: v.mid())
        clean_bps = [bps[0]]
        for v in bps[1:]:
            if v > clean_bps[-1]:
                clean_bps.append(v)

        # Piece [0, eps_r2]: K(a1_mid, t_R; x) >= t_R * (1 - t_R^2 x^2/6) * (1 - a1_mid^2 x^2/6)
        #   >= t_R * (1 - (t_R^2 + a1_mid^2) x^2 / 6), and sinc(M x)^{p_hi} >= 1 - s2_max x^2 / 6.
        # Product >= t_R * (1 - (t_R^2 + a1_mid^2 + s2_max) x^2 / 6).
        c_quad = (t_R * t_R + a1_mid * a1_mid + s2_max) / arb(6)
        acc_main = t_R * (eps_r2 - c_quad * (eps_r2 ** 3) / arb(3))

        # Smooth pieces on [eps_r2, X0_safe]:
        for idx_p in range(len(clean_bps) - 1):
            xa = clean_bps[idx_p]
            xb = clean_bps[idx_p + 1]
            x_mid = (xa + xb) / arb(2)
            K_mid = (t_R * sinc_ball(t_R * x_mid)) * sinc_ball(a1_mid * x_mid)
            if K_mid.lower() >= arb(0):
                val_p = acb.integral(
                    lambda z, a: ((acb(t_R) * z).sin() / z)
                    * acb_sinc(acb(a1_mid) * z)
                    * (acb_sinc(acb(M) * z) ** acb(p_hi)),
                    acb(xa),
                    acb(xb),
                    rel_tol=tol_int,
                ).real
                acc_main += val_p.lower()
            elif K_mid.upper() <= arb(0):
                val_p = acb.integral(
                    lambda z, a: ((acb(t_R) * z).sin() / z)
                    * acb_sinc(acb(a1_mid) * z)
                    * (-acb(s2_min) * z * z / acb(6)).exp(),
                    acb(xa),
                    acb(xb),
                    rel_tol=tol_int,
                ).real
                acc_main += val_p.lower()
            else:
                assert (xb - xa).upper() < arb(1) / arb(10**6)
                acc_main -= (xb - xa).upper()

        # Collar [X0_safe, X0]: |K| <= 1/(a1_mid * X0_safe^2), prod <= exp(-s2_min * X0_safe^2 / 6)
        collar_err = eps_end * (arb(1) / (a1_mid * X0_safe * X0_safe)) * (-s2_min * X0_safe * X0_safe / arb(6)).exp()
        zero_err_r2 = arb(len(clean_bps)) / arb(10**11)
        main_lb = (arb(2) / pi) * (acc_main - collar_err - zero_err_r2)

        # Lipschitz error on [0, X0] for a_1 in [u_lo, u_hi]: <= delta_a * sqrt(3 / (2 * pi * s2_min))
        lip_err = delta_a * (arb(3) / (arb(2) * pi * s2_min)).sqrt()

        # Tail [X0, X_max_R2] + analytic far tail [X_tail_start, infty)
        A1_box = iv(u_lo, u_hi)
        tail_mid = arb(0)
        if X0 < X_max_R2:
            def fn_r2_tail(x: arb) -> arb:
                K_abs = abs((t_R * sinc_ball(t_R * x)) * sinc_ball(A1_box * x))
                return K_abs * real_env_upper(M, s2_min, x)

            tail_mid = (arb(2) / pi) * riemann_sum_upper(fn_r2_tail, X0, X_max_R2, 120)
            X_tail_start = X_max_R2
        else:
            X_tail_start = X0

        p_lo = (s2_min / (M * M)).lower()
        T_r2 = (arb(2) / (pi * u_lo)) * (
            (arb(3) / (s2_min * (X_tail_start ** 3))) * (-s2_min * X_tail_start * X_tail_start / arb(6)).exp()
            + arb(1) / ((p_lo + arb(1)) * (M ** p_lo) * (X_tail_start ** (p_lo + arb(1))))
        )
        lb_box = main_lb - lip_err - tail_mid - T_r2
        m_box = (lb_box - t_R).lower()
        assert m_box > arb(0), f"Regime R2 failed on box {j} [{u_lo_q}, {u_hi_q}]: margin={m_box}"
        if m_box < min_margin_R2:
            min_margin_R2 = m_box
            min_box_R2 = f"[{u_lo_q}, {u_hi_q}]"

    # B3. Regime R3: a_1 in [97/100, 1)
    a1_cut = arb(97) / arb(100)
    lhs_R3 = arb(512) * t_R * ((a1_cut - t_R) ** 3)
    rhs_R3 = arb(9) * (arb(1) - a1_cut) * ((arb(1) + a1_cut) ** 2)
    margin_R3 = (lhs_R3 - rhs_R3).lower()
    assert margin_R3 > arb(0), f"Regime R3 failed: margin={margin_R3}"

    # B4. Regime R4: a_1 >= 13/20, a_2 >= 9/20, a_1 >= a_2, a_1^2 + a_2^2 <= 1
    assert 9 * 128 < 34 * 34
    assert 26 * 26 < 9 * 128

    def Q_real(a1: arb, a2: arb) -> arb:
        return (
            arb(4) * (arb(1) - t_R) * a1 * a2
            - (a1 + a2 - t_R) ** 2
            - (arb(1) - a1 * a1 - a2 * a2) / arb(3)
        )

    c1 = Q_real(arb(13) / arb(20), arb(9) / arb(20))
    c2 = Q_real(arb(13) / arb(20), arb(13) / arb(20))
    a1_arc_hi = (arb(1) - (arb(9) / arb(20)) ** 2).sqrt()
    c3 = Q_real(a1_arc_hi, arb(9) / arb(20))
    assert c1.lower() > arb(0)
    assert c2.lower() > arb(0)
    assert c3.lower() > arb(0)
    inv_sq2 = arb(1) / arb(2).sqrt()
    c_eq = Q_real(inv_sq2, inv_sq2)
    assert abs(c_eq).upper() < arb(1) / arb(10**30)
    assert (a1_arc_hi - arb(9) / arb(20)).upper() < t_R.lower()
    assert (arb(13) / arb(20) + arb(9) / arb(20)).lower() > t_R.upper()

    return {
        "R1_margin_lower": str(margin_R1),
        "R1_s_boxes": Ns,
        "R2_boxes": len(r2_intervals),
        "R2_min_margin_lower": str(min_margin_R2),
        "R2_min_margin_box": min_box_R2,
        "R3_margin_lower": str(margin_R3),
        "R4_corner_margins_lower": [str(c1.lower()), str(c2.lower()), str(c3.lower())],
    }


# ============================================================================
# CERTIFICATE C: Complex Polydisc D^n — All 5 Regimes (Theorem 3)
# ============================================================================

def A_complex_ball(s2: arb, eta: arb, t: arb) -> arb:
    r2 = arb(1) - s2
    a1 = (r2 * (arb(1) + eta) / arb(2)).sqrt()
    a2 = (r2 * (arb(1) - eta) / arb(2)).sqrt()
    c1 = (t * t + r2 * eta) / (arb(2) * a1 * t)
    c2 = (t * t - r2 * eta) / (arb(2) * a2 * t)
    assert_unit_interior(c1, "A_complex c1")
    assert_unit_interior(c2, "A_complex c2")
    P = arb(2) * t * t * r2 - (t ** 4) - r2 * r2 * eta * eta
    assert P.lower() > arb(0)
    sq = P.sqrt()
    return a1 * a1 * c1.acos() + a2 * a2 * c2.acos() - sq / arb(2)


def Phi0_complex_ball(s2: arb, eta: arb, t: arb) -> arb:
    pi = arb.pi()
    r2 = arb(1) - s2
    u = arb(1) - eta * eta
    c2_val = r2 * r2 * u
    c = c2_val.sqrt()
    w = t * t - r2
    P = c2_val - w * w
    assert P.lower() > arb(0)
    sq = P.sqrt()
    A = A_complex_ball(s2, eta, t)
    w_over_c = w / c
    assert_unit_interior(w_over_c, "Phi0 arcsin")
    return (
        (arb(4) * t * t * A) / (pi * c2_val)
        + arb(1) / arb(2)
        + (w * sq / c2_val + w_over_c.asin()) / pi
    )


def B_complex_ball(s2: arb, eta: arb, t: arb) -> arb:
    pi = arb.pi()
    r2 = arb(1) - s2
    c2_val = r2 * r2 * (arb(1) - eta * eta)
    w = t * t - r2
    P = c2_val - w * w
    assert P.lower() > arb(0)
    return (arb(2) * P.sqrt()) / (pi * c2_val)


def dPhi0_ds2_ball(s2: arb, eta: arb, t: arb) -> arb:
    pi = arb.pi()
    r2 = arb(1) - s2
    A = A_complex_ball(s2, eta, t)
    return (arb(4) * t * t * A) / (pi * (r2 ** 3) * (arb(1) - eta * eta))


def dPhi0_deta_ball(s2: arb, eta: arb, t: arb) -> arb:
    pi = arb.pi()
    r2 = arb(1) - s2
    u = arb(1) - eta * eta
    a1 = (r2 * (arb(1) + eta) / arb(2)).sqrt()
    a2 = (r2 * (arb(1) - eta) / arb(2)).sqrt()
    c1 = (t * t + r2 * eta) / (arb(2) * a1 * t)
    c2 = (t * t - r2 * eta) / (arb(2) * a2 * t)
    assert_unit_interior(c1, "dPhi0_deta c1")
    assert_unit_interior(c2, "dPhi0_deta c2")
    w = t * t - r2
    P = arb(2) * t * t * r2 - (t ** 4) - r2 * r2 * eta * eta
    assert P.lower() > arb(0)
    sq = P.sqrt()
    ac1 = c1.acos()
    ac2 = c2.acos()
    A = a1 * a1 * ac1 + a2 * a2 * ac2 - sq / arb(2)
    A_eta = (r2 / arb(2)) * (ac1 - ac2)
    return (arb(4) * t * t * (A_eta * u + arb(2) * eta * A) + arb(2) * eta * w * sq) / (
        pi * r2 * r2 * u * u
    )


def Phi0_centered_ball(s2: arb, eta: arb, t: arb) -> arb:
    """First-order centered MVT enclosure of Phi_0(s2, eta; t), eliminating interval dependency."""
    s2m = s2.mid()
    em = eta.mid()
    val_m = Phi0_complex_ball(s2m, em, t)
    ds = dPhi0_ds2_ball(s2, eta, t)
    de = dPhi0_deta_ball(s2, eta, t)
    return val_m + ds * (s2 - s2m) + de * (eta - em)


def dB_ds2_ball(s2: arb, eta: arb, t: arb) -> arb:
    pi = arb.pi()
    r2 = arb(1) - s2
    P = arb(2) * t * t * r2 - (t ** 4) - r2 * r2 * eta * eta
    assert P.lower() > arb(0)
    sq = P.sqrt()
    num = arb(3) * t * t * r2 - arb(2) * (t ** 4) - r2 * r2 * eta * eta
    return (arb(2) * num) / (pi * (arb(1) - eta * eta) * sq * (r2 ** 3))


def d2Phi0_deta2_arc_ball(eta: arb, t: arb) -> arb:
    pi = arb.pi()
    u = arb(1) - eta * eta
    a1 = ((arb(1) + eta) / arb(2)).sqrt()
    a2 = ((arb(1) - eta) / arb(2)).sqrt()
    c1 = (t * t + eta) / (arb(2) * a1 * t)
    c2 = (t * t - eta) / (arb(2) * a2 * t)
    assert_unit_interior(c1, "d2Phi0 c1")
    assert_unit_interior(c2, "d2Phi0 c2")
    w = t * t - arb(1)
    P = u - w * w
    assert P.lower() > arb(0)
    sq = P.sqrt()
    ac1 = c1.acos()
    ac2 = c2.acos()
    A = a1 * a1 * ac1 + a2 * a2 * ac2 - sq / arb(2)
    Ap = (ac1 - ac2) / arb(2)
    App = -(arb(2) - t * t - eta * eta) / (arb(2) * u * sq)
    Num = arb(4) * t * t * (Ap * u + arb(2) * eta * A) + arb(2) * eta * w * sq
    Num_p = arb(4) * t * t * (App * u + arb(2) * A) + arb(2) * w * (P - eta * eta) / sq
    return (Num_p * u + arb(4) * eta * Num) / (pi * (u ** 3))


def certify_complex_polydisc(t_C: arb, j11: arb, j1_zeros: list) -> dict:
    target = t_C * t_C
    c81 = arb(81) / arb(50)
    c7 = arb(7) / arb(50)
    tol_int = arb(1) / arb(10**6)

    # C0. Certify Lemma C-Env and Lipschitz bounds |J_1(u)| <= 3/5 and |2 J_2(u)/u| <= 1/3
    nich = arb(2) * j11.sqrt() * abs(j11.bessel_y(arb(1)))
    assert nich.upper() < c81, f"Nicholson bound failed: {nich}"
    u_cut = arb(52) / arb(10)
    assert (c81 / (u_cut * u_cut.sqrt())).upper() < c7
    for k in range(240):
        a = j11.lower() + arb(k) * (u_cut - j11.lower()) / arb(240)
        b = j11.lower() + arb(k + 1) * (u_cut - j11.lower()) / arb(240)
        assert abs(jinc_ball(iv(a, b))).upper() < c7
    assert (arb(3) * j11.log()).lower() > (arb(3) / arb(2) + arb(2) * c81.log()).upper()

    # Certify |J_1(u)| <= 3/5 for all u >= 0:
    # For u >= j11: |J_1(u)| <= (81/100)/sqrt(j11) < 3/5; certify on [0, j11]
    assert ((arb(81) / arb(100)) / j11.sqrt()).upper() < arb(3) / arb(5)
    for k in range(240):
        a = arb(k) * j11.upper() / arb(240)
        b = arb(k + 1) * j11.upper() / arb(240)
        assert abs(bessel_j_mvt(1, iv(a, b))).upper() < arb(3) / arb(5)

    # Certify |2 J_2(u)/u| <= 2/5 for all u >= 0:
    # For u >= 8: |J_0(u)| <= 1, |J_1(u)| <= 1 => |2 J_2(u)/u| <= (2/u)*(1 + 2/u) <= 5/16 < 2/5; certify on [0, 8]
    for k in range(300):
        a = arb(k) * arb(8) / arb(300)
        b = arb(k + 1) * arb(8) / arb(300)
        assert abs(jinc_prime_ball(iv(a, b))).upper() < arb(2) / arb(5)

    # C1. Regime C1: a_1 <= M0 = 3/5 = 0.60
    M0 = arb(3) / arb(5)
    p0 = arb(1) / (M0 * M0)
    R_lobe = j11 / t_C
    R_zero = j11 / M0
    R_max = arb(22)
    assert (M0 * R_lobe).upper() < j11.lower()

    eps = arb(1) / arb(10)
    I_pos_0 = (target / arb(4)) * (eps * eps) - (target * (target + arb(1)) / arb(64)) * (eps ** 4)
    I_pos_1 = acb.integral(
        lambda z, a: (acb(t_C) * (acb(t_C) * z).bessel_j(acb(1))) * (acb_jinc(acb(M0) * z) ** acb(p0)),
        acb(eps),
        acb(R_lobe.lower()),
        rel_tol=tol_int,
    ).real
    I_pos = I_pos_0 + I_pos_1

    I_neg1 = acb.integral(
        lambda z, a: (-(acb(t_C) * (acb(t_C) * z).bessel_j(acb(1)))) * (-z * z / acb(8)).exp(),
        acb(R_lobe.lower()),
        acb(R_zero.upper()),
        rel_tol=tol_int,
    ).real

    pref_c1 = (arb(81) / arb(100)) * t_C.sqrt()
    exp_tail = (arb(3) * p0 - arb(1)) / arb(2)
    T_c1 = pref_c1 * (
        (arb(4) / (R_max * R_max.sqrt())) * (-R_max * R_max / arb(8)).exp()
        + ((c81 / (M0 * M0.sqrt())) ** p0) / (exp_tail * (R_max ** exp_tail))
    )
    s_cut_c = (j11.lower() / R_max).lower()
    tail_small_c = riemann_sum_upper(
        lambda r: abs(t_C * bessel_j_mvt(1, t_C * r)) * (-r.lower() * r.lower() / arb(8)).exp(),
        R_zero.lower(),
        R_max,
        200,
    )
    worst_tail_c = tail_small_c + T_c1

    Ns_c = 28
    hs_c = (M0 - s_cut_c) / arb(Ns_c)
    for j in range(Ns_c):
        sa = s_cut_c + arb(j) * hs_c
        sb = s_cut_c + arb(j + 1) * hs_c
        S_box = iv(sa, sb)
        p_lo = (arb(1) / (sb * sb)).lower()

        def fn_sc_tail(r: arb) -> arb:
            u = S_box * r
            if u.upper() <= j11.lower():
                fac = (-r.lower() * r.lower() / arb(8)).exp().upper()
            else:
                jc_up = abs(jinc_ball(u)).upper().min(arb(1))
                fac = jc_up ** p_lo
            return abs(t_C * bessel_j_mvt(1, t_C * r)).upper() * fac

        tot_j = riemann_sum_upper(fn_sc_tail, R_zero.lower(), R_max, 200) + T_c1
        if tot_j.upper() > worst_tail_c.upper():
            worst_tail_c = tot_j

    LB_C1 = I_pos - I_neg1 - worst_tail_c
    margin_C1 = (LB_C1 - target).lower()
    assert margin_C1 > arb(0), f"Regime C1 failed: margin={margin_C1}"

    # C2. Regime C2: a_1 in [3/5, 993/1000] and a_2 <= 9/20 = 0.45
    # Adaptive bisection so every subinterval achieves strictly positive Arb margin!
    M2_cap = Fraction(9, 20)
    min_margin_C2 = arb(1)
    R_max_C2 = arb(20)
    boxes_C2 = 0

    def eval_c2_box(u_lo_q: Fraction, u_hi_q: Fraction) -> arb:
        u_lo = q_to_arb(u_lo_q)
        u_hi = q_to_arb(u_hi_q)
        a1_mid = (u_lo + u_hi) / arb(2)
        delta_a = (u_hi - u_lo) / arb(2)
        s2_min = arb(1) - u_hi * u_hi
        s2_max = arb(1) - u_lo * u_lo
        assert s2_min.lower() > arb(0)
        M = q_to_arb(M2_cap).min(s2_max.sqrt().upper())
        R0 = (j11.lower() / M).lower()
        p_hi = (s2_max / (M * M)).upper()

        eps_c2 = arb(1) / arb(10)
        eps_end = arb(1) / arb(50)
        R0_safe = R0 - eps_end
        assert j1_zeros[-1].lower() > (t_C * R0_safe).upper()
        assert j1_zeros[-1].lower() > (a1_mid * R0_safe).upper()
        bps = [eps_c2, R0_safe]
        for jz in j1_zeros:
            z1 = (jz / t_C).mid()
            if z1 > eps_c2 and z1 < R0_safe:
                bps.append(z1)
            z2 = (jz / a1_mid).mid()
            if z2 > eps_c2 and z2 < R0_safe:
                bps.append(z2)
        bps.sort(key=lambda v: v.mid())
        clean_bps = [bps[0]]
        for v in bps[1:]:
            if v > clean_bps[-1]:
                clean_bps.append(v)

        c_q = (target + a1_mid * a1_mid + s2_max) / arb(8)
        acc_main = (target / arb(4)) * (eps_c2 * eps_c2) - (target * c_q / arb(8)) * (eps_c2 ** 4)

        for idx_p in range(len(clean_bps) - 1):
            ra = clean_bps[idx_p]
            rb = clean_bps[idx_p + 1]
            rm = (ra + rb) / arb(2)
            Km = (t_C * (t_C * rm).bessel_j(arb(1))) * jinc_ball(a1_mid * rm)
            if Km.lower() >= arb(0):
                val_p = acb.integral(
                    lambda z, a: (acb(t_C) * (acb(t_C) * z).bessel_j(acb(1)))
                    * acb_jinc(acb(a1_mid) * z)
                    * (acb_jinc(acb(M) * z) ** acb(p_hi)),
                    acb(ra),
                    acb(rb),
                    rel_tol=tol_int,
                ).real
                acc_main += val_p.lower()
            elif Km.upper() <= arb(0):
                val_p = acb.integral(
                    lambda z, a: (acb(t_C) * (acb(t_C) * z).bessel_j(acb(1)))
                    * acb_jinc(acb(a1_mid) * z)
                    * (-acb(s2_min) * z * z / acb(8)).exp(),
                    acb(ra),
                    acb(rb),
                    rel_tol=tol_int,
                ).real
                acc_main += val_p.lower()
            else:
                assert (rb - ra).upper() < arb(1) / arb(10**6)
                acc_main -= (rb - ra).upper()

        r_col_c2 = iv(R0_safe, R0)
        collar_err = (
            eps_end
            * abs((t_C * bessel_j_mvt(1, t_C * r_col_c2)) * jinc_ball(a1_mid * r_col_c2))
            * (-s2_min * R0_safe * R0_safe / arb(8)).exp()
        )
        zero_err_c2 = arb(len(clean_bps)) / arb(10**11)
        main_lb = acc_main - collar_err - zero_err_c2
        lip_err = (arb(24) * t_C / (arb(25) * s2_min)) * delta_a

        A1_box = iv(u_lo, u_hi)
        tail_mid = arb(0)
        if R0 < R_max_C2:
            def fn_c2_tail(r: arb) -> arb:
                K_abs = abs((t_C * bessel_j_mvt(1, t_C * r)) * jinc_ball(A1_box * r))
                return K_abs * complex_env_upper(M, s2_min, r)

            tail_mid = riemann_sum_upper(fn_c2_tail, R0, R_max_C2, 100)
            R_tail_start = R_max_C2
        else:
            R_tail_start = R0

        p_lo = (s2_min / (M * M)).lower()
        pref_c2 = (arb(6561) / arb(5000)) * t_C.sqrt() / (u_lo * u_lo.sqrt())
        exp_c2 = (arb(3) * p_lo) / arb(2) + arb(1)
        T_c2 = pref_c2 * (
            (arb(4) / (s2_min * (R_tail_start ** 3))) * (-s2_min * R_tail_start * R_tail_start / arb(8)).exp()
            + ((c81 / (M * M.sqrt())) ** p_lo) / (exp_c2 * (R_tail_start ** exp_c2))
        )
        return (main_lb - lip_err - tail_mid - T_c2 - target).lower()

    min_box_C2 = ""
    stack_c2 = []
    u_cur = Fraction(3, 5)
    while u_cur < Fraction(993, 1000):
        u_nxt = min(u_cur + Fraction(1, 100), Fraction(993, 1000))
        stack_c2.append((u_cur, u_nxt, 0))
        u_cur = u_nxt
    while stack_c2:
        u_lo_q, u_hi_q, depth = stack_c2.pop()
        m_box = eval_c2_box(u_lo_q, u_hi_q)
        if m_box > arb(0):
            boxes_C2 += 1
            if m_box < min_margin_C2:
                min_margin_C2 = m_box
                min_box_C2 = f"[{u_lo_q}, {u_hi_q}]"
        else:
            assert depth < 8, f"Regime C2 failed at depth {depth} on [{u_lo_q}, {u_hi_q}]: margin={m_box}"
            u_mid_q = (u_lo_q + u_hi_q) / 2
            stack_c2.append((u_lo_q, u_mid_q, depth + 1))
            stack_c2.append((u_mid_q, u_hi_q, depth + 1))

    # C3. Regime C3: a_1 in [993/1000, 1)
    a1_c3 = arb(993) / arb(1000)
    lhs_C3 = arb(256) * t_C * ((a1_c3 - t_C) ** 3)
    rhs_C3 = arb(27) * (arb(1) - a1_c3 * a1_c3)
    margin_C3 = (lhs_C3 - rhs_C3).lower()
    assert margin_C3 > arb(0), f"Regime C3 failed: margin={margin_C3}"

    # C4A. Regime C4A: a_1 >= 3/5, a_2 >= 9/20, a_1 >= a_2, a_1^2 + a_2^2 <= 97/100
    # Exact midpoint acb.integral + certified 2-variable Lipschitz error!
    # |K2(a1,a2) - K2(a1m,a2m)| <= (t_C/5) r * (|a1-a1m| + |a2-a2m|) (since |jinc| <= 1!)
    # Integrated against exp(-s3_min r^2 / 8): <= (4 t_C / (5 s3_min)) * (delta1 + delta2)!
    # Use step 1/200 when s3_min < 0.12 (adaptive refinement!), else 1/50!
    boxes_4a = 0
    min_margin_C4A = arb(1)
    R_max_4A = arb(18)

    def eval_c4a_box(u1: Fraction, v1: Fraction, u2: Fraction, v2: Fraction, depth: int) -> arb:
        u1_a = q_to_arb(u1)
        v1_a = q_to_arb(v1)
        u2_a = q_to_arb(u2)
        v2_a = q_to_arb(v2)
        s3_min = (arb(1) - v1_a * v1_a - v2_a * v2_a).max(arb(3) / arb(100))
        s3_max = arb(1) - u1_a * u1_a - u2_a * u2_a

        # Fast-path spatial Green-Fubini lower bound (exact whenever r^2 > t_C^2 and a_1 - a_2 < t_C):
        # eta = (a_1^2 - a_2^2)/(a_1^2 + a_2^2) is increasing in a_1 and decreasing in a_2.
        r2_lo = (u1_a * u1_a + u2_a * u2_a).lower()
        delta_lo = (t_C - (v1_a - u2_a)).lower()
        if r2_lo > (target + arb(1) / arb(50)).upper() and delta_lo > arb(1) / arb(10):
            s3_b = iv(s3_min.lower(), s3_max.upper())
            e_lo = ((u1_a * u1_a - v2_a * v2_a) / (u1_a * u1_a + v2_a * v2_a)).max(arb(0)).lower()
            e_hi = ((v1_a * v1_a - u2_a * u2_a) / (v1_a * v1_a + u2_a * u2_a)).upper()
            if e_hi < arb(9) / arb(10):
                e_b = iv(e_lo, e_hi)
                r2_b = arb(1) - s3_b
                P_b = arb(2) * target * r2_b - target * target - r2_b * r2_b * e_b * e_b
                if P_b.lower() > arb(1) / arb(100):
                    a1_b = (r2_b * (arb(1) + e_b) / arb(2)).sqrt()
                    a2_b = (r2_b * (arb(1) - e_b) / arb(2)).sqrt()
                    c1_b = (target + r2_b * e_b) / (arb(2) * a1_b * t_C)
                    c2_b = (target - r2_b * e_b) / (arb(2) * a2_b * t_C)
                    wc_b = (target - r2_b) / (r2_b * (arb(1) - e_b * e_b).sqrt())
                    if (
                        abs(c1_b).upper() < arb(1)
                        and abs(c2_b).upper() < arb(1)
                        and abs(wc_b).upper() < arb(1)
                    ):
                        phi0_b = Phi0_centered_ball(s3_b, e_b, t_C)
                        B_b = B_complex_ball(s3_b, e_b, t_C)
                        del_b = t_C - (a1_b - a2_b)
                        if del_b.lower() > arb(0):
                            excess_b = (phi0_b - B_b * del_b * del_b).max(arb(0))
                            C4_rem = (excess_b / (del_b ** 4)) * (s3_b * s3_b / arb(2))
                            u_ch = (arb(2) * del_b.lower() * del_b.lower()) / s3_max
                            if u_ch.lower() > arb(1):
                                u_lo = u_ch.lower()
                                ch_rem = excess_b * (u_lo * (arb(1) - u_lo).exp())
                                rem_b = C4_rem.upper().min(ch_rem.upper())
                            else:
                                rem_b = C4_rem.upper()
                            psi_b = phi0_b - B_b * (s3_b / arb(2)) - rem_b - target
                            if psi_b.lower() > arb(0):
                                return psi_b.lower()
            # Near the high-r^2 region where Green-Fubini+Chernoff dominates, refine before Fourier
            if u1 * u1 + u2 * u2 >= Fraction(88, 100) and depth < 2:
                return -arb(1)
            if u1 * u1 + u2 * u2 >= Fraction(94, 100) and depth < 3:
                return -arb(1)

        a1m = q_to_arb((u1 + v1) / 2)
        a2m = q_to_arb((u2 + v2) / 2)
        d1 = q_to_arb((v1 - u1) / 2)
        d2 = q_to_arb((v2 - u2) / 2)
        M3 = v2_a.min(s3_max.sqrt().upper())
        R0 = (j11.lower() / M3).lower()
        p_hi = (s3_max / (M3 * M3)).upper()

        eps_4a = arb(1) / arb(10)
        eps_end = arb(1) / arb(50)
        R0_safe = R0 - eps_end
        assert j1_zeros[-1].lower() > (t_C * R0_safe).upper()
        assert j1_zeros[-1].lower() > (a1m * R0_safe).upper()
        assert j1_zeros[-1].lower() > (a2m * R0_safe).upper()
        bps = [eps_4a, R0_safe]
        for jz in j1_zeros:
            for c_par in (t_C, a1m, a2m):
                zv = (jz / c_par).mid()
                if zv > eps_4a and zv < R0_safe:
                    bps.append(zv)
        bps.sort(key=lambda v: v.mid())
        clean_bps = [bps[0]]
        for v in bps[1:]:
            if v > clean_bps[-1]:
                clean_bps.append(v)

        c_q = (target + a1m * a1m + a2m * a2m + s3_max) / arb(8)
        acc_main = (target / arb(4)) * (eps_4a * eps_4a) - (target * c_q / arb(8)) * (eps_4a ** 4)

        tol_4a = arb(1) / arb(10**4)
        for idx_p in range(len(clean_bps) - 1):
            ra = clean_bps[idx_p]
            rb = clean_bps[idx_p + 1]
            rm = (ra + rb) / arb(2)
            Km = (t_C * (t_C * rm).bessel_j(arb(1))) * jinc_ball(a1m * rm) * jinc_ball(a2m * rm)
            if Km.lower() >= arb(0):
                val_p = acb.integral(
                    lambda z, a: (acb(t_C) * (acb(t_C) * z).bessel_j(acb(1)))
                    * acb_jinc(acb(a1m) * z)
                    * acb_jinc(acb(a2m) * z)
                    * (acb_jinc(acb(M3) * z) ** acb(p_hi)),
                    acb(ra),
                    acb(rb),
                    rel_tol=tol_4a,
                ).real
                acc_main += val_p.lower()
            elif Km.upper() <= arb(0):
                val_p = acb.integral(
                    lambda z, a: (acb(t_C) * (acb(t_C) * z).bessel_j(acb(1)))
                    * acb_jinc(acb(a1m) * z)
                    * acb_jinc(acb(a2m) * z)
                    * (-acb(s3_min) * z * z / acb(8)).exp(),
                    acb(ra),
                    acb(rb),
                    rel_tol=tol_4a,
                ).real
                acc_main += val_p.lower()
            else:
                assert (rb - ra).upper() < arb(1) / arb(10**6)
                acc_main -= (rb - ra).upper()

        u1_a = q_to_arb(u1)
        u2_a = q_to_arb(u2)
        pref_4a = (arb(81**3) / arb(250000)) * t_C.sqrt() / ((u1_a * u2_a) * (u1_a * u2_a).sqrt())
        r_col_4a = iv(R0_safe, R0)
        collar_err = (
            eps_end
            * abs((t_C * bessel_j_mvt(1, t_C * r_col_4a)) * jinc_ball(a1m * r_col_4a) * jinc_ball(a2m * r_col_4a))
            * (-s3_min * R0_safe * R0_safe / arb(8)).exp()
        )
        zero_err_4a = arb(len(clean_bps)) / arb(10**11)
        acc_main = acc_main - zero_err_4a
        A1 = q_iv(u1, v1)
        A2 = q_iv(u2, v2)
        tail_mid = arb(0)
        if R0 < R_max_4A:
            def fn_4a_tail(r: arb) -> arb:
                K2_abs = abs((t_C * bessel_j_mvt(1, t_C * r)) * jinc_ball(A1 * r) * jinc_ball(A2 * r))
                return K2_abs * complex_env_upper(M3, s3_min, r)

            tail_mid = riemann_sum_upper(fn_4a_tail, R0, R_max_4A, 80)
            R_ts = R_max_4A
        else:
            R_ts = R0

        p_lo = (s3_min / (M3 * M3)).lower()
        exp_4a = (arb(3) * p_lo) / arb(2) + arb(5) / arb(2)
        T_4a = pref_4a * (
            (arb(4) / (s3_min * (R_ts ** 4) * R_ts.sqrt())) * (-s3_min * R_ts * R_ts / arb(8)).exp()
            + ((c81 / (M3 * M3.sqrt())) ** p_lo) / (exp_4a * (R_ts ** exp_4a))
        )

        # Fast-path certified Gaussian-weighted Lipschitz bound:
        # |dK2/da_j| <= (3 t_C / 5) * (2 r / 5) = (6 t_C / 25) r, int_0^infty r exp(-s3_min r^2/8) dr = 4 / s3_min.
        L_gauss = (arb(24) * t_C) / (arb(25) * s3_min)
        lip_err = L_gauss * (d1 + d2)
        base_margin = (acc_main - collar_err - tail_mid - T_4a - target).lower()
        if (base_margin - lip_err).lower() > arb(0):
            return (base_margin - lip_err).lower()

        # Tighter damped Lipschitz bound on [0, R0]:
        # Integrate |dK2/da_j(a1,a2,r)| * exp(-s3_min r^2/8) on [0, min(R0, 16)] via 48 Arb bins;
        # if R0 > 16, bound [16, R0] analytically using exp(-s3_min r^2/8) <= exp(-32 s3_min)
        # and |dK2/da1| <= (6561 sqrt(t_C)) / (2500 u1 u2^{3/2} r^2) (valid since 16 u2 >= 36/5 > j11).
        R_L_cap = arb(16)
        if R0 <= R_L_cap:
            R_L = R0
            tail_L1 = arb(0)
            tail_L2 = arb(0)
        else:
            R_L = R_L_cap
            damp_16 = (-arb(32) * s3_min).exp()
            tail_L1 = ((arb(6561) * t_C.sqrt()) / (arb(40000) * u1_a * u2_a * u2_a.sqrt())) * damp_16
            tail_L2 = ((arb(6561) * t_C.sqrt()) / (arb(40000) * u2_a * u1_a * u1_a.sqrt())) * damp_16

        def fn_L1(r: arb) -> arb:
            return (
                abs(t_C * bessel_j_mvt(1, t_C * r))
                * abs(arb(2) * bessel_j_mvt(2, A1 * r) / A1)
                * abs(jinc_ball(A2 * r))
                * (-s3_min * r * r / arb(8)).exp()
            )

        def fn_L2(r: arb) -> arb:
            return (
                abs(t_C * bessel_j_mvt(1, t_C * r))
                * abs(jinc_ball(A1 * r))
                * abs(arb(2) * bessel_j_mvt(2, A2 * r) / A2)
                * (-s3_min * r * r / arb(8)).exp()
            )

        L1_tight = riemann_sum_upper(fn_L1, arb(0), R_L, 48) + tail_L1
        L2_tight = riemann_sum_upper(fn_L2, arb(0), R_L, 48) + tail_L2
        lip_tight = L_gauss.min(L1_tight) * d1 + L_gauss.min(L2_tight) * d2
        return (base_margin - lip_tight).lower()

    # Adaptive branch-and-bound on initial 1/25 grid (refining whenever margin <= 0, max depth 4)
    stack = []
    step0 = Fraction(1, 25)
    u1 = Fraction(3, 5)
    while u1 < Fraction(88, 100):
        v1 = min(u1 + step0, Fraction(88, 100))
        u2 = Fraction(9, 20)
        while u2 < Fraction(70, 100):
            v2 = min(u2 + step0, Fraction(70, 100))
            if v1 >= u2 and (u1 * u1 + u2 * u2 <= Fraction(97, 100)):
                stack.append((u1, v1, u2, v2, 0))
            u2 = v2
        u1 = v1

    min_box_C4A = ""
    while stack:
        u1, v1, u2, v2, depth = stack.pop()
        if not (v1 >= u2 and (u1 * u1 + u2 * u2 <= Fraction(97, 100))):
            continue
        m_box = eval_c4a_box(u1, v1, u2, v2, depth)
        if m_box > arb(0):
            boxes_4a += 1
            if m_box < min_margin_C4A:
                min_margin_C4A = m_box
                min_box_C4A = f"[{u1}, {v1}] x [{u2}, {v2}]"
        else:
            assert depth < 5, f"Regime C4A failed at max depth on [{u1},{v1}]x[{u2},{v2}]: margin={m_box}"
            m1 = (u1 + v1) / 2
            m2 = (u2 + v2) / 2
            stack.append((u1, m1, u2, m2, depth + 1))
            stack.append((u1, m1, m2, v2, depth + 1))
            stack.append((m1, v1, u2, m2, depth + 1))
            stack.append((m1, v1, m2, v2, depth + 1))

    # C4B. Regime C4B: a_1 >= a_2 >= 9/20, a_1^2 + a_2^2 in [97/100, 1]
    min_d2_arc = arb(1)
    for k in range(8):
        e_box = q_iv(Fraction(k, 100), Fraction(k + 1, 100))
        d2v = d2Phi0_deta2_arc_ball(e_box, t_C).lower()
        assert d2v > arb(0), f"d2Phi0_arc failed on eta box {k}: {d2v}"
        if d2v < min_d2_arc:
            min_d2_arc = d2v

    max_C4_local = arb(0)
    min_dPsi_ds2 = arb(1)
    for i in range(4):
        s2_box = q_iv(Fraction(i, 400), Fraction(i + 1, 400))
        for k in range(8):
            e_box = q_iv(Fraction(k, 100), Fraction(k + 1, 100))
            r2_box = arb(1) - s2_box
            a1_b = (r2_box * (arb(1) + e_box) / arb(2)).sqrt()
            a2_b = (r2_box * (arb(1) - e_box) / arb(2)).sqrt()
            phi0_b = Phi0_complex_ball(s2_box, e_box, t_C)
            B_b = B_complex_ball(s2_box, e_box, t_C)
            delta_b = t_C - (a1_b - a2_b)
            assert delta_b.lower() > arb(0)
            c4_b = (phi0_b - B_b * delta_b * delta_b) / (delta_b ** 4)
            assert c4_b.upper() < arb(1), f"C4 >= 1 on local box ({i},{k}): {c4_b}"
            if c4_b.upper() > max_C4_local:
                max_C4_local = c4_b.upper()
            dpsi = (
                dPhi0_ds2_ball(s2_box, e_box, t_C)
                - B_b / arb(2)
                - (s2_box / arb(2)) * dB_ds2_ball(s2_box, e_box, t_C)
                - s2_box
            )
            assert dpsi.lower() > arb(0), f"dPsi_tilde/ds2 <= 0 on local box ({i},{k}): {dpsi}"
            if dpsi.lower() < min_dPsi_ds2:
                min_dPsi_ds2 = dpsi.lower()

    # Outer Region of C4B with adaptive subdivision if needed (max depth 3)
    boxes_4b_outer = 0
    min_margin_C4B_outer = arb(1)
    stack_4b = []
    for i in range(12):
        s2_lo_q = Fraction(i, 400)
        s2_hi_q = Fraction(i + 1, 400)
        for k in range(30):
            e_lo_q = Fraction(k, 50)
            e_hi_q = Fraction(k + 1, 50)
            if s2_hi_q <= Fraction(1, 100) and e_hi_q <= Fraction(2, 25):
                continue
            if (1 - s2_lo_q) * (1 - e_lo_q) < Fraction(81, 200):
                continue
            stack_4b.append((s2_lo_q, s2_hi_q, e_lo_q, e_hi_q, 0))

    min_box_C4B_outer = ""
    while stack_4b:
        s2_lo_q, s2_hi_q, e_lo_q, e_hi_q, depth = stack_4b.pop()
        if s2_hi_q <= Fraction(1, 100) and e_hi_q <= Fraction(2, 25):
            continue
        if (1 - s2_lo_q) * (1 - e_lo_q) < Fraction(81, 200):
            continue
        s2_b = q_iv(s2_lo_q, s2_hi_q)
        e_b = q_iv(e_lo_q, e_hi_q)
        r2_b = arb(1) - s2_b
        assert r2_b.lower() > target.upper()
        a1_b = (r2_b * (arb(1) + e_b) / arb(2)).sqrt()
        a2_b = (r2_b * (arb(1) - e_b) / arb(2)).sqrt()
        phi0_b = Phi0_centered_ball(s2_b, e_b, t_C)
        B_b = B_complex_ball(s2_b, e_b, t_C)
        delta_b = t_C - (a1_b - a2_b)
        assert delta_b.lower() > arb(0)
        C4_b = ((phi0_b - B_b * delta_b * delta_b).max(arb(0))) / (delta_b ** 4)
        psi_b = phi0_b - B_b * (s2_b / arb(2)) - C4_b * (s2_b * s2_b / arb(2)) - target
        m_b = psi_b.lower()
        if m_b > arb(0):
            boxes_4b_outer += 1
            if m_b < min_margin_C4B_outer:
                min_margin_C4B_outer = m_b
                min_box_C4B_outer = f"s3=[{s2_lo_q}, {s2_hi_q}], eta=[{e_lo_q}, {e_hi_q}]"
        else:
            assert depth < 4, f"Regime C4B outer failed at depth {depth} on s2=[{s2_lo_q},{s2_hi_q}], eta=[{e_lo_q},{e_hi_q}]: {psi_b}"
            ms = (s2_lo_q + s2_hi_q) / 2
            me = (e_lo_q + e_hi_q) / 2
            stack_4b.append((s2_lo_q, ms, e_lo_q, me, depth + 1))
            stack_4b.append((s2_lo_q, ms, me, e_hi_q, depth + 1))
            stack_4b.append((ms, s2_hi_q, e_lo_q, me, depth + 1))
            stack_4b.append((ms, s2_hi_q, me, e_hi_q, depth + 1))

    return {
        "C1_margin_lower": str(margin_C1),
        "C1_s_boxes": Ns_c,
        "C2_boxes": boxes_C2,
        "C2_min_margin_lower": str(min_margin_C2),
        "C2_min_margin_box": min_box_C2,
        "C3_margin_lower": str(margin_C3),
        "C4A_boxes": boxes_4a,
        "C4A_min_margin_lower": str(min_margin_C4A),
        "C4A_min_margin_box": min_box_C4A,
        "C4B_local_min_d2_arc": str(min_d2_arc),
        "C4B_local_min_dPsi_ds2": str(min_dPsi_ds2),
        "C4B_local_max_C4": str(max_C4_local),
        "C4B_outer_boxes": boxes_4b_outer,
        "C4B_outer_min_margin_lower": str(min_margin_C4B_outer),
        "C4B_outer_min_margin_box": min_box_C4B_outer,
    }


# ============================================================================
# CERTIFICATE D: Supercritical Transition Diagram (Theorem 4)
# ============================================================================
def certify_supercritical_transitions(t_R: arb, t_C: arb, j11: arb) -> dict:
    """
    Rigorous zero-float Arb certification of all existence, uniqueness, ordering,
    and open-interval sign assertions in Theorem 4 (real and complex supercritical
    crossings t_{2,3} < t_{2,infty} < sqrt(2)).
    """
    pi = arb.pi()
    s2 = arb(2).sqrt()
    s3 = arb(3).sqrt()
    tol_d = arb(1) / arb(10**8)

    # --- Real cubic crossing D_{2,3}^R(t) = (sqrt(2)-t)^2/2 - (3-sqrt(3)t)^3/24 on [t_R, sqrt(2)] ---
    def D23_R(t: arb) -> arb:
        u = s2 - t
        v = arb(3) - s3 * t
        return (u * u) / arb(2) - (v * v * v) / arb(24)

    def dD23_R(t: arb) -> arb:
        v = arb(3) - s3 * t
        return -(s2 - t) + (s3 / arb(8)) * (v * v)

    assert D23_R(t_R).lower() > arb(0)
    assert D23_R(s2).upper() < arb(0)
    assert dD23_R(t_R).upper() < arb(0)
    assert dD23_R(s2).lower() > arb(0)
    t23_R_lo = arb(101292) / arb(100000)
    t23_R_hi = arb(101293) / arb(100000)
    assert D23_R(t23_R_lo).lower() > arb(0)
    assert D23_R(t23_R_hi).upper() < arb(0)

    # --- Real Gaussian crossing D_{2,inf}^R(t) = erf(sqrt(3/2)*t) - 1 + (sqrt(2)-t)^2/2 ---
    s32 = (arb(3) / arb(2)).sqrt()

    def D2inf_R(t: arb) -> arb:
        u = s2 - t
        return (s32 * t).erf() - arb(1) + (u * u) / arb(2)

    def dD2inf_R(t: arb) -> arb:
        return (arb(6) / pi).sqrt() * (-arb(3) * t * t / arb(2)).exp() - (s2 - t)

    assert D2inf_R(t_R).lower() > arb(0)
    assert D2inf_R(s2).upper() < arb(0)
    assert dD2inf_R(t_R).upper() < arb(0)
    assert dD2inf_R(s2).lower() > arb(0)
    t2inf_R_lo = arb(102407) / arb(100000)
    t2inf_R_hi = arb(102408) / arb(100000)
    assert D2inf_R(t2inf_R_lo).lower() > arb(0)
    assert D2inf_R(t2inf_R_hi).upper() < arb(0)
    assert t23_R_hi.upper() < t2inf_R_lo.lower()

    # --- Complex exact 2-diagonal volume V_2^C(d_2, t) and its derivative ---
    def V2_C(t: arb) -> arb:
        arg = arb(1) - t * t
        assert_unit_interior(arg, "V2_C arccos")
        sq = (arb(2) - t * t).sqrt()
        return arb(2) * t * t - ((arb(2) * t * t - arb(1)) * arg.acos() + t * (t * t + arb(1)) * sq) / pi

    def dV2_C(t: arb) -> arb:
        arg = t / s2
        assert_unit_interior(arg, "dV2_C arccos")
        sq = (arb(2) - t * t).sqrt()
        return (arb(4) * t / pi) * (arb(2) * arg.acos() - t * sq)

    # --- Complex Gaussian crossing D_{2,inf}^C(t) = 1 - exp(-2t^2) - V_2^C(d_2, t) ---
    def D2inf_C(t: arb) -> arb:
        return arb(1) - (-arb(2) * t * t).exp() - V2_C(t)

    def dD2inf_C(t: arb) -> arb:
        return arb(4) * t * (-arb(2) * t * t).exp() - dV2_C(t)

    def D2inf_C_centered(a: arb, b: arb) -> arb:
        tm = (a + b) / arb(2)
        box = iv(a, b)
        return D2inf_C(tm) + dD2inf_C(box) * (box - tm)

    t2inf_C_lo = arb(100695) / arb(100000)
    t2inf_C_hi = arb(100696) / arb(100000)
    assert t_C.lower() >= arb(867114) / arb(1000000)
    assert D2inf_C(t_C).lower() > arb(0)
    # Certify D_{2,inf}^C > 0 on [t_C, t2inf_C_lo] via centered MVT adaptive bisection
    stack_inf_pos = [(Fraction(867114, 1000000), Fraction(100695, 100000), 0)]
    while stack_inf_pos:
        qa, qb, dep = stack_inf_pos.pop()
        if D2inf_C_centered(q_to_arb(qa), q_to_arb(qb)).lower() > arb(0):
            continue
        assert dep < 14, f"D2inf_C > 0 failed on [{qa}, {qb}]"
        qm = (qa + qb) / 2
        stack_inf_pos.append((qa, qm, dep + 1))
        stack_inf_pos.append((qm, qb, dep + 1))
    # Certify sign change and strict negative derivative on [t2inf_C_lo, t2inf_C_hi]
    assert D2inf_C(t2inf_C_lo).lower() > arb(0)
    assert D2inf_C(t2inf_C_hi).upper() < arb(0)
    assert dD2inf_C(iv(t2inf_C_lo, t2inf_C_hi)).upper() < arb(0)
    # Certify D_{2,inf}^C < 0 on [t2inf_C_hi, sqrt(2)]
    t_near_s2 = arb(1414) / arb(1000)
    stack_inf_neg = [(Fraction(100696, 100000), Fraction(1414, 1000), 0)]
    while stack_inf_neg:
        qa, qb, dep = stack_inf_neg.pop()
        if D2inf_C_centered(q_to_arb(qa), q_to_arb(qb)).upper() < arb(0):
            continue
        assert dep < 14, f"D2inf_C < 0 failed on [{qa}, {qb}]"
        qm = (qa + qb) / 2
        stack_inf_neg.append((qa, qm, dep + 1))
        stack_inf_neg.append((qm, qb, dep + 1))
    # On [1.414, sqrt(2)], V_2^C(t) >= V_2^C(1.414) > 1 - exp(-4) = V_inf^C(sqrt(2)) >= V_inf^C(t)!
    assert V2_C(t_near_s2).lower() > (arb(1) - (-arb(4)).exp()).upper()

    # --- Complex 3-diagonal crossing D_{2,3}^C(t) = V_3^C(d_3, t) - V_2^C(d_2, t) ---
    # Analytic [0, 1/10] + entire acb.integral on [1/10, 40] + Nicholson far tail on [40, infty):
    # |t J_1(t r) jinc(r/sqrt(3))^3| <= (81 sqrt(t) / (100 sqrt(r))) * (81 * 3^{3/4} / (50 r^{3/2}))^3
    # Integral on [40, infty): (81^4 * 3^{9/4} sqrt(t)) / (100 * 50^3 * 4 * 40^4)
    R_c3 = arb(40)
    assert (R_c3 / s3).lower() > j11.upper()
    assert (t_C.lower() * R_c3).lower() > j11.upper()
    c81 = arb(81) / arb(50)
    tail_pref_v3 = ((arb(81) / arb(100)) * ((c81 * (s3 ** (arb(3) / arb(2)))) ** 3)) / (arb(4) * (R_c3 ** 4))

    def V3_C_point(t_pt: arb) -> arb:
        eps3 = arb(1) / arb(10)
        lo_0 = (t_pt * t_pt / arb(4)) * (eps3 * eps3) - (t_pt * t_pt * (t_pt * t_pt + arb(1)) / arb(64)) * (eps3 ** 4)
        hi_0 = (t_pt * t_pt / arb(4)) * (eps3 * eps3)
        val_0 = iv(lo_0.lower(), hi_0.upper())
        val_mid = acb.integral(
            lambda z, a: (acb(t_pt) * (acb(t_pt) * z).bessel_j(acb(1))) * (acb_jinc(z / acb(s3)) ** 3),
            acb(eps3),
            acb(R_c3),
            rel_tol=tol_d,
        ).real
        t_err = (tail_pref_v3 * t_pt.sqrt()).upper()
        return val_0 + val_mid + iv(-t_err, t_err)

    # Exact derivative dV_3^C/dt = int_0^infty t r J_0(t r) jinc(r/sqrt(3))^3 dr
    # Tail on [40, infty): |t r J_0(t r) jinc(r/sqrt(3))^3| <= t r * (81 * 3^{3/4} / (50 r^{3/2}))^3
    # Integral on [40, infty): (2/5) * t * (81 * 3^{3/4} / 50)^3 * 40^{-5/2}
    tail_pref_dv3 = (arb(2) / arb(5)) * ((c81 * (s3 ** (arb(3) / arb(2)))) ** 3) / ((R_c3 ** 2) * R_c3.sqrt())

    def dV3_C_point(t_pt: arb) -> arb:
        eps3 = arb(1) / arb(10)
        # On [0, eps3]: J_0(t r) in [1 - t^2 r^2/4, 1], jinc(r/sqrt(3))^3 in [1 - r^2/8, 1]
        # So integrand in [t r (1 - (t^2/4 + 1/8) r^2), t r], integral in [t eps^2/2 - t(2t^2+1)eps^4/32, t eps^2/2]
        lo_0 = (t_pt * eps3 * eps3) / arb(2) - (t_pt * (arb(2) * t_pt * t_pt + arb(1)) * (eps3 ** 4)) / arb(32)
        hi_0 = (t_pt * eps3 * eps3) / arb(2)
        val_0 = iv(lo_0.lower(), hi_0.upper())
        val_main = acb.integral(
            lambda z, a: (acb(t_pt) * z * (acb(t_pt) * z).bessel_j(acb(0))) * (acb_jinc(z / acb(s3)) ** 3),
            acb(eps3),
            acb(R_c3),
            rel_tol=tol_d,
        ).real
        t_err = (tail_pref_dv3 * t_pt).upper()
        return val_0 + val_main + iv(-t_err, t_err)

    # Bound |d^2 V_3^C / dt^2| <= int_0^infty (r + t r^2) |jinc(r/sqrt(3))|^3 dr for t <= 101/100:
    # On [0, j11*sqrt(3)]: <= 4 + (101/100)*4*sqrt(2*pi); on [j11*sqrt(3), infty): Nicholson tail.
    r0_3 = j11.lower() * s3
    c_j3 = (c81 * (s3 ** (arb(3) / arb(2)))) ** 3
    t_cap = arb(101) / arb(100)
    L1_v3_coeff = (arb(4) + c_j3 * (arb(2) / arb(5)) / ((r0_3 ** 2) * r0_3.sqrt())).upper()
    assert L1_v3_coeff < arb(5)
    L2_v3 = (
        arb(4)
        + t_cap * arb(4) * (arb(2) * pi).sqrt()
        + c_j3 * ((arb(2) / arb(5)) / ((r0_3 ** 2) * r0_3.sqrt()) + t_cap * (arb(2) / arb(3)) / (r0_3 * r0_3.sqrt()))
    ).upper()

    t23_C_lo = arb(9992) / arb(10000)
    t23_C_hi = arb(9994) / arb(10000)
    # 1. Certify sign change at tight bracket endpoints [0.9992, 0.9994]
    assert (V3_C_point(t23_C_lo) - V2_C(t23_C_lo)).lower() > arb(0)
    assert (V3_C_point(t23_C_hi) - V2_C(t23_C_hi)).upper() < arb(0)
    # 2. Certify strict negative derivative on the wider collar [0.995, 1.005] over 10 subintervals
    #    (proving unique root in [0.995, 1.005], hence in [0.9992, 0.9994], and strict sign outside!)
    dD23_C_upper = -arb(1)
    for k in range(10):
        qa = Fraction(995 + k, 1000)
        qb = Fraction(996 + k, 1000)
        ta, tb = q_to_arb(qa), q_to_arb(qb)
        tm = (ta + tb) / arb(2)
        dh = (tb - ta) / arb(2)
        dv3_box = dV3_C_point(tm) + iv(-L2_v3 * dh, L2_v3 * dh)
        dv2_box = dV2_C(iv(ta, tb))
        up_k = (dv3_box - dv2_box).upper()
        assert up_k < arb(0), f"dD23_C not < 0 on [{qa}, {qb}]: {up_k}"
        if up_k > dD23_C_upper:
            dD23_C_upper = up_k
    assert t23_C_hi.upper() < t2inf_C_lo.lower()

    # 3. Certify D_{2,3}^C > 0 on [t_C, 0.995] using |dD_{2,3}^C/dt| <= 6*t
    stack_pos = [(Fraction(867114, 1000000), Fraction(995, 1000), 0)]
    c23_pos_boxes = 0
    while stack_pos:
        qa, qb, dep = stack_pos.pop()
        ta, tb = q_to_arb(qa), q_to_arb(qb)
        tm = (ta + tb) / arb(2)
        dh = (tb - ta) / arb(2)
        val_m = (V3_C_point(tm) - V2_C(tm)).lower()
        lip = arb(6) * tb * dh
        if (val_m - lip).lower() > arb(0):
            c23_pos_boxes += 1
        else:
            assert dep < 10, f"D23_C > 0 failed on [{qa}, {qb}]: {val_m - lip}"
            qm = (qa + qb) / 2
            stack_pos.append((qa, qm, dep + 1))
            stack_pos.append((qm, qb, dep + 1))

    # 4. Certify D_{2,3}^C < 0 on [1.005, sqrt(2)]
    #    On [1.410, sqrt(2)], V_2^C(t) >= V_2^C(1.410) > V_3^C(sqrt(2)) >= V_3^C(t)!
    t_hi_cut = Fraction(141, 100)
    assert V2_C(q_to_arb(t_hi_cut)).lower() > V3_C_point(s2).upper()
    stack_neg = [(Fraction(1005, 1000), t_hi_cut, 0)]
    c23_neg_boxes = 0
    while stack_neg:
        qa, qb, dep = stack_neg.pop()
        ta, tb = q_to_arb(qa), q_to_arb(qb)
        tm = (ta + tb) / arb(2)
        dh = (tb - ta) / arb(2)
        val_m = (V3_C_point(tm) - V2_C(tm)).upper()
        lip = arb(6) * tb * dh
        if (val_m + lip).upper() < arb(0):
            c23_neg_boxes += 1
        else:
            assert dep < 12, f"D23_C < 0 failed on [{qa}, {qb}]: {val_m + lip}"
            qm = (qa + qb) / 2
            stack_neg.append((qa, qm, dep + 1))
            stack_neg.append((qm, qb, dep + 1))

    return {
        "t23_R_bracket": [str(t23_R_lo), str(t23_R_hi)],
        "t2inf_R_bracket": [str(t2inf_R_lo), str(t2inf_R_hi)],
        "t23_C_bracket": [str(t23_C_lo), str(t23_C_hi)],
        "t2inf_C_bracket": [str(t2inf_C_lo), str(t2inf_C_hi)],
        "dD23_C_bracket_upper": str(dD23_C_upper),
        "D23_C_pos_boxes": c23_pos_boxes,
        "D23_C_neg_boxes": c23_neg_boxes,
    }


def ast_zero_float_audit(filepath: Path) -> tuple:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned_mods = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1
    return (float_lits, float_calls, banned_imports)


def main() -> int:
    ast_tuple = ast_zero_float_audit(Path(__file__))
    assert ast_tuple == (0, 0, 0), f"AST zero-float audit failed: {ast_tuple}"

    cert_A = certify_constants_and_barrier()
    cert_B = certify_real_cube(cert_A["t_R"])
    cert_C = certify_complex_polydisc(cert_A["t_C"], cert_A["j11"], cert_A["j1_zeros"])
    cert_D = certify_supercritical_transitions(cert_A["t_R"], cert_A["t_C"], cert_A["j11"])

    summary = {
        "ast_zero_float": list(ast_tuple),
        "t_R_interval": str(cert_A["t_R"]),
        "t_C_interval": str(cert_A["t_C"]),
        "j11_interval": str(cert_A["j11"]),
        "aim_typo_upper": cert_A["aim_typo_upper"],
        "barrier_witnesses": cert_A["barrier_witnesses"],
        "real_cube": cert_B,
        "complex_polydisc": cert_C,
        "supercritical_transitions": cert_D,
        "status": "ALL_PASS",
    }
    out_path = Path(__file__).parent / "certificates.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
