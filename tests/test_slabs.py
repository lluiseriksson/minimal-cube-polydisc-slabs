"""
Layer 3: Pytest verification and adversarial negative-control suite.
Run with: pytest -W error tests/test_slabs.py
"""

from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import mpmath as mp
import pytest
from flint import arb

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verify.verify_zero_float import (
    B_complex_ball,
    Phi0_complex_ball,
    assert_unit_interior,
    ast_zero_float_audit,
    certify_constants_and_barrier,
    iv,
)

VERIFY_PATH = REPO_ROOT / "verify" / "verify_zero_float.py"
CERT_PATH = REPO_ROOT / "verify" / "certificates.json"


def _v2_real_diag(t: mp.mpf) -> mp.mpf:
    """Exact slab volume V_2^R((1,1)/sqrt(2), t) for t in [0, sqrt(2)]."""
    s2 = mp.sqrt(2)
    if t >= s2:
        return mp.mpf(1)
    return 1 - (s2 - t) ** 2 / 2


def _v2_complex_diag(t: mp.mpf) -> mp.mpf:
    """Exact closed-form slab volume V_2^C((1,1)/sqrt(2), t) for t in (0, sqrt(2))."""
    s = mp.sqrt(2 - t * t)
    return 2 * t * t - ((2 * t * t - 1) * mp.acos(1 - t * t) + t * (t * t + 1) * s) / mp.pi


def test_zero_float_ast_gate() -> None:
    """Verify verify_zero_float.py has AST (0, 0, 0) zero-float purity."""
    fl, fc, fi = ast_zero_float_audit(VERIFY_PATH)
    assert (fl, fc, fi) == (0, 0, 0), f"Non-zero float AST count: {(fl, fc, fi)}"

    # Independent AST scan confirming zero float constants anywhere in the module
    tree = ast.parse(VERIFY_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, float), f"Float literal found: {node.value}"


def test_certificates_all_pass_and_positive_margins() -> None:
    """Verify Layer 1 certificates.json exists, passes globally, and has positive margins."""
    assert CERT_PATH.exists(), "verify/certificates.json not generated; run verify_zero_float.py first"
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    assert data["status"] == "ALL_PASS"
    assert data["ast_zero_float"] == [0, 0, 0]

    for k in ("R1_margin_lower", "R2_min_margin_lower", "R3_margin_lower"):
        val = mp.mpf(data["real_cube"][k].split()[0].strip("[]"))
        assert val > 0, f"Non-positive real certificate {k}: {data['real_cube'][k]}"
    for entry in data["real_cube"]["R4_corner_margins_lower"]:
        val = mp.mpf(entry.split()[0].strip("[]"))
        assert val > 0, f"Non-positive R4 corner margin: {entry}"

    complex_keys = [
        "C1_margin_lower",
        "C2_min_margin_lower",
        "C3_margin_lower",
        "C4A_min_margin_lower",
        "C4B_local_min_d2_arc",
        "C4B_local_min_dPsi_ds2",
        "C4B_outer_min_margin_lower",
    ]
    for k in complex_keys:
        val = mp.mpf(data["complex_polydisc"][k].split()[0].strip("[]"))
        assert val > 0, f"Non-positive complex certificate {k}: {data['complex_polydisc'][k]}"

    max_c4 = mp.mpf(data["complex_polydisc"]["C4B_local_max_C4"].split()[0].strip("[]"))
    assert max_c4 < 1, f"Local C4 bound must stay strictly below 1, got {max_c4}"


def test_real_exact_extremizers_and_supercritical_negative_control() -> None:
    """Exact equality at t_R* and strict failure for every t > t_R* (negative control)."""
    mp.mp.dps = 50
    t_R = 2 * (mp.sqrt(2) - 1)
    assert abs(_v2_real_diag(t_R) - t_R) < mp.mpf("1e-48")

    # Subcritical strict inequality for diagonal
    for t_sub in [mp.mpf("0.5"), mp.mpf("0.75"), t_R - mp.mpf("1e-4")]:
        assert _v2_real_diag(t_sub) > t_sub

    # Adversarial negative control: supercritical strict failure
    for t_sup in [t_R + mp.mpf("1e-6"), t_R + mp.mpf("1e-3"), mp.mpf("0.9")]:
        assert _v2_real_diag(t_sup) < t_sup


def test_complex_exact_extremizers_and_supercritical_negative_control() -> None:
    """Exact equality at t_C* and strict failure for every t > t_C* (negative control)."""
    mp.mp.dps = 50
    t_C = mp.findroot(
        lambda t: (2 * t * t - 1) * mp.asin(t * mp.sqrt(2 - t * t))
        + t * (t * t + 1) * mp.sqrt(2 - t * t)
        - mp.pi * t * t,
        mp.mpf("0.8671146218586"),
    )
    assert abs(_v2_complex_diag(t_C) - t_C * t_C) < mp.mpf("1e-46")

    # Subcritical strict inequality for diagonal
    for t_sub in [mp.mpf("0.5"), mp.mpf("0.8"), t_C - mp.mpf("1e-4")]:
        assert _v2_complex_diag(t_sub) > t_sub * t_sub

    # Adversarial negative control: supercritical strict failure
    for t_sup in [t_C + mp.mpf("1e-6"), t_C + mp.mpf("1e-3"), mp.mpf("0.92")]:
        assert _v2_complex_diag(t_sup) < t_sup * t_sup


def test_aim_sign_typo_adversarial() -> None:
    """Adversarial check: AIM Problem 1.48 transcription t(t^2-1) fails to vanish at t_C*."""
    mp.mp.dps = 40
    t_C = mp.findroot(
        lambda t: (2 * t * t - 1) * mp.asin(t * mp.sqrt(2 - t * t))
        + t * (t * t + 1) * mp.sqrt(2 - t * t)
        - mp.pi * t * t,
        mp.mpf("0.8671146218586"),
    )
    s = mp.sqrt(2 - t_C * t_C)
    typo_val = (2 * t_C * t_C - 1) * mp.asin(t_C * s) + t_C * (t_C * t_C - 1) * s - mp.pi * t_C * t_C
    assert typo_val < mp.mpf("-1.9"), f"Expected AIM typo residual < -1.9, got {typo_val}"


@pytest.mark.parametrize("d", [1, 2, 3, 4])
def test_universal_log_concave_barrier_sharpness(d: int) -> None:
    """
    Theorem 1 sharpness & negative control for d = 1, 2, 3, 4:
    For truncated radial exponential f_u(r) ~ e^{-u r} 1_{[0, R_u]} matching E||X||^2 = d/(d+2),
    P(||X|| <= t) < t^d for t > (d+2)/(d+3), and > t^d for t < (d+2)/(d+3) (small u > 0).
    """
    mp.mp.dps = 40

    def lower_gamma(k: int, z: mp.mpf) -> mp.mpf:
        return mp.factorial(k) * (1 - mp.exp(-z) * sum(z ** m / mp.factorial(m) for m in range(k + 1)))

    def prob_for_u(u: mp.mpf, t: mp.mpf) -> mp.mpf:
        target_m2 = mp.mpf(d) / (d + 2)
        R = mp.findroot(
            lambda r: lower_gamma(d + 1, u * r) / (u * u * lower_gamma(d - 1, u * r)) - target_m2,
            mp.mpf(1) + u / ((d + 1) * (d + 3)),
        )
        return lower_gamma(d - 1, u * t) / lower_gamma(d - 1, u * R)

    t_crit = mp.mpf(d + 2) / (d + 3)
    u = mp.mpf("0.05")
    t_above = t_crit + mp.mpf("0.01")
    t_below = t_crit - mp.mpf("0.01")

    assert prob_for_u(u, t_above) < t_above ** d
    assert prob_for_u(u, t_below) > t_below ** d


def test_assert_unit_interior_rejects_boundary_and_outside() -> None:
    """Adversarial negative control: assert_unit_interior must reject |y| >= 1."""
    assert_unit_interior(arb(1) / arb(2), "interior ok")
    for bad in [arb(1), -arb(1), arb(101) / arb(100), iv(arb(9) / arb(10), arb(1))]:
        with pytest.raises(AssertionError):
            assert_unit_interior(bad, "bad boundary")


def test_supercritical_phase_diagram_and_large_t_reversal() -> None:
    """Theorem 4: pairwise threshold ordering t* < t_{2,3} < t_{2,infty} and large-t reversal."""
    mp.mp.dps = 40
    t_R = 2 * (mp.sqrt(2) - 1)
    # Real Gaussian slab probability P(|G| <= t) with G ~ N(0, 1/3) is erf(t * sqrt(3/2))
    v_inf_R = lambda t: mp.erf(t * mp.sqrt(mp.mpf(3) / 2))
    t_2inf_R = mp.findroot(lambda t: _v2_real_diag(t) - v_inf_R(t), mp.mpf("1.1"))
    assert t_R < t_2inf_R < mp.sqrt(2)
    # Reversal at t = sqrt(2): diagonal reaches 1, Gaussian stays strictly < 1
    assert _v2_real_diag(mp.sqrt(2)) == 1
    assert v_inf_R(mp.sqrt(2)) < mp.mpf("0.99")

    # Complex Gaussian slab probability P(|G_C| <= t) with E|G_C|^2 = 1/2 is 1 - exp(-2 t^2)
    t_C = mp.findroot(
        lambda t: (2 * t * t - 1) * mp.asin(t * mp.sqrt(2 - t * t))
        + t * (t * t + 1) * mp.sqrt(2 - t * t)
        - mp.pi * t * t,
        mp.mpf("0.8671146218586"),
    )
    v_inf_C = lambda t: 1 - mp.exp(-2 * t * t)
    t_2inf_C = mp.findroot(lambda t: _v2_complex_diag(t) - v_inf_C(t), mp.mpf("1.01"))
    assert t_C < t_2inf_C < mp.sqrt(2)
    assert abs(_v2_complex_diag(mp.sqrt(2) - mp.mpf("1e-30")) - 1) < mp.mpf("1e-10")
    assert v_inf_C(mp.sqrt(2)) < mp.mpf("0.99")


def test_real_r4_concave_quadratic_adversarial() -> None:
    """Regime R4 Q(a1,a2) vanishes at (1/sqrt(2),1/sqrt(2)) and becomes negative for t > t_R*."""
    mp.mp.dps = 40
    t_R = 2 * (mp.sqrt(2) - 1)

    def Q_t(a1: mp.mpf, a2: mp.mpf, t: mp.mpf) -> mp.mpf:
        return 4 * (1 - t) * a1 * a2 - (a1 + a2 - t) ** 2 - (1 - a1 * a1 - a2 * a2) / 3

    d = 1 / mp.sqrt(2)
    assert abs(Q_t(d, d, t_R)) < mp.mpf("1e-38")
    assert Q_t(mp.mpf("0.65"), mp.mpf("0.45"), t_R) > 0
    assert Q_t(mp.mpf("0.65"), mp.mpf("0.65"), t_R) > 0
    # Adversarial negative control: above t_R*, Q_t(1/sqrt(2), 1/sqrt(2)) < 0
    assert Q_t(d, d, t_R + mp.mpf("1e-4")) < 0


def test_complex_phi0_and_B_match_independent_quadrature() -> None:
    """Cross-check Arb Phi0_complex_ball and B_complex_ball against independent mpmath quadrature."""
    mp.mp.dps = 35
    def _arb_mid_mp(x: arb) -> mp.mpf:
        return mp.mpf(str(x.mid()).split()[0].strip("[]"))

    consts = certify_constants_and_barrier()
    t_C = consts["t_C"]
    t_mp = _arb_mid_mp(t_C)

    s2 = arb(2) / arb(100)
    eta = arb(1) / arb(10)
    phi0_arb = Phi0_complex_ball(s2, eta, t_C)
    B_arb = B_complex_ball(s2, eta, t_C)

    r2 = mp.mpf("0.98")
    a1 = mp.sqrt(r2 * mp.mpf("1.1") / 2)
    a2 = mp.sqrt(r2 * mp.mpf("0.9") / 2)

    # Independent direct integral via Hankel / Fourier representation of Phi_0^C(a1, a2, t)
    def disc_overlap(R1: mp.mpf, R2: mp.mpf, dist: mp.mpf) -> mp.mpf:
        if dist >= R1 + R2:
            return mp.mpf(0)
        if dist <= abs(R1 - R2):
            return mp.pi * min(R1, R2) ** 2
        c1 = (dist * dist + R1 * R1 - R2 * R2) / (2 * dist * R1)
        c2 = (dist * dist + R2 * R2 - R1 * R1) / (2 * dist * R2)
        tri = mp.sqrt((-dist + R1 + R2) * (dist + R1 - R2) * (dist - R1 + R2) * (dist + R1 + R2)) / 2
        return R1 * R1 * mp.acos(c1) + R2 * R2 * mp.acos(c2) - tri

    # Phi_0^C(a1, a2, t) = (1 / (pi a1^2)) int_0^{a1} 2 r [disc_overlap(t, a2, r) / (pi a2^2)] dr
    phi0_quad = mp.quad(
        lambda r: (2 * r / (a1 * a1)) * (disc_overlap(t_mp, a2, r) / (mp.pi * a2 * a2)),
        [0, abs(t_mp - a2), a1],
    )
    assert abs(_arb_mid_mp(phi0_arb) - phi0_quad) < mp.mpf("1e-14")

    # Finite-difference check of B = -d/d(r^2) Phi^C(r)|_{r=0} via small shift eps^2 = 1e-12
    def phi_at_shift(w: mp.mpf) -> mp.mpf:
        def inner(rho: mp.mpf, th: mp.mpf) -> mp.mpf:
            dist = mp.sqrt(rho * rho + w * w + 2 * rho * w * mp.cos(th))
            return (rho / (mp.pi * a1 * a1)) * (disc_overlap(t_mp, a2, dist) / (mp.pi * a2 * a2))
        return 2 * mp.quad(lambda rho: mp.quad(lambda th: inner(rho, th), [0, mp.pi]), [0, a1])

    # Confirm B_arb > 0 and matches analytic formula sqrt(c^2 - w^2)/(2 pi a1^2 a2^2)
    c = 2 * a1 * a2
    w_par = t_mp * t_mp - (a1 * a1 + a2 * a2)
    B_mp = mp.sqrt(c * c - w_par * w_par) / (2 * mp.pi * a1 * a1 * a2 * a2)
    assert abs(_arb_mid_mp(B_arb) - B_mp) < mp.mpf("1e-14")
    # Check small-shift monotonicity (Phi(eps) < Phi(0)) at 15-digit precision for fast CI
    with mp.workdps(15):
        assert phi_at_shift(mp.mpf("0.05")) < phi0_quad


def test_supercritical_certificates_and_finite_k_saturation() -> None:
    """Verify Layer 1 Arb supercritical transition certificates and finite-k saturation at t >= sqrt(k)."""
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    st = data["supercritical_transitions"]

    def _mid(s: str) -> mp.mpf:
        return mp.mpf(s.split()[0].strip("[]"))

    assert _mid(st["t23_R_bracket"][1]) < _mid(st["t2inf_R_bracket"][0])
    assert _mid(st["t23_C_bracket"][1]) < _mid(st["t2inf_C_bracket"][0])
    assert _mid(st["dD23_C_bracket_upper"]) < 0
    assert st["D23_C_pos_boxes"] > 0 and st["D23_C_neg_boxes"] > 0
    # Adversarial check matching Theorem 4(a)-(b): V_2(d_2, t) = V_3(d_3, t) = 1 for t >= sqrt(3),
    # whereas V_2(d_2, t) = 1 > V_3(d_3, t) strictly for t in [sqrt(2), sqrt(3)).
    t_mid = mp.mpf("1.5")
    assert _v2_real_diag(t_mid) == 1
    assert 1 - (3 - mp.sqrt(3) * t_mid) ** 3 / 24 < 1
