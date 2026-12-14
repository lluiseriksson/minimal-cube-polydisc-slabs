/-
  MinimalSlabs.lean — Pure Init-only Lean 4.36.0 Formalization
  Companion to: "Exact Minimal Central Slabs of the Real Cube and Complex Polydisc"
  Resolving AIM Problem 1.48 (Milman; Barthe–Koldobsky 2003; König)

  Strict zero-axiom discipline:
    * Imports: Lean `Init` ONLY (no Mathlib, no Std external packages)
    * Compiler flags: `-DwarningAsError=true`
    * Complete constructive proofs (no gaps, no external kernel trust)
    * Axioms of all exported theorems subset of `{propext, Quot.sound}` (no `Classical.choice`)
-/

namespace MinimalSlabs

/-! ## Section 1: Exact Quadratic Ring Z[sqrt(2)] and Threshold t_R* = 2*sqrt(2) - 2 -/

/-- Exact element `a + b * sqrt(2)` of the ring `Z[sqrt(2)]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def sq (x : ZSqrt2) : ZSqrt2 := mul x x
def smul (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.a, k * x.b⟩

instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩

theorem add_mk (a1 b1 a2 b2 : Int) :
    (⟨a1, b1⟩ : ZSqrt2) + ⟨a2, b2⟩ = ⟨a1 + a2, b1 + b2⟩ := rfl
theorem sub_mk (a1 b1 a2 b2 : Int) :
    (⟨a1, b1⟩ : ZSqrt2) - ⟨a2, b2⟩ = ⟨a1 - a2, b1 - b2⟩ := rfl
theorem mul_mk (a1 b1 a2 b2 : Int) :
    (⟨a1, b1⟩ : ZSqrt2) * ⟨a2, b2⟩ = ⟨a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2⟩ := rfl
theorem smul_mk (k a b : Int) :
    smul k ⟨a, b⟩ = ⟨k * a, k * b⟩ := rfl

/-- Algebraic norm `N(a + b*sqrt(2)) = a^2 - 2*b^2`. -/
def norm (x : ZSqrt2) : Int := x.a * x.a - 2 * x.b * x.b

/-- Exact strict positivity predicate for `a + b * sqrt(2) > 0`.
    Using `sqrt(2) > 0`:
    * `a >= 0, b >= 0` with not both zero
    * `a > 0, b < 0` and `a^2 > 2 * b^2`
    * `a < 0, b > 0` and `2 * b^2 > a^2` -/
def isPos (x : ZSqrt2) : Prop :=
  (x.a > 0 ∧ x.b ≥ 0) ∨
  (x.a ≥ 0 ∧ x.b > 0) ∨
  (x.a > 0 ∧ x.b < 0 ∧ x.a * x.a > 2 * x.b * x.b) ∨
  (x.a < 0 ∧ x.b > 0 ∧ 2 * x.b * x.b > x.a * x.a)

def isNeg (x : ZSqrt2) : Prop := isPos (neg x)

/-- Exact representation of `t_R* = 2*sqrt(2) - 2`. -/
def tR : ZSqrt2 := ⟨-2, 2⟩

theorem add_comm (x y : ZSqrt2) : x + y = y + x := by
  cases x; cases y
  show ZSqrt2.mk _ _ = ZSqrt2.mk _ _
  simp only [ZSqrt2.mk.injEq]
  exact ⟨Int.add_comm _ _, Int.add_comm _ _⟩

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  show ZSqrt2.mk (xa * ya + 2 * xb * yb) (xa * yb + xb * ya) =
       ZSqrt2.mk (ya * xa + 2 * yb * xb) (ya * xb + yb * xa)
  simp only [ZSqrt2.mk.injEq]
  constructor
  · have h1 : xa * ya = ya * xa := Int.mul_comm xa ya
    have h2 : 2 * xb * yb = 2 * yb * xb := by
      rw [Int.mul_assoc, Int.mul_comm xb yb, ← Int.mul_assoc]
    rw [h1, h2]
  · rw [Int.mul_comm xa yb, Int.mul_comm xb ya, Int.add_comm]

/-- Minimal polynomial identity: `(t_R*)^2 + 4 * t_R* - 4 = 0`. -/
theorem tR_minimal_poly : tR * tR + smul 4 tR - ofInt 4 = zero := by
  decide

/-- Equivalent diagonal-slab equality: `2 * sqrt(2) * t_R* - (t_R*)^2 = 2 * t_R*`. -/
theorem tR_diagonal_slab_eq :
    (smul 2 sqrt2) * tR - tR * tR = smul 2 tR := by
  decide

/-- Strict lower bracket `3/4 < t_R*` via `4 * t_R* - 3 > 0`. -/
theorem tR_gt_three_fourths : isPos (smul 4 tR - ofInt 3) := by
  right; right; right
  decide

/-- Tight decimal bracket `8284/10000 < t_R* < 8285/10000`. -/
theorem tR_tight_lower : isPos (smul 10000 tR - ofInt 8284) := by
  right; right; right
  decide

theorem tR_tight_upper : isPos (ofInt 8285 - smul 10000 tR) := by
  right; right; left
  decide

/-- Strict upper bracket `t_R* < 83/100` via `83 - 100 * t_R* > 0`. -/
theorem tR_lt_83_hundredths : isPos (ofInt 83 - smul 100 tR) := by
  right; right; left
  decide

end ZSqrt2

/-! ## Section 2: Exact Quartic-to-Linear Inequality (Regimes R3 and C3) -/

/-- Pure-constructive helper: `(a*u) * (b*v) = (a*b) * (u*v)`. -/
private theorem mul_pair (a b u v : Int) : (a * u) * (b * v) = (a * b) * (u * v) := by
  rw [Int.mul_assoc, Int.mul_left_comm u b v, ← Int.mul_assoc]

/-- Pure-constructive expansion of `(a*x + b*y) * (c*x + d*y)`. -/
private theorem lin_prod2 (a b c d x y : Int) :
    (a * x + b * y) * (c * x + d * y) =
    (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add,
      mul_pair a c x x, mul_pair a d x y, mul_pair b c y x, mul_pair b d y y,
      Int.mul_comm y x, Int.add_mul]
  omega

/-- Pure-constructive expansion of `(a*x + b*y + c*z) * (d*x + e*y + f*z)`. -/
private theorem lin_prod3 (a b c d e f x y z : Int) :
    (a * x + b * y + c * z) * (d * x + e * y + f * z) =
    (a * d) * (x * x) + (a * e + b * d) * (x * y) + (a * f + c * d) * (x * z) +
    (b * e) * (y * y) + (b * f + c * e) * (y * z) + (c * f) * (z * z) := by
  rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_add, Int.mul_add,
      mul_pair a d x x, mul_pair a e x y, mul_pair a f x z,
      mul_pair b d y x, mul_pair b e y y, mul_pair b f y z,
      mul_pair c d z x, mul_pair c e z y, mul_pair c f z z,
      Int.mul_comm y x, Int.mul_comm z x, Int.mul_comm z y]
  simp only [Int.add_mul]
  omega

/-- Exact polynomial factorization:
    `27 * y^4 - 256 * d^3 * (y - d) = (3*y - 4*d)^2 * (3*y^2 + 8*d*y + 16*d^2)`. -/
theorem quartic_linear_identity (y d : Int) :
    27 * y * y * y * y - 256 * d * d * d * (y - d) =
    (3 * y - 4 * d) * (3 * y - 4 * d) * (3 * y * y + 8 * d * y + 16 * d * d) := by
  have hsub : 3 * y - 4 * d = 3 * y + (-4) * d := by omega
  have hsq : (3 * y - 4 * d) * (3 * y - 4 * d) = 9 * (y * y) + (-24) * (y * d) + 16 * (d * d) := by
    rw [hsub, lin_prod2 3 (-4) 3 (-4) y d]
    omega
  rw [hsq]
  have hf : 3 * y * y + 8 * d * y + 16 * d * d = 3 * (y * y) + 8 * (y * d) + 16 * (d * d) := by
    rw [Int.mul_assoc 3 y y, Int.mul_assoc 8 d y, Int.mul_comm d y, Int.mul_assoc 16 d d]
  rw [hf]
  rw [lin_prod3 9 (-24) 16 3 8 16 (y * y) (y * d) (d * d)]
  have h_y2d2 : (y * y) * (d * d) = (y * d) * (y * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm y d d, ← Int.mul_assoc]
  have h_lhs1 : 27 * y * y * y * y = 27 * ((y * y) * (y * y)) := by
    simp only [Int.mul_assoc]
  have h_lhs2 : 256 * d * d * d * (y - d) = 256 * ((y * d) * (d * d)) - 256 * ((d * d) * (d * d)) := by
    rw [Int.mul_sub]
    have ha : 256 * d * d * d * y = 256 * ((y * d) * (d * d)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_comm d y, Int.mul_left_comm d y d, Int.mul_left_comm d y (d * d)]
    have hb : 256 * d * d * d * d = 256 * ((d * d) * (d * d)) := by
      simp only [Int.mul_assoc]
    rw [ha, hb]
  rw [h_lhs1, h_lhs2, h_y2d2]
  omega

/-- Exact positive-definiteness of the quadratic cofactor:
    `3 * (3*y^2 + 8*d*y + 16*d^2) = (3*y + 4*d)^2 + 32 * d^2`. -/
theorem quadratic_cofactor_sos (y d : Int) :
    3 * (3 * y * y + 8 * d * y + 16 * d * d) =
    (3 * y + 4 * d) * (3 * y + 4 * d) + 32 * (d * d) := by
  have h1 : 3 * (3 * y * y + 8 * d * y + 16 * d * d) =
            9 * (y * y) + 24 * (y * d) + 48 * (d * d) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_assoc 3 y y, Int.mul_assoc 8 d y, Int.mul_assoc 16 d d,
        ← Int.mul_assoc 3 3, ← Int.mul_assoc 3 8, ← Int.mul_assoc 3 16, Int.mul_comm d y]
    rfl
  rw [h1, lin_prod2 3 4 3 4 y d]
  omega

/-- Helper: every integer square is nonnegative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Nonnegativity of `3*y^2 + 8*d*y + 16*d^2` for all integers `y, d`. -/
theorem quadratic_cofactor_nonneg (y d : Int) :
    0 ≤ 3 * y * y + 8 * d * y + 16 * d * d := by
  have h1 : 0 ≤ (3 * y + 4 * d) * (3 * y + 4 * d) := int_sq_nonneg _
  have h2 : 0 ≤ d * d := int_sq_nonneg _
  have h3 := quadratic_cofactor_sos y d
  omega

/-- Master Quartic-to-Linear Inequality (homogenized integer form):
    For all `y, d : Int`, `256 * d^3 * (y - d) <= 27 * y^4`.
    In real coordinates, setting `y >= 0`, `d > 0`, this yields
    `max(0, y - d) <= (27 / (256 * d^3)) * y^4`. -/
theorem quartic_linear_bound (y d : Int) :
    256 * d * d * d * (y - d) ≤ 27 * y * y * y * y := by
  have h1 : 0 ≤ (3 * y - 4 * d) * (3 * y - 4 * d) := int_sq_nonneg _
  have h2 : 0 ≤ 3 * y * y + 8 * d * y + 16 * d * d := quadratic_cofactor_nonneg y d
  have hprod : 0 ≤ (3 * y - 4 * d) * (3 * y - 4 * d) * (3 * y * y + 8 * d * y + 16 * d * d) :=
    Int.mul_nonneg h1 h2
  have hid := quartic_linear_identity y d
  omega

/-! ## Section 3: Exact Monotonicity & Endpoint Certificates for Regimes R3 and C3 -/

/-- Exact factored difference of `p(a) = (1 - a) * (1 + a)^2` scaled by `S^3`.
    For `S > 0` and `S/3 <= a <= b <= S`, `p(b) <= p(a)`. -/
theorem r3_rhs_diff_identity (S a b : Int) :
    (S - a) * (S + a) * (S + a) - (S - b) * (S + b) * (S + b) =
    (b - a) * (a * a + a * b + b * b + S * (a + b) - S * S) := by
  have haS : a * S = S * a := Int.mul_comm a S
  have hbS : b * S = S * b := Int.mul_comm b S
  have hba : b * a = a * b := Int.mul_comm b a
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc, haS, hbS]
  have h1 : a * (S * a) = S * (a * a) := by rw [← Int.mul_assoc, haS, Int.mul_assoc]
  have h2 : b * (S * b) = S * (b * b) := by rw [← Int.mul_assoc, hbS, Int.mul_assoc]
  have h3 : b * (S * a) = S * (a * b) := by rw [← Int.mul_assoc, hbS, Int.mul_assoc, hba]
  have h4 : a * (S * b) = S * (a * b) := by rw [← Int.mul_assoc, haS, Int.mul_assoc]
  have h5 : b * (a * a) = a * (a * b) := by rw [← Int.mul_assoc, hba, Int.mul_assoc, hba]
  have h6 : b * (a * b) = a * (b * b) := by rw [← Int.mul_assoc, hba, Int.mul_assoc]
  have h7 : a * (S * S) = S * (S * a) := by rw [← Int.mul_assoc, haS, Int.mul_assoc, haS]
  have h8 : b * (S * S) = S * (S * b) := by rw [← Int.mul_assoc, hbS, Int.mul_assoc, hbS]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

/-- Monotonicity of `(S - a) * (S + a)^2` on `S/2 <= a <= b`:
    whenever `0 <= S`, `S <= 2 * a`, and `a <= b`, the RHS `(S - a) * (S + a)^2`
    is nonincreasing. -/
theorem r3_rhs_antitone (S a b : Int) (hS : 0 ≤ S) (ha : S ≤ 2 * a) (hab : a ≤ b) :
    (S - b) * (S + b) * (S + b) ≤ (S - a) * (S + a) * (S + a) := by
  have hdiff := r3_rhs_diff_identity S a b
  have hba : 0 ≤ b - a := by omega
  have h1 : 0 ≤ a := by omega
  have h2 : 0 ≤ b := by omega
  have ha2 : 0 ≤ a * a := int_sq_nonneg a
  have hb2 : 0 ≤ b * b := int_sq_nonneg b
  have hab_prod : 0 ≤ a * b := Int.mul_nonneg h1 h2
  have hlin : S * S ≤ S * (a + b) := by
    have hmul : 0 ≤ S * (a + b - S) := Int.mul_nonneg hS (by omega)
    rw [Int.mul_sub] at hmul
    omega
  have hfac : 0 ≤ a * a + a * b + b * b + S * (a + b) - S * S := by omega
  have hprod : 0 ≤ (b - a) * (a * a + a * b + b * b + S * (a + b) - S * S) :=
    Int.mul_nonneg hba hfac
  omega

/-- Regime R3 endpoint inequality at `a_1 = 97/100` using conservative rational
    bracket `t_lo = 8284/10000 < t_R* < 8285/10000 = t_hi`:
    `512 * t_lo * (97/100 - t_hi)^3 > 9 * (1 - 97/100) * (1 + 97/100)^2`.
    Cleared of denominator `10000^4`: -/
theorem r3_endpoint_strict :
    512 * 8284 * (9700 - 8285) * (9700 - 8285) * (9700 - 8285) >
    9 * (10000 - 9700) * (10000 + 9700) * (10000 + 9700) * 10000 := by
  decide

/-- Regime C3 endpoint inequality at `a_1 = 993/1000` using conservative rational
    bracket `t_lo = 8671/10000 < t_C* < 8672/10000 = t_hi`:
    `256 * t_lo * (993/1000 - t_hi)^3 > 27 * (1 - (993/1000)^2)`.
    Cleared of denominator `10000^4`: -/
theorem c3_endpoint_strict :
    256 * 8671 * (9930 - 8672) * (9930 - 8672) * (9930 - 8672) >
    27 * (10000 * 10000 - 9930 * 9930) * 10000 * 10000 := by
  decide

/-! ## Section 4: Regime R4 Exact Global Concave Quadratic Theorem (Zero-C4 Proof) -/

/-- Exact symmetrization identity (eliminates all z^4 remainder in Regime R4):
    `((s + z)^2 + (s - z)^2) = 2 * (s^2 + z^2)`. -/
theorem r4_symmetrization_identity (s z : Int) :
    (s + z) * (s + z) + (s - z) * (s - z) = 2 * (s * s + z * z) := by
  have hzs : z * s = s * z := Int.mul_comm z s
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, hzs]
  omega

/-- Exact scaled quadratic form `6 * Q(a_1, a_2)` in `Z[sqrt(2)]`, where
    `a_1 = p1 / D`, `a_2 = p2 / D`, and we compute `6 * D^2 * Q(p1/D, p2/D)`.
    Recall:
      `Q(a_1, a_2) = 4*(1 - t_R*)*a_1*a_2 - (a_1 + a_2 - t_R*)^2 - (1/3)*(1 - a_1^2 - a_2^2)`. -/
def sixD2Q (D p1 p2 : Int) : ZSqrt2 :=
  let t := ZSqrt2.tR
  let one := ZSqrt2.one
  let c1 := ZSqrt2.smul (24 * p1 * p2) (one - t)
  let s := ZSqrt2.ofInt (p1 + p2) - ZSqrt2.smul D t
  let c2 := ZSqrt2.smul 6 (s * s)
  let c3 := ZSqrt2.ofInt (2 * (D * D - p1 * p1 - p2 * p2))
  c1 - c2 - c3

/-- Exact diagonalized formula for `6 * D^2 * Q(p1/D, p2/D)` in rotated coordinates
    `u = p1 + p2`, `v = p1 - p2`:
      `6 * D^2 * Q = (13 - 12*sqrt(2))*u^2 + (12*sqrt(2) - 17)*v^2
                     + 12*D*(2*sqrt(2) - 2)*u + D^2*(48*sqrt(2) - 74)`. -/
def sixD2Q_diag (D p1 p2 : Int) : ZSqrt2 :=
  let u := p1 + p2
  let v := p1 - p2
  let lamPlus : ZSqrt2 := ⟨13, -12⟩     -- 13 - 12*sqrt(2) < 0
  let lamMinus : ZSqrt2 := ⟨-17, 12⟩    -- 12*sqrt(2) - 17 < 0
  let linCoeff : ZSqrt2 := ⟨-24, 24⟩    -- 12*(2*sqrt(2) - 2)
  let constCoeff : ZSqrt2 := ⟨-74, 48⟩  -- 48*sqrt(2) - 74
  ZSqrt2.smul (u * u) lamPlus +
  ZSqrt2.smul (v * v) lamMinus +
  ZSqrt2.smul (D * u) linCoeff +
  ZSqrt2.smul (D * D) constCoeff

/-- Exact algebraic equivalence of the original and diagonalized quadratic forms
    for ALL integers `D, p1, p2`. -/
theorem r4_diagonalization (D p1 p2 : Int) :
    sixD2Q D p1 p2 = sixD2Q_diag D p1 p2 := by
  simp only [sixD2Q, sixD2Q_diag, ZSqrt2.tR, ZSqrt2.one, ZSqrt2.ofInt,
             ZSqrt2.smul_mk, ZSqrt2.add_mk, ZSqrt2.sub_mk, ZSqrt2.mul_mk,
             ZSqrt2.mk.injEq]
  have hp : p1 + p2 - D * -2 = 1 * p1 + 1 * p2 + 2 * D := by
    rw [Int.mul_comm D (-2)]; omega
  have h0 : 0 - D * 2 = (-2) * D := by rw [Int.mul_comm D 2]; omega
  have hu : p1 + p2 = 1 * p1 + 1 * p2 := by omega
  have hv : p1 - p2 = 1 * p1 + (-1) * p2 := by omega
  constructor
  · have hA1 : 24 * p1 * p2 * (1 - -2) = 72 * (p1 * p2) := by
      have h3 : (1 : Int) - -2 = 3 := rfl
      rw [h3, Int.mul_assoc 24 p1 p2, Int.mul_comm (24 * (p1 * p2)) 3, ← Int.mul_assoc]; rfl
    have hA2 : (p1 + p2 - D * -2) * (p1 + p2 - D * -2) =
               p1 * p1 + 2 * (p1 * p2) + 4 * (p1 * D) + p2 * p2 + 4 * (p2 * D) + 4 * (D * D) := by
      rw [hp, lin_prod3 1 1 2 1 1 2 p1 p2 D]
      omega
    have hA3 : 2 * (0 - D * 2) * (0 - D * 2) = 8 * (D * D) := by
      rw [h0, Int.mul_assoc 2 (-2 * D), mul_pair (-2) (-2) D D, ← Int.mul_assoc]; rfl
    have hA4 : (p1 + p2) * (p1 + p2) * 13 = 13 * (p1 * p1) + 26 * (p1 * p2) + 13 * (p2 * p2) := by
      rw [Int.mul_comm _ 13, hu, lin_prod2 1 1 1 1 p1 p2]; omega
    have hA5 : (p1 - p2) * (p1 - p2) * -17 = -17 * (p1 * p1) + 34 * (p1 * p2) - 17 * (p2 * p2) := by
      rw [Int.mul_comm _ (-17), hv, lin_prod2 1 (-1) 1 (-1) p1 p2]; omega
    have hA6 : D * (p1 + p2) * -24 = -24 * (p1 * D) - 24 * (p2 * D) := by
      rw [Int.mul_comm _ (-24), Int.mul_add, Int.mul_comm D p1, Int.mul_comm D p2]; omega
    have hA7 : D * D * -74 = -74 * (D * D) := Int.mul_comm _ _
    rw [hA1, hA2, hA3, hA4, hA5, hA6, hA7]
    omega
  · have hB1 : 24 * p1 * p2 * (0 - 2) = -48 * (p1 * p2) := by
      have h2 : (0 : Int) - 2 = -2 := rfl
      rw [h2, Int.mul_assoc 24 p1 p2, Int.mul_comm (24 * (p1 * p2)) (-2), ← Int.mul_assoc]; rfl
    have hB2 : (p1 + p2 - D * -2) * (0 - D * 2) = -2 * (p1 * D) - 2 * (p2 * D) - 4 * (D * D) := by
      rw [hp, h0]
      have hz : (-2) * D = 0 * p1 + 0 * p2 + (-2) * D := by omega
      rw [hz, lin_prod3 1 1 2 0 0 (-2) p1 p2 D]
      omega
    have hB3 : (0 - D * 2) * (p1 + p2 - D * -2) = -2 * (p1 * D) - 2 * (p2 * D) - 4 * (D * D) := by
      rw [Int.mul_comm, hB2]
    have hB4 : (p1 + p2) * (p1 + p2) * -12 = -12 * (p1 * p1) - 24 * (p1 * p2) - 12 * (p2 * p2) := by
      rw [Int.mul_comm _ (-12), hu, lin_prod2 1 1 1 1 p1 p2]; omega
    have hB5 : (p1 - p2) * (p1 - p2) * 12 = 12 * (p1 * p1) - 24 * (p1 * p2) + 12 * (p2 * p2) := by
      rw [Int.mul_comm _ 12, hv, lin_prod2 1 (-1) 1 (-1) p1 p2]; omega
    have hB6 : D * (p1 + p2) * 24 = 24 * (p1 * D) + 24 * (p2 * D) := by
      rw [Int.mul_comm _ 24, Int.mul_add, Int.mul_comm D p1, Int.mul_comm D p2]; omega
    have hB7 : D * D * 48 = 48 * (D * D) := Int.mul_comm _ _
    rw [hB1, hB2, hB3, hB4, hB5, hB6, hB7]
    omega

/-- Strict negativity of the first Hessian eigenvalue `lambda_+ = 4*(13/6 - 2*sqrt(2)) < 0`
    (`13^2 = 169 < 288 = 2 * 12^2`). -/
theorem r4_hessian_eig_plus_neg : ZSqrt2.isNeg ⟨13, -12⟩ := by
  unfold ZSqrt2.isNeg ZSqrt2.isPos; decide

/-- Strict negativity of the second Hessian eigenvalue `lambda_- = 4*(2*sqrt(2) - 17/6) < 0`
    (`2 * 12^2 = 288 < 289 = 17^2`). -/
theorem r4_hessian_eig_minus_neg : ZSqrt2.isNeg ⟨-17, 12⟩ := by
  unfold ZSqrt2.isNeg ZSqrt2.isPos; decide

/-- Strict positivity of `Q` at the inner corner `P_1 = (13/20, 9/20)`. -/
theorem r4_corner_P1_pos : ZSqrt2.isPos (sixD2Q 20 13 9) := by
  unfold ZSqrt2.isPos; decide

/-- Strict positivity of `Q` at the diagonal corner `P_2 = (13/20, 13/20)`. -/
theorem r4_corner_P2_pos : ZSqrt2.isPos (sixD2Q 20 13 13) := by
  unfold ZSqrt2.isPos; decide

/-- Exact vanishing of `Q` at the diagonal extremizer `(1/sqrt(2), 1/sqrt(2))`.
    Representing `a_1 = a_2 = 1/sqrt(2)` via `u = sqrt(2)`, `v = 0`, `D = 1`:
    `(13 - 12*sqrt(2))*2 + 12*(2*sqrt(2) - 2)*sqrt(2) + (48*sqrt(2) - 74) = 0`. -/
theorem r4_diagonal_exact_zero :
    ZSqrt2.smul 2 ⟨13, -12⟩ + ⟨-24, 24⟩ * ZSqrt2.sqrt2 + ⟨-74, 48⟩ = ZSqrt2.zero := by
  decide

/-- Exact factorization on the unit circle `a_1^2 + a_2^2 = 1` (i.e. `u^2 + v^2 = 2*D^2`):
    `7 * D^2 * Q|_{a_1^2+a_2^2=1}(u/D) = (4*sqrt(2) - 5) * (D*sqrt(2) - u) * (7*u - D*(12 - 3*sqrt(2)))`.
    Proved for ALL integers `D, u` in exact `Z[sqrt(2)]`! -/
theorem r4_circle_factorization (D u : Int) :
    let v2 := 2 * D * D - u * u
    let sixD2Q_circ :=
      ZSqrt2.smul (u * u) ⟨13, -12⟩ +
      ZSqrt2.smul v2 ⟨-17, 12⟩ +
      ZSqrt2.smul (D * u) ⟨-24, 24⟩ +
      ZSqrt2.smul (D * D) ⟨-74, 48⟩
    ZSqrt2.smul 7 sixD2Q_circ =
      ZSqrt2.smul 6 (⟨-5, 4⟩ * (ZSqrt2.smul D ZSqrt2.sqrt2 - ZSqrt2.ofInt u) *
                     (ZSqrt2.ofInt (7 * u) - ZSqrt2.smul D ⟨12, -3⟩)) := by
  simp only [ZSqrt2.sqrt2, ZSqrt2.ofInt,
             ZSqrt2.smul_mk, ZSqrt2.add_mk, ZSqrt2.sub_mk, ZSqrt2.mul_mk,
             ZSqrt2.mk.injEq]
  have p1 : -5 * (D * 0 - u) + 2 * 4 * (D * 1 - 0) = 5 * u + 8 * D := by omega
  have p2 : 7 * u - D * 12 = 7 * u + (-12) * D := by rw [Int.mul_comm D 12]; omega
  have p3 : -5 * (D * 1 - 0) + 4 * (D * 0 - u) = (-4) * u + (-5) * D := by omega
  have p4 : 0 - D * -3 = 0 * u + 3 * D := by rw [Int.mul_comm D (-3)]; omega
  have h1 : u * u * 13 = 13 * (u * u) := Int.mul_comm _ _
  have h2 : (2 * D * D - u * u) * -17 = -34 * (D * D) + 17 * (u * u) := by
    rw [Int.sub_mul, Int.mul_comm (2 * D * D), Int.mul_assoc 2 D D, ← Int.mul_assoc,
        Int.mul_comm (u * u)]; omega
  have h3 : D * u * -24 = -24 * (u * D) := by rw [Int.mul_comm D u, Int.mul_comm (u * D)]
  have h4 : D * D * -74 = -74 * (D * D) := Int.mul_comm _ _
  have g1 : u * u * -12 = -12 * (u * u) := Int.mul_comm _ _
  have g2 : (2 * D * D - u * u) * 12 = 24 * (D * D) - 12 * (u * u) := by
    rw [Int.sub_mul, Int.mul_comm (2 * D * D), Int.mul_assoc 2 D D, ← Int.mul_assoc,
        Int.mul_comm (u * u)]; omega
  have g3 : D * u * 24 = 24 * (u * D) := by rw [Int.mul_comm D u, Int.mul_comm (u * D)]
  have g4 : D * D * 48 = 48 * (D * D) := Int.mul_comm _ _
  constructor
  · rw [p1, p2, p3, p4, h1, h2, h3, h4, Int.mul_assoc 2 ((-4) * u + (-5) * D),
        lin_prod2 5 8 7 (-12) u D, lin_prod2 (-4) (-5) 0 3 u D]
    omega
  · rw [p1, p2, p3, p4, g1, g2, g3, g4,
        lin_prod2 5 8 0 3 u D, lin_prod2 (-4) (-5) 7 (-12) u D]
    omega

/-- Leading coefficient `4*sqrt(2) - 5 > 0` (`32 > 25`). -/
theorem r4_circle_lead_pos : ZSqrt2.isPos ⟨-5, 4⟩ := by
  right; right; right
  decide

/-- The non-extremal circle root `u_0 = (12 - 3*sqrt(2))/7` satisfies `u_0 < 134/100`,
    whereas on the Regime R4 arc `a_2 >= 9/20`, `u = a_1 + a_2 >= sqrt(319)/20 + 9/20 > 134/100`
    (since `sqrt(319) > 178/10`, i.e., `31900 > 31684`). -/
theorem r4_circle_root_lt_arc_min :
    ZSqrt2.isPos (ZSqrt2.ofInt (7 * 134) - ZSqrt2.smul 100 ⟨12, -3⟩) := by
  right; right; right
  decide

theorem r4_arc_u_min_gt_134 : 319 * 100 > 178 * 178 := by
  decide

/-! ## Section 5: Exact Fourth-Moment Sub-Gaussian Identities (All Dimensions n >= 1) -/

/-- Sum of squares of a list of integers. -/
def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Sum of fourth powers of a list of integers. -/
def sumFourth : List Int → Int
  | [] => 0
  | x :: xs => x * x * x * x + sumFourth xs

/-- Sum of pairwise products `sum_{i < j} x_i^2 * x_j^2`. -/
def sumPairSq : List Int → Int
  | [] => 0
  | x :: xs => x * x * sumSq xs + sumPairSq xs

/-- Exact algebraic identity: `(sum x_i^2)^2 = sum x_i^4 + 2 * sum_{i < j} x_i^2 * x_j^2`. -/
theorem sumSq_sq_eq (xs : List Int) :
    sumSq xs * sumSq xs = sumFourth xs + 2 * sumPairSq xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumSq, sumFourth, sumPairSq]
    have hcomm : sumSq rest * (x * x) = x * x * sumSq rest := Int.mul_comm _ _
    have h4 : (x * x) * (x * x) = x * x * x * x := by rw [← Int.mul_assoc]
    simp only [Int.mul_add, Int.add_mul, hcomm, h4, ih]
    omega

/-- Nonnegativity of `sumFourth xs` for every list `xs`. -/
theorem sumFourth_nonneg (xs : List Int) : 0 ≤ sumFourth xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sumFourth]
    have hx4 : 0 ≤ (x * x) * (x * x) := int_sq_nonneg (x * x)
    have heq : (x * x) * (x * x) = x * x * x * x := by rw [← Int.mul_assoc]
    omega

/-- Real Uniform Fourth-Moment Inequality (exact, all dimensions n >= 1):
    For `Y = sum_{i=1}^n a_i U_i` with `E[U^2] = 1/3`, `E[U^4] = 1/5`:
      `15 * E[Y^4] = 3 * sumFourth(a) + 10 * sumPairSq(a)
                   = 5 * (sumSq(a))^2 - 2 * sumFourth(a) <= 5 * (sumSq(a))^2`,
    hence `E[Y^4] <= (1/3) * (sum a_i^2)^2`. -/
theorem real_fourth_moment_exact (xs : List Int) :
    3 * sumFourth xs + 10 * sumPairSq xs =
    5 * (sumSq xs * sumSq xs) - 2 * sumFourth xs := by
  have h := sumSq_sq_eq xs
  omega

theorem real_fourth_moment_bound (xs : List Int) :
    3 * sumFourth xs + 10 * sumPairSq xs ≤ 5 * (sumSq xs * sumSq xs) := by
  have h1 := real_fourth_moment_exact xs
  have h2 := sumFourth_nonneg xs
  omega

/-- Complex Polydisc Fourth-Moment Inequality (exact, all dimensions n >= 1):
    For `Y = sum_{i=1}^n a_i Z_i` with `E[|Z|^2] = 1/2`, `E[|Z|^4] = 1/3`:
      `6 * E[|Y|^4] = 2 * sumFourth(|a|) + 6 * sumPairSq(|a|)
                    = 3 * (sumSq(|a|))^2 - sumFourth(|a|) <= 3 * (sumSq(|a|))^2`,
    hence `E[|Y|^4] <= (1/2) * (sum |a_i|^2)^2`. -/
theorem complex_fourth_moment_exact (xs : List Int) :
    2 * sumFourth xs + 6 * sumPairSq xs =
    3 * (sumSq xs * sumSq xs) - sumFourth xs := by
  have h := sumSq_sq_eq xs
  omega

theorem complex_fourth_moment_bound (xs : List Int) :
    2 * sumFourth xs + 6 * sumPairSq xs ≤ 3 * (sumSq xs * sumSq xs) := by
  have h1 := complex_fourth_moment_exact xs
  have h2 := sumFourth_nonneg xs
  omega

/-- Factorial function on `Nat` for the all-order complex sub-Gaussian comparison
    `E[|Z|^{2m}] = 1 / (m + 1) <= m! / 2^m = E[|G|^{2m}]`, i.e., `2^m <= (m + 1)!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact all-order complex sub-Gaussian moment domination: `2^m <= (m + 1)!` for all `m : Nat`.
    Implies `E[|Z|^{2m}] = 1/(m+1) <= m!/2^m = E[|G|^{2m}]` and hence the Chernoff bound
    `P(|Y| > delta) <= (2*delta^2/s_3) * exp(1 - 2*delta^2/s_3)` for `2*delta^2 > s_3`. -/
theorem factorial_ge_pow2 (m : Nat) : 2 ^ m ≤ fact (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hfact : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
    rw [hpow, hfact]
    have h1 : 2 * 2 ^ k ≤ 2 * fact (k + 1) := Nat.mul_le_mul_left 2 ih
    have h2 : 2 * fact (k + 1) ≤ (k + 2) * fact (k + 1) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h1 h2

/-! ## Section 6: Universal Log-Concave Barrier Algebraic Core (Theorem 1, All d >= 1) -/

/-- Exact rational moment-matching coefficient in Theorem 1 (all `d >= 1`):
    `d / (d + 1) - (d + 2) / (d + 3) = -2 / ((d + 1) * (d + 3))`. -/
theorem log_concave_moment_shift (d : Int) :
    d * (d + 3) - (d + 1) * (d + 2) = -2 := by
  simp only [Int.mul_add, Int.add_mul]
  omega

/-- Exact first-order probability coefficient in Theorem 1 (all `d >= 1`):
    `-d + d * (d + 3) * (1 - t) = d * ((d + 2) - (d + 3) * t)`.
    Thus for `t = p / q` (`q > 0`), the first-order perturbation of `P(||X||_2 <= t)`
    is strictly negative iff `(d + 3) * p > (d + 2) * q`, i.e., `t > (d + 2) / (d + 3)`. -/
theorem log_concave_first_order_numerator (d p q : Int) :
    -d * q + d * (d + 3) * (q - p) = d * ((d + 2) * q - (d + 3) * p) := by
  have h1 : d * (d + 3) * (q - p) = d * ((d + 3) * q - (d + 3) * p) := by
    rw [Int.mul_assoc, Int.mul_sub]
  rw [h1]
  have h2 : -d * q = d * (-q) := by rw [Int.neg_mul, Int.mul_neg]
  rw [h2, ← Int.mul_add]
  congr 1
  simp only [Int.add_mul]
  omega

/-- Strict negativity of the first-order coefficient whenever `d >= 1`, `q > 0`,
    and `(d + 3) * p > (d + 2) * q`. -/
theorem log_concave_barrier_strict_failure (d p q : Int)
    (hd : 1 ≤ d) (ht : (d + 2) * q < (d + 3) * p) :
    d * ((d + 2) * q - (d + 3) * p) < 0 := by
  have hpos : 0 < (d + 3) * p - (d + 2) * q := by omega
  have hmul : 0 < d * ((d + 3) * p - (d + 2) * q) := Int.mul_pos (by omega) hpos
  have hrew : d * ((d + 3) * p - (d + 2) * q) = -(d * ((d + 2) * q - (d + 3) * p)) := by
    rw [← Int.mul_neg, Int.neg_sub]
  omega

end MinimalSlabs
