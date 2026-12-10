import Mathlib

set_option maxRecDepth 16384

/-!
# OmegaCert37A1 — Real period of 37a1, certified trap

Computes a certified rational interval for the real period Ω of the
elliptic curve 37a1, [0, 0, 1, -1, 0], built for the 37a1 jump
(2026-11-30) on the OmegaCert pattern.

## Claim type: COMPUTED (certified interval), identification cited.

Certified in Lean (classical trio only — no `native_decide`):
* the exact rational short-form change (u = 1): the map
  (x, y) ↦ (x, y + 1/2) sends y² + y = x³ - x to
  Y² = X³ - X + 1/4, and 2y + a₁x + a₃ = 2y + 1 = 2Y, so the
  invariant differential dx/(2y + a₁x + a₃) equals dX/(2Y) exactly;
* Δ = 37 for the model;
* root isolation: the short-form cubic F(X) = X³ - X + 1/4 has
  THREE real roots e3 < e2 < e1, each bracketed in a rational
  interval of width 10⁻⁴³ (IVT on each bracket), pairwise
  distinct by disjoint brackets, with the exact factorisation
  F = (X - e1)(X - e2)(X - e3) proved from the three root
  equations (s₁ = 0, s₂ = -1, s₃ = -1/4) — two real components;
* rational interval traps, by exact rational arithmetic, for
  u = e1 - e3, v = e1 - e2, b0 = √(v/u), r = √u;
* the AGM iteration for M = AGM(1, b0): the real iteration is
  trapped between explicit rational interval sequences (eight
  steps, trap width below 10⁻⁴²);
* π, trapped by the tan half-angle iteration (66 steps, final
  width below 10⁻³⁹): π ∈ (2⁶⁸ sin θ, 2⁶⁸ tan θ) for θ = π/2⁶⁸ by
  `Real.sin_lt` and `Real.lt_tan`, the iterates trapped by exact
  rational arithmetic;
* assembly: the value π/(M·r) trapped in an interval of width
  10⁻³⁸ (below 10⁻³⁷).

Cited, not proved (the layer's analytic identification): for a
short-form cubic with three real roots e3 < e2 < e1, Landen's
transformation gives the period integral in the form
  Ω = π / ( √(e1-e3) · AGM(1, √((e1-e2)/(e1-e3))) )
(DLMF §19.8, §19.12). The Lean theorems below are statements
about the expression `Real.pi / (agmLimit * rReal)` built from
the certified quantities; the citation above is what identifies
that expression with the period integral.

Cross-checks (never inputs): at 80 digits the Landen AGM
formula and the period integral agree to 2.6·10⁻⁴², giving
Ω = 2.99345864623195962983200997945250817779…, inside this
certificate's trap. See `diag_omega37.py` alongside this file.
-/

namespace OmegaCert37

open Real

/-- If `y² ≤ x` and `y ≥ 0` then `y ≤ √x`. -/
theorem le_sqrt_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ x) : y ≤ Real.sqrt x :=
  (Real.le_sqrt hy (le_trans (sq_nonneg y) h)).mpr h

/-- If `x ≤ y²` and `y ≥ 0` then `√x ≤ y`. -/
theorem sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  calc Real.sqrt x ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
  _ = y := Real.sqrt_sq hy

section ShortForm

/-- The short-form change of variables is an exact polynomial
identity: with X = x and Y = y + 1/2, the two curve equations
differ by this identity, hence define the same curve. -/
theorem short_form_identity (x y : ℚ) :
    (y + 1 / 2) ^ 2 - (x ^ 3 - x + 1 / 4)
      = (y ^ 2 + y) - (x ^ 3 - x) := by ring

theorem short_form_iff (x y : ℚ) :
    (y + 1 / 2) ^ 2 = x ^ 3 - x + 1 / 4
      ↔ y ^ 2 + y = x ^ 3 - x := by
  have h := short_form_identity x y
  constructor <;> intro hh <;> linarith

/-- The invariant differential is preserved exactly (u = 1):
2y + a₁x + a₃ = 2y + 1 = 2Y for Y = y + 1/2, and dX = dx. -/
theorem differential_preserved (y : ℚ) : 2 * y + 1 = 2 * (y + 1 / 2) := by ring

/-- c₄, c₆ of the model (b₂=0, b₄=-2, b₆=1) and the resulting
short-form coefficients -c₄/48 = -1, -c₆/864 = 1/4. -/
theorem c_vals : (0 : ℚ) ^ 2 - 24 * (-2) = 48
    ∧ -(0 : ℚ) ^ 3 + 36 * (0 : ℚ) * (-2) - 216 * 1 = -216
    ∧ (-48 : ℚ) / 48 = -1 ∧ (216 : ℚ) / 864 = 1 / 4 := by norm_num

/-- Δ of the model, from the b-invariants b₂=0, b₄=-2, b₆=1,
b₈=-1. -/
theorem disc_val :
    -((0 : ℚ) ^ 2 * (-1)) - 8 * (-2) ^ 3 - 27 * 1 ^ 2 + 9 * 0 * (-2) * 1
      = 37 := by norm_num

end ShortForm

section Root

/-- The short-form cubic over ℝ: F(X) = X³ - X + 1/4. -/
noncomputable def F : ℝ → ℝ := fun x => x ^ 3 - x + 1 / 4

theorem F_continuous : Continuous F := by unfold F; fun_prop

/-- Rational brackets for the three real roots, width 10⁻⁴³. -/
def e1Lo : ℚ := 4187827176416615177224054495375151202020081 / 5000000000000000000000000000000000000000000

def e1Hi : ℚ := e1Lo + 1 / 10 ^ 43

def e2Lo : ℚ := 539188872810889116525875902698520008099887 / 2000000000000000000000000000000000000000000

def e2Hi : ℚ := e2Lo + 1 / 10 ^ 43

def e3Lo : ℚ := -11071598716887675937077488504242902444539599 / 10000000000000000000000000000000000000000000

def e3Hi : ℚ := e3Lo + 1 / 10 ^ 43

theorem F_e1Lo_neg : F (e1Lo : ℝ) < 0 := by
  have h : (e1Lo ^ 3 - e1Lo + 1 / 4 : ℚ) < 0 := by norm_num [e1Lo, e1Hi]
  have h2 : F (e1Lo : ℝ) = ((e1Lo ^ 3 - e1Lo + 1 / 4 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_e1Hi_pos : 0 < F (e1Hi : ℝ) := by
  have h : (0 : ℚ) < e1Hi ^ 3 - e1Hi + 1 / 4 := by norm_num [e1Lo, e1Hi]
  have h2 : F (e1Hi : ℝ) = ((e1Hi ^ 3 - e1Hi + 1 / 4 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_e2Lo_pos : 0 < F (e2Lo : ℝ) := by
  have h : (0 : ℚ) < e2Lo ^ 3 - e2Lo + 1 / 4 := by norm_num [e2Lo, e2Hi]
  have h2 : F (e2Lo : ℝ) = ((e2Lo ^ 3 - e2Lo + 1 / 4 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_e2Hi_neg : F (e2Hi : ℝ) < 0 := by
  have h : (e2Hi ^ 3 - e2Hi + 1 / 4 : ℚ) < 0 := by norm_num [e2Lo, e2Hi]
  have h2 : F (e2Hi : ℝ) = ((e2Hi ^ 3 - e2Hi + 1 / 4 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_e3Lo_neg : F (e3Lo : ℝ) < 0 := by
  have h : (e3Lo ^ 3 - e3Lo + 1 / 4 : ℚ) < 0 := by norm_num [e3Lo, e3Hi]
  have h2 : F (e3Lo : ℝ) = ((e3Lo ^ 3 - e3Lo + 1 / 4 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_e3Hi_pos : 0 < F (e3Hi : ℝ) := by
  have h : (0 : ℚ) < e3Hi ^ 3 - e3Hi + 1 / 4 := by norm_num [e3Lo, e3Hi]
  have h2 : F (e3Hi : ℝ) = ((e3Hi ^ 3 - e3Hi + 1 / 4 : ℚ) : ℝ) := by
    unfold F; push_cast; ring
  rw [h2]; exact_mod_cast h

theorem F_root1_exists : ∃ e : ℝ, e ∈ Set.Icc (e1Lo : ℝ) (e1Hi : ℝ) ∧ F e = 0 := by
  have hle : (e1Lo : ℝ) ≤ (e1Hi : ℝ) := by
    have h : e1Lo ≤ e1Hi := by
      rw [e1Hi]; simp [le_add_iff_nonneg_right]
    exact_mod_cast h
  have hmem : (0 : ℝ) ∈ Set.Icc (F (e1Lo : ℝ)) (F (e1Hi : ℝ)) :=
    ⟨le_of_lt F_e1Lo_neg, le_of_lt F_e1Hi_pos⟩
  have hIV := intermediate_value_Icc hle F_continuous.continuousOn hmem
  obtain ⟨e, heI, he0⟩ := hIV
  exact ⟨e, heI, he0⟩

theorem F_root2_exists : ∃ e : ℝ, e ∈ Set.Icc (e2Lo : ℝ) (e2Hi : ℝ) ∧ F e = 0 := by
  have hle : (e2Lo : ℝ) ≤ (e2Hi : ℝ) := by
    have h : e2Lo ≤ e2Hi := by
      rw [e2Hi]; simp [le_add_iff_nonneg_right]
    exact_mod_cast h
  have hmem : (0 : ℝ) ∈ Set.Icc (F (e2Hi : ℝ)) (F (e2Lo : ℝ)) :=
    ⟨le_of_lt F_e2Hi_neg, le_of_lt F_e2Lo_pos⟩
  have hIV := intermediate_value_Icc' hle F_continuous.continuousOn hmem
  obtain ⟨e, heI, he0⟩ := hIV
  exact ⟨e, heI, he0⟩

theorem F_root3_exists : ∃ e : ℝ, e ∈ Set.Icc (e3Lo : ℝ) (e3Hi : ℝ) ∧ F e = 0 := by
  have hle : (e3Lo : ℝ) ≤ (e3Hi : ℝ) := by
    have h : e3Lo ≤ e3Hi := by
      rw [e3Hi]; simp [le_add_iff_nonneg_right]
    exact_mod_cast h
  have hmem : (0 : ℝ) ∈ Set.Icc (F (e3Lo : ℝ)) (F (e3Hi : ℝ)) :=
    ⟨le_of_lt F_e3Lo_neg, le_of_lt F_e3Hi_pos⟩
  have hIV := intermediate_value_Icc hle F_continuous.continuousOn hmem
  obtain ⟨e, heI, he0⟩ := hIV
  exact ⟨e, heI, he0⟩

/-- The three real roots of F, chosen classically from the
brackets. -/
noncomputable def e1Root : ℝ := Classical.choose F_root1_exists

noncomputable def e2Root : ℝ := Classical.choose F_root2_exists

noncomputable def e3Root : ℝ := Classical.choose F_root3_exists

theorem e1Root_mem : e1Root ∈ Set.Icc (e1Lo : ℝ) (e1Hi : ℝ) :=
  (Classical.choose_spec F_root1_exists).1

theorem e2Root_mem : e2Root ∈ Set.Icc (e2Lo : ℝ) (e2Hi : ℝ) :=
  (Classical.choose_spec F_root2_exists).1

theorem e3Root_mem : e3Root ∈ Set.Icc (e3Lo : ℝ) (e3Hi : ℝ) :=
  (Classical.choose_spec F_root3_exists).1

theorem e1Root_eq : F e1Root = 0 := (Classical.choose_spec F_root1_exists).2

theorem e2Root_eq : F e2Root = 0 := (Classical.choose_spec F_root2_exists).2

theorem e3Root_eq : F e3Root = 0 := (Classical.choose_spec F_root3_exists).2

/-- The brackets are disjoint: e3Hi < e2Lo and e2Hi < e1Lo as
rationals. -/
theorem e3Hi_lt_e2Lo : e3Hi < e2Lo := by norm_num [e3Lo, e3Hi, e2Lo]

theorem e2Hi_lt_e1Lo : e2Hi < e1Lo := by norm_num [e2Lo, e2Hi, e1Lo]

theorem e3Root_lt_e2Root : e3Root < e2Root :=
  lt_of_le_of_lt e3Root_mem.2
    (lt_of_lt_of_le (by exact_mod_cast e3Hi_lt_e2Lo) e2Root_mem.1)

theorem e2Root_lt_e1Root : e2Root < e1Root :=
  lt_of_le_of_lt e2Root_mem.2
    (lt_of_lt_of_le (by exact_mod_cast e2Hi_lt_e1Lo) e1Root_mem.1)

theorem e3Root_lt_e1Root : e3Root < e1Root :=
  lt_trans e3Root_lt_e2Root e2Root_lt_e1Root

/-- The root equations in unfolded form. -/
theorem hF1 : e1Root ^ 3 - e1Root + 1 / 4 = 0 := by
  have h := e1Root_eq
  unfold F at h
  exact h

theorem hF2 : e2Root ^ 3 - e2Root + 1 / 4 = 0 := by
  have h := e2Root_eq
  unfold F at h
  exact h

theorem hF3 : e3Root ^ 3 - e3Root + 1 / 4 = 0 := by
  have h := e3Root_eq
  unfold F at h
  exact h

/-- Pairwise quadratic identities from the root equations:
subtracting F(ei) = F(ej) and cancelling (ei - ej) ≠ 0. -/
theorem hA : e1Root ^ 2 + e1Root * e2Root + e2Root ^ 2 = 1 := by
  have hprod : (e1Root - e2Root) * (e1Root ^ 2 + e1Root * e2Root + e2Root ^ 2 - 1) = 0 := by
    linear_combination hF1 - hF2
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) (ne_of_gt e2Root_lt_e1Root)
  · linarith

theorem hB : e1Root ^ 2 + e1Root * e3Root + e3Root ^ 2 = 1 := by
  have hprod : (e1Root - e3Root) * (e1Root ^ 2 + e1Root * e3Root + e3Root ^ 2 - 1) = 0 := by
    linear_combination hF1 - hF3
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) (ne_of_gt e3Root_lt_e1Root)
  · linarith

theorem hC : e2Root ^ 2 + e2Root * e3Root + e3Root ^ 2 = 1 := by
  have hprod : (e2Root - e3Root) * (e2Root ^ 2 + e2Root * e3Root + e3Root ^ 2 - 1) = 0 := by
    linear_combination hF2 - hF3
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) (ne_of_gt e3Root_lt_e2Root)
  · linarith

/-- s₁ = e1 + e2 + e3 = 0: subtract hA and hC and cancel
(e1 - e3) ≠ 0. -/
theorem hs1 : e1Root + e2Root + e3Root = 0 := by
  have hsub : (e1Root - e3Root) * (e1Root + e2Root + e3Root) = 0 := by
    linear_combination hA - hC
  rcases mul_eq_zero.mp hsub with h | h
  · exact absurd (sub_eq_zero.mp h) (ne_of_gt e3Root_lt_e1Root)
  · exact h

/-- The pairwise products, from the quadratic identities and
s₁ = 0. -/
theorem p12 : e1Root * e2Root = e3Root ^ 2 - 1 := by
  linear_combination -hA + (e1Root + e2Root - e3Root) * hs1

theorem p13 : e1Root * e3Root = e2Root ^ 2 - 1 := by
  linear_combination -hB + (e1Root + e3Root - e2Root) * hs1

theorem p23 : e2Root * e3Root = e1Root ^ 2 - 1 := by
  linear_combination -hC + (e2Root + e3Root - e1Root) * hs1

/-- s₂ = e1e2 + e1e3 + e2e3 = -1. -/
theorem hs2 : e1Root * e2Root + e1Root * e3Root + e2Root * e3Root = -1 := by
  linarith [p12, p13, p23, hA]

/-- s₃ = e1e2e3 = -1/4. -/
theorem hs3 : e1Root * e2Root * e3Root = -1 / 4 := by
  linear_combination e3Root * p12 + hF3

/-- Factorisation over the roots: F(X) = (X - e1)(X - e2)(X - e3). -/
theorem F_factor (x : ℝ) :
    F x = (x - e1Root) * (x - e2Root) * (x - e3Root) := by
  unfold F
  linear_combination x ^ 2 * hs1 - x * hs2 + hs3

end Root

section Derived

/-- u = e1 - e3: the Landen span. -/
noncomputable def uReal : ℝ := e1Root - e3Root

/-- v = e1 - e2. -/
noncomputable def vReal : ℝ := e1Root - e2Root

def uLo : ℚ := 243090663371511328644069968687415060607247/125000000000000000000000000000000000000000

def uHi : ℚ := 9723626534860453145762798747496602424289881/5000000000000000000000000000000000000000000

def vLo : ℚ := 2839854994389392385909364738628851181770363/5000000000000000000000000000000000000000000

def vHi : ℚ := 709963748597348096477341184657212795442591/1250000000000000000000000000000000000000000

def b0Lo : ℚ := 27021157685434935596410619120248109150093513/50000000000000000000000000000000000000000000

def b0Hi : ℚ := 54042315370869871192821238240496218300187039/100000000000000000000000000000000000000000000

def rLo : ℚ := 139453408239888157605941295229659336671582693/100000000000000000000000000000000000000000000

def rHi : ℚ := 139453408239888157605941295229659336671582701/100000000000000000000000000000000000000000000

/-- The interval endpoints are the bracket differences, exactly
as in the data generator. -/
theorem uLo_eq : uLo = e1Lo - e3Hi := by norm_num [uLo, e1Lo, e3Lo, e3Hi]

theorem uHi_eq : uHi = e1Hi - e3Lo := by norm_num [uHi, e1Lo, e1Hi, e3Lo]

theorem vLo_eq : vLo = e1Lo - e2Hi := by norm_num [vLo, e1Lo, e2Lo, e2Hi]

theorem vHi_eq : vHi = e1Hi - e2Lo := by norm_num [vHi, e1Lo, e1Hi, e2Lo]

theorem u_mem : (uLo : ℝ) ≤ uReal ∧ uReal ≤ (uHi : ℝ) := by
  have e1 : ((uLo : ℚ) : ℝ) = (e1Lo : ℝ) - (e3Hi : ℝ) := by
    rw [uLo_eq]; push_cast; ring
  have e2 : ((uHi : ℚ) : ℝ) = (e1Hi : ℝ) - (e3Lo : ℝ) := by
    rw [uHi_eq]; push_cast; ring
  constructor
  · rw [e1]
    show (e1Lo : ℝ) - (e3Hi : ℝ) ≤ e1Root - e3Root
    linarith [e1Root_mem.1, e3Root_mem.2]
  · rw [e2]
    show e1Root - e3Root ≤ (e1Hi : ℝ) - (e3Lo : ℝ)
    linarith [e1Root_mem.2, e3Root_mem.1]

theorem v_mem : (vLo : ℝ) ≤ vReal ∧ vReal ≤ (vHi : ℝ) := by
  have e1 : ((vLo : ℚ) : ℝ) = (e1Lo : ℝ) - (e2Hi : ℝ) := by
    rw [vLo_eq]; push_cast; ring
  have e2 : ((vHi : ℚ) : ℝ) = (e1Hi : ℝ) - (e2Lo : ℝ) := by
    rw [vHi_eq]; push_cast; ring
  constructor
  · rw [e1]
    show (e1Lo : ℝ) - (e2Hi : ℝ) ≤ e1Root - e2Root
    linarith [e1Root_mem.1, e2Root_mem.2]
  · rw [e2]
    show e1Root - e2Root ≤ (e1Hi : ℝ) - (e2Lo : ℝ)
    linarith [e1Root_mem.2, e2Root_mem.1]

theorem uLo_pos : (0 : ℚ) < uLo := by norm_num [uLo]

theorem uHi_pos : (0 : ℚ) < uHi := by norm_num [uHi]

theorem vLo_pos : (0 : ℚ) < vLo := by norm_num [vLo]

theorem vHi_lt_uLo : vHi < uLo := by norm_num [vHi, uLo]

theorem uReal_pos : 0 < uReal :=
  lt_of_lt_of_le (by exact_mod_cast uLo_pos) u_mem.1

theorem vReal_pos : 0 < vReal :=
  lt_of_lt_of_le (by exact_mod_cast vLo_pos) v_mem.1

theorem vReal_lt_uReal : vReal < uReal :=
  lt_of_le_of_lt v_mem.2 (lt_of_lt_of_le (by exact_mod_cast vHi_lt_uLo) u_mem.1)

/-- b0 = √(v/u): the Landen AGM starting value. -/
noncomputable def b0Real : ℝ := Real.sqrt (vReal / uReal)

theorem b0_trap : (b0Lo : ℝ) ≤ b0Real ∧ b0Real ≤ (b0Hi : ℝ) := by
  have huHi : (0 : ℝ) < (uHi : ℝ) := by exact_mod_cast uHi_pos
  have huLo : (0 : ℝ) < (uLo : ℝ) := by exact_mod_cast uLo_pos
  constructor
  · apply le_sqrt_of_sq_le (y := (b0Lo : ℝ))
    · have h : (0 : ℚ) ≤ b0Lo := by norm_num [b0Lo]
      exact_mod_cast h
    · calc (b0Lo : ℝ) ^ 2 = ((b0Lo ^ 2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((vLo / uHi : ℚ) : ℝ) := by
          have h : b0Lo ^ 2 ≤ vLo / uHi := by norm_num [b0Lo, vLo, uHi]
          exact_mod_cast h
      _ = (vLo : ℝ) / (uHi : ℝ) := by push_cast; ring
      _ ≤ vReal / uReal := by
          rw [div_le_div_iff₀ huHi uReal_pos]
          calc (vLo : ℝ) * uReal ≤ vReal * uReal :=
              mul_le_mul_of_nonneg_right v_mem.1 uReal_pos.le
          _ ≤ vReal * (uHi : ℝ) :=
              mul_le_mul_of_nonneg_left u_mem.2 vReal_pos.le
  · apply sqrt_le_of_le_sq (y := (b0Hi : ℝ))
    · have h : (0 : ℚ) ≤ b0Hi := by norm_num [b0Hi]
      exact_mod_cast h
    · have hstep : vReal / uReal ≤ (vHi : ℝ) / (uLo : ℝ) := by
        apply (div_le_div_iff₀ uReal_pos huLo).mpr
        exact le_trans (mul_le_mul_of_nonneg_left u_mem.1 vReal_pos.le)
          (mul_le_mul_of_nonneg_right v_mem.2 uReal_pos.le)
      calc vReal / uReal ≤ (vHi : ℝ) / (uLo : ℝ) := hstep
      _ = ((vHi / uLo : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((b0Hi ^ 2 : ℚ) : ℝ) := by
          have h : vHi / uLo ≤ b0Hi ^ 2 := by norm_num [vHi, uLo, b0Hi]
          exact_mod_cast h
      _ = (b0Hi : ℝ) ^ 2 := by push_cast; ring

theorem b0_pos : 0 < b0Real :=
  Real.sqrt_pos_of_pos (div_pos vReal_pos uReal_pos)

theorem b0_lt_one : b0Real < 1 := by
  have h : vReal / uReal < 1 := (div_lt_one uReal_pos).mpr vReal_lt_uReal
  have h2 : Real.sqrt (vReal / uReal) < 1 :=
    lt_of_lt_of_eq (Real.sqrt_lt_sqrt (div_nonneg vReal_pos.le uReal_pos.le) h)
      Real.sqrt_one
  exact h2

/-- r = √u = √(e1 - e3). -/
noncomputable def rReal : ℝ := Real.sqrt uReal

theorem r_trap : (rLo : ℝ) ≤ rReal ∧ rReal ≤ (rHi : ℝ) := by
  constructor
  · apply le_sqrt_of_sq_le (y := (rLo : ℝ))
    · have h : (0 : ℚ) ≤ rLo := by norm_num [rLo]
      exact_mod_cast h
    · calc (rLo : ℝ) ^ 2 = ((rLo ^ 2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ (uLo : ℝ) := by
          have h : rLo ^ 2 ≤ uLo := by norm_num [rLo, uLo]
          exact_mod_cast h
      _ ≤ uReal := u_mem.1
  · apply sqrt_le_of_le_sq (y := (rHi : ℝ))
    · have h : (0 : ℚ) ≤ rHi := by norm_num [rHi]
      exact_mod_cast h
    · calc uReal ≤ (uHi : ℝ) := u_mem.2
      _ ≤ ((rHi ^ 2 : ℚ) : ℝ) := by
          have h : uHi ≤ rHi ^ 2 := by norm_num [uHi, rHi]
          exact_mod_cast h
      _ = (rHi : ℝ) ^ 2 := by push_cast; ring

end Derived

section AGM

/-- The real AGM iteration for M = AGM(1, b0), b0 = √((e1-e2)/(e1-e3)), defined by
primitive recursion so the unfolding lemmas hold by `rfl`. -/
noncomputable def agmPair : ℕ → ℝ × ℝ :=
  fun n => Nat.rec (motive := fun _ => ℝ × ℝ) (1, b0Real)
    (fun _ p => ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))) n

theorem agmPair_zero : agmPair 0 = (1, b0Real) := rfl

theorem agmPair_succ (n : ℕ) :
    agmPair (n + 1) = (((agmPair n).1 + (agmPair n).2) / 2,
      Real.sqrt ((agmPair n).1 * (agmPair n).2)) := rfl

theorem agmPair_succ_fst (n : ℕ) :
    (agmPair (n + 1)).1 = ((agmPair n).1 + (agmPair n).2) / 2 := rfl

theorem agmPair_succ_snd (n : ℕ) :
    (agmPair (n + 1)).2 = Real.sqrt ((agmPair n).1 * (agmPair n).2) := rfl

theorem agm_pos : ∀ n, 0 < (agmPair n).2 ∧ (agmPair n).2 ≤ (agmPair n).1
    ∧ (agmPair n).1 ≤ 1 := by
  intro n
  induction n with
  | zero =>
    rw [agmPair_zero]
    exact ⟨b0_pos, b0_lt_one.le, le_refl 1⟩
  | succ n ih =>
    rw [agmPair_succ]
    obtain ⟨hb0, hba, ha1⟩ := ih
    have ha0 : 0 < (agmPair n).1 := lt_of_lt_of_le hb0 hba
    refine ⟨?_, ?_, ?_⟩
    · exact Real.sqrt_pos_of_pos (mul_pos ha0 hb0)
    · have h := sq_nonneg (Real.sqrt (agmPair n).1 - Real.sqrt (agmPair n).2)
      rw [sub_sq, Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le] at h
      have h2 : Real.sqrt ((agmPair n).1 * (agmPair n).2)
          = Real.sqrt (agmPair n).1 * Real.sqrt (agmPair n).2 :=
        Real.sqrt_mul ha0.le _
      show Real.sqrt ((agmPair n).1 * (agmPair n).2)
        ≤ ((agmPair n).1 + (agmPair n).2) / 2
      rw [h2]
      linarith [h]
    · show ((agmPair n).1 + (agmPair n).2) / 2 ≤ 1
      linarith

theorem agm_b_mono : ∀ n, (agmPair n).2 ≤ (agmPair (n + 1)).2 := by
  intro n
  rw [agmPair_succ]
  apply le_sqrt_of_sq_le (agm_pos n).1.le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (agm_pos n).2.1 (agm_pos n).1.le

theorem agm_a_anti : ∀ n, (agmPair (n + 1)).1 ≤ (agmPair n).1 := by
  intro n
  rw [agmPair_succ]
  have h := (agm_pos n).2.1
  show ((agmPair n).1 + (agmPair n).2) / 2 ≤ (agmPair n).1
  linarith

/-- The AGM limit, as the supremum of the increasing b-sequence. -/
noncomputable def agmLimit : ℝ := ⨆ n, (agmPair n).2

theorem agm_bdd : BddAbove (Set.range fun n => (agmPair n).2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_trans (agm_pos n).2.1 (agm_pos n).2.2

theorem agm_b_le_limit (n : ℕ) : (agmPair n).2 ≤ agmLimit :=
  le_ciSup agm_bdd n

theorem agm_limit_le_a (n : ℕ) : agmLimit ≤ (agmPair n).1 := by
  apply ciSup_le
  intro k
  rcases le_or_gt k n with h | h
  · exact le_trans ((monotone_nat_of_le_succ agm_b_mono) h) (agm_pos n).2.1
  · exact le_trans (agm_pos k).2.1 ((antitone_nat_of_succ_le (f := fun n => (agmPair n).1) agm_a_anti) h.le)

/-- One AGM step, trapped: if the real pair (a, b) lies in the
rational box, the next pair lies in the next rational box, provided
the four rational side conditions (averages and squared products)
hold. -/
theorem agm_trap_step {a b alo ahi blo bhi alo' ahi' blo' bhi' : ℝ}
    (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi)
    (hpos : 0 ≤ alo ∧ 0 ≤ blo)
    (havg_lo : alo' ≤ (alo + blo) / 2) (havg_hi : (ahi + bhi) / 2 ≤ ahi')
    (hsq_lo : blo' ^ 2 ≤ alo * blo) (hsq_hi : ahi * bhi ≤ bhi' ^ 2)
    (hblo' : 0 ≤ blo') (hbhi' : 0 ≤ bhi') :
    alo' ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ ahi'
      ∧ blo' ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ bhi' := by
  refine ⟨le_trans havg_lo (by linarith [ha.1, hb.1]),
    le_trans (by linarith [ha.2, hb.2]) havg_hi, ?_, ?_⟩
  · apply le_sqrt_of_sq_le hblo'
    exact le_trans hsq_lo (mul_le_mul ha.1 hb.1 hpos.2 (le_trans hpos.1 ha.1))
  · apply sqrt_le_of_le_sq hbhi'
    exact le_trans (mul_le_mul ha.2 hb.2 (le_trans hpos.2 hb.1)
      (le_trans hpos.1 (le_trans ha.1 ha.2))) hsq_hi

end AGM

theorem agm_trap0 : (1 : ℝ) ≤ (agmPair 0).1 ∧ (agmPair 0).1 ≤ 1
    ∧ ((b0Lo : ℚ) : ℝ) ≤ (agmPair 0).2 ∧ (agmPair 0).2 ≤ ((b0Hi : ℚ) : ℝ) := by
  rw [agmPair_zero]
  exact ⟨le_refl 1, le_refl 1, b0_trap.1, b0_trap.2⟩

theorem agm_trap1 : ((77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 1).1 ∧ (agmPair 1).1 ≤ ((154042315370869871192821238240496218300187039/200000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 1).2 ∧ (agmPair 1).2 ≤ ((36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 0).1) (b := (agmPair 0).2)
    (alo := (1 : ℝ)) (ahi := (1 : ℝ)) (blo := ((27021157685434935596410619120248109150093513/50000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((54042315370869871192821238240496218300187039/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((154042315370869871192821238240496218300187039/200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap0.1, agm_trap0.2.1⟩ ⟨agm_trap0.2.2.1, agm_trap0.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 27021157685434935596410619120248109150093513/50000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000 : ℚ) ≤ (1 + 27021157685434935596410619120248109150093513/50000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (1 + 54042315370869871192821238240496218300187039/100000000000000000000000000000000000000000000) / 2 ≤ (154042315370869871192821238240496218300187039/200000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1 : ℚ) * (27021157685434935596410619120248109150093513/50000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (1 : ℚ) * (54042315370869871192821238240496218300187039/100000000000000000000000000000000000000000000 : ℚ) ≤ (36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000))
  rw [show (agmPair 1).1 = ((agmPair 0).1 + (agmPair 0).2) / 2 from agmPair_succ_fst 0,
    show (agmPair 1).2 = Real.sqrt ((agmPair 0).1 * (agmPair 0).2) from agmPair_succ_snd 0]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap2 : ((30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 2).1 ∧ (agmPair 2).1 ≤ ((301069272587388327159533021311642749557796963/400000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 2).2 ∧ (agmPair 2).2 ≤ ((75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 1).1) (b := (agmPair 1).2)
    (alo := ((77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((154042315370869871192821238240496218300187039/200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((301069272587388327159533021311642749557796963/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap1.1, agm_trap1.2.1⟩ ⟨agm_trap1.2.2.1, agm_trap1.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000 : ℚ) ≤ (77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000 + 9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (154042315370869871192821238240496218300187039/200000000000000000000000000000000000000000000 + 36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000) / 2 ≤ (301069272587388327159533021311642749557796963/400000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (77021157685434935596410619120248109150093513/100000000000000000000000000000000000000000000 : ℚ) * (9189184826032403497919486441946658203600619/12500000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (154042315370869871192821238240496218300187039/200000000000000000000000000000000000000000000 : ℚ) * (36756739304129613991677945767786632814402481/50000000000000000000000000000000000000000000 : ℚ) ≤ (75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000))
  rw [show (agmPair 2).1 = ((agmPair 1).1 + (agmPair 1).2) / 2 from agmPair_succ_fst 1,
    show (agmPair 2).2 = Real.sqrt ((agmPair 1).1 * (agmPair 1).2) from agmPair_succ_snd 1]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap3 : ((301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 3).1 ∧ (agmPair 3).1 ≤ ((602056799980576684054144230774826325500074647/800000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 3).2 ∧ (agmPair 3).2 ≤ ((1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 2).1) (b := (agmPair 2).2)
    (alo := ((30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((301069272587388327159533021311642749557796963/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((602056799980576684054144230774826325500074647/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap2.1, agm_trap2.2.1⟩ ⟨agm_trap2.2.2.1, agm_trap2.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000 : ℚ) ≤ (30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000 + 18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (301069272587388327159533021311642749557796963/400000000000000000000000000000000000000000000 + 75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000) / 2 ≤ (602056799980576684054144230774826325500074647/800000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (30106927258738832715953302131164274955779693/40000000000000000000000000000000000000000000 : ℚ) * (18811720462074272305913200591448973496392353/25000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (301069272587388327159533021311642749557796963/400000000000000000000000000000000000000000000 : ℚ) * (75246881848297089223652802365795893985569421/100000000000000000000000000000000000000000000 : ℚ) ≤ (1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000))
  rw [show (agmPair 3).1 = ((agmPair 2).1 + (agmPair 2).2) / 2 from agmPair_succ_fst 2,
    show (agmPair 3).2 = Real.sqrt ((agmPair 2).1 * (agmPair 2).2) from agmPair_succ_snd 2]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap4 : ((602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 4).1 ∧ (agmPair 4).1 ≤ ((1204113594411613187012560112748332771229083047/1600000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 4).2 ∧ (agmPair 4).2 ≤ ((9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 3).1) (b := (agmPair 3).2)
    (alo := ((301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((602056799980576684054144230774826325500074647/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((1204113594411613187012560112748332771229083047/1600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap3.1, agm_trap3.2.1⟩ ⟨agm_trap3.2.2.1, agm_trap3.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000 : ℚ) ≤ (301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000 + 1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (602056799980576684054144230774826325500074647/800000000000000000000000000000000000000000000 + 1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000) / 2 ≤ (1204113594411613187012560112748332771229083047/1600000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (301028399990288342027072115387413162750037289/400000000000000000000000000000000000000000000 : ℚ) * (1881427482596989071745049631167207642903151/2500000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (602056799980576684054144230774826325500074647/800000000000000000000000000000000000000000000 : ℚ) * (1505141986077591257396039704933766114322521/2000000000000000000000000000000000000000000 : ℚ) ≤ (9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000))
  rw [show (agmPair 4).1 = ((agmPair 3).1 + (agmPair 3).2) / 2 from agmPair_succ_fst 3,
    show (agmPair 4).2 = Real.sqrt ((agmPair 3).1 * (agmPair 3).2) from agmPair_succ_snd 3]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap5 : ((1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 5).1 ∧ (agmPair 5).1 ≤ ((2408227188823226361236710409126693841041389351/3200000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 5).2 ∧ (agmPair 5).2 ≤ ((37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 4).1) (b := (agmPair 4).2)
    (alo := ((602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((1204113594411613187012560112748332771229083047/1600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((2408227188823226361236710409126693841041389351/3200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap4.1, agm_trap4.2.1⟩ ⟨agm_trap4.2.2.1, agm_trap4.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000 : ℚ) ≤ (602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000 + 37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (1204113594411613187012560112748332771229083047/1600000000000000000000000000000000000000000000 + 9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000) / 2 ≤ (2408227188823226361236710409126693841041389351/3200000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (602056797205806593506280056374166385614541449/800000000000000000000000000000000000000000000 : ℚ) * (37628549825362911694504696761823783431634567/50000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (1204113594411613187012560112748332771229083047/1600000000000000000000000000000000000000000000 : ℚ) * (9407137456340727923626174190455945857908643/12500000000000000000000000000000000000000000 : ℚ) ≤ (37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000))
  rw [show (agmPair 5).1 = ((agmPair 4).1 + (agmPair 4).2) / 2 from agmPair_succ_fst 4,
    show (agmPair 5).2 = Real.sqrt ((agmPair 4).1 * (agmPair 4).2) from agmPair_succ_snd 4]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap6 : ((2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 6).1 ∧ (agmPair 6).1 ≤ ((4816454377646452722473420818253387648127629799/6400000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 6).2 ∧ (agmPair 6).2 ≤ ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 5).1) (b := (agmPair 5).2)
    (alo := ((1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((2408227188823226361236710409126693841041389351/3200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((4816454377646452722473420818253387648127629799/6400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap5.1, agm_trap5.2.1⟩ ⟨agm_trap5.2.2.1, agm_trap5.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000 : ℚ) ≤ (1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000 + 75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (2408227188823226361236710409126693841041389351/3200000000000000000000000000000000000000000000 + 37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000) / 2 ≤ (4816454377646452722473420818253387648127629799/6400000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1204113594411613180618355204563346920520694521/1600000000000000000000000000000000000000000000 : ℚ) * (75257099650725823788647200285209181471445003/100000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (2408227188823226361236710409126693841041389351/3200000000000000000000000000000000000000000000 : ℚ) * (37628549825362911894323600142604590735722507/50000000000000000000000000000000000000000000 : ℚ) ≤ (9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000))
  rw [show (agmPair 6).1 = ((agmPair 5).1 + (agmPair 5).2) / 2 from agmPair_succ_fst 5,
    show (agmPair 6).2 = Real.sqrt ((agmPair 5).1 * (agmPair 5).2) from agmPair_succ_snd 5]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap7 : ((4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 7).1 ∧ (agmPair 7).1 ≤ ((9632908755292905444946841636506775296255259623/12800000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 7).2 ∧ (agmPair 7).2 ≤ ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 6).1) (b := (agmPair 6).2)
    (alo := ((2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((4816454377646452722473420818253387648127629799/6400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((9632908755292905444946841636506775296255259623/12800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap6.1, agm_trap6.2.1⟩ ⟨agm_trap6.2.2.1, agm_trap6.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000 : ℚ) ≤ (2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000 + 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (4816454377646452722473420818253387648127629799/6400000000000000000000000000000000000000000000 + 9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000) / 2 ≤ (9632908755292905444946841636506775296255259623/12800000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (2408227188823226361236710409126693824063814569/3200000000000000000000000000000000000000000000 : ℚ) * (15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (4816454377646452722473420818253387648127629799/6400000000000000000000000000000000000000000000 : ℚ) * (9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) ≤ (9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000))
  rw [show (agmPair 7).1 = ((agmPair 6).1 + (agmPair 6).2) / 2 from agmPair_succ_fst 6,
    show (agmPair 7).2 = Real.sqrt ((agmPair 6).1 * (agmPair 6).2) from agmPair_succ_snd 6]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem agm_trap8 : ((9632908755292905444946841636506775296255258249/12800000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 8).1 ∧ (agmPair 8).1 ≤ ((19265817510585810889893683273013550592510519271/25600000000000000000000000000000000000000000000 : ℚ) : ℝ) ∧
    ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ (agmPair 8).2 ∧ (agmPair 8).2 ≤ ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h := agm_trap_step (a := (agmPair 7).1) (b := (agmPair 7).2)
    (alo := ((4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi := ((9632908755292905444946841636506775296255259623/12800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo := ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi := ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    (alo' := ((9632908755292905444946841636506775296255258249/12800000000000000000000000000000000000000000000 : ℚ) : ℝ)) (ahi' := ((19265817510585810889893683273013550592510519271/25600000000000000000000000000000000000000000000 : ℚ) : ℝ)) (blo' := ((15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) : ℝ)) (bhi' := ((9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) : ℝ))
    ⟨agm_trap7.1, agm_trap7.2.1⟩ ⟨agm_trap7.2.2.1, agm_trap7.2.2.2⟩
    ⟨(by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000)), (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000))⟩
    (by exact_mod_cast (by norm_num : (9632908755292905444946841636506775296255258249/12800000000000000000000000000000000000000000000 : ℚ) ≤ (4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000 + 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000) / 2))
    (by exact_mod_cast (by norm_num : (9632908755292905444946841636506775296255259623/12800000000000000000000000000000000000000000000 + 9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000) / 2 ≤ (19265817510585810889893683273013550592510519271/25600000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (4816454377646452722473420818253387648127629129/6400000000000000000000000000000000000000000000 : ℚ) * (15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000 : ℚ)))
    (by exact_mod_cast (by norm_num : (9632908755292905444946841636506775296255259623/12800000000000000000000000000000000000000000000 : ℚ) * (9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) ≤ (9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 15051419930145164757729440057041836400398841/20000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 9407137456340727973580900035651147750249277/12500000000000000000000000000000000000000000))
  rw [show (agmPair 8).1 = ((agmPair 7).1 + (agmPair 7).2) / 2 from agmPair_succ_fst 7,
    show (agmPair 8).2 = Real.sqrt ((agmPair 7).1 * (agmPair 7).2) from agmPair_succ_snd 7]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
def MLo : ℚ := 15051419930145164757729440057041836400398841 / 20000000000000000000000000000000000000000000

def MHi : ℚ := 19265817510585810889893683273013550592510519271 / 25600000000000000000000000000000000000000000000

theorem agmLimit_trap : (MLo : ℝ) ≤ agmLimit ∧ agmLimit ≤ (MHi : ℝ) := by
  refine ⟨le_trans ?_ (agm_b_le_limit 8), le_trans (agm_limit_le_a 8) ?_⟩
  · show ((15051419930145164757729440057041836400398841 / 20000000000000000000000000000000000000000000 : ℚ) : ℝ)
      ≤ (agmPair 8).2
    exact agm_trap8.2.2.1
  · show (agmPair 8).1
      ≤ ((19265817510585810889893683273013550592510519271 / 25600000000000000000000000000000000000000000000 : ℚ) : ℝ)
    exact agm_trap8.2.1

section Pi

theorem one_add_tan_sq {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow]
  field_simp
  exact Real.cos_sq_add_sin_sq θ

theorem sqrt_one_add_tan_sq {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have h2 : Real.sqrt (1 / Real.cos θ ^ 2) = Real.sqrt ((1 / Real.cos θ) ^ 2) := by
    rw [div_pow, one_pow]
  rw [one_add_tan_sq hc.ne', h2, Real.sqrt_sq (one_div_nonneg.mpr hc.le)]

/-- The tan half-angle step in the stable form:
tan(θ/2) = tan θ / (√(1 + tan²θ) + 1). -/
theorem tan_half {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < π / 2) :
    Real.tan (θ / 2) = Real.tan θ / (Real.sqrt (1 + Real.tan θ ^ 2) + 1) := by
  have hmem : θ ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hθ2⟩
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hmem
  have hc2 : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have key : Real.sin (θ / 2) * (1 + Real.cos θ)
      = Real.cos (θ / 2) * Real.sin θ := by
    rw [hsin, hcos]; ring
  have hsqrt : Real.sqrt (1 + Real.tan θ ^ 2) = 1 / Real.cos θ :=
    sqrt_one_add_tan_sq hmem
  rw [hsqrt, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have e1 : (Real.sin θ / Real.cos θ) / (1 / Real.cos θ + 1)
      = Real.sin θ / (1 + Real.cos θ) := by
    field_simp [hc.ne']
  rw [e1, eq_div_iff (ne_of_gt (by linarith [hc] : (0 : ℝ) < 1 + Real.cos θ)),
    div_mul_eq_mul_div, div_eq_iff hc2.ne']
  linear_combination key

/-- The real tan iterates: tanSeq n = tan(π / 2^(n+2)). -/
noncomputable def tanSeq : ℕ → ℝ := fun n => Real.tan (π / 2 ^ (n + 2))

theorem tanSeq_zero : tanSeq 0 = 1 := by
  have h : tanSeq 0 = Real.tan (π / 4) := by
    show Real.tan (π / 2 ^ (0 + 2)) = Real.tan (π / 4)
    congr 1
    norm_num
  rw [h, Real.tan_pi_div_four]

theorem tanSeq_succ (n : ℕ) :
    tanSeq (n + 1) = tanSeq n / (Real.sqrt (1 + tanSeq n ^ 2) + 1) := by
  have hθ : (π : ℝ) / 2 ^ (n + 1 + 2) = (π / 2 ^ (n + 2)) / 2 := by
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, pow_succ]
    field_simp
  have hpos : (0 : ℝ) < π / 2 ^ (n + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hlt : π / 2 ^ (n + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (n + 2) ≤ π / 4 := by
      rw [show n + 2 = 2 + n by ring, pow_add,
        div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 2 * 2 ^ n)
          (by norm_num : (0 : ℝ) < 4)]
      have h2 : (1 : ℝ) ≤ 2 ^ n := by
        have hh := Nat.one_le_pow n 2 (by norm_num)
        exact_mod_cast hh
      nlinarith [Real.pi_pos, h2]
    linarith [Real.pi_pos]
  show Real.tan (π / 2 ^ (n + 1 + 2)) = tanSeq n / (Real.sqrt (1 + tanSeq n ^ 2) + 1)
  rw [hθ]
  exact tan_half hpos hlt

/-- One tan step, trapped: if t lies in the rational box and the
rational u-box traps √(1 + t²) (via the squared side conditions),
then t/(√(1+t²)+1) lies in the next rational box. -/
theorem tan_trap_step {t tlo thi tlo' thi' ulo uhi : ℝ}
    (ht : tlo ≤ t ∧ t ≤ thi) (hpos : 0 < tlo)
    (hsq_lo : ulo ^ 2 ≤ 1 + tlo ^ 2) (hsq_hi : 1 + thi ^ 2 ≤ uhi ^ 2)
    (hulo : 0 ≤ ulo) (huhi : 0 ≤ uhi)
    (hlo' : tlo' ≤ tlo / (uhi + 1)) (hhi' : thi / (ulo + 1) ≤ thi') :
    tlo' ≤ t / (Real.sqrt (1 + t ^ 2) + 1)
      ∧ t / (Real.sqrt (1 + t ^ 2) + 1) ≤ thi' := by
  have hu_lo : ulo ≤ Real.sqrt (1 + t ^ 2) :=
    le_sqrt_of_sq_le hulo
      (le_trans hsq_lo (by
        have h := pow_le_pow_left₀ hpos.le ht.1 2
        linarith))
  have hu_hi : Real.sqrt (1 + t ^ 2) ≤ uhi :=
    sqrt_le_of_le_sq huhi
      (le_trans (by
        have h := pow_le_pow_left₀ (le_trans hpos.le ht.1) ht.2 2
        linarith) hsq_hi)
  have hupos : (0 : ℝ) < Real.sqrt (1 + t ^ 2) + 1 := by
    linarith [Real.sqrt_nonneg (1 + t ^ 2)]
  refine ⟨le_trans hlo' ?_, le_trans ?_ hhi'⟩
  · exact div_le_div₀ (le_trans hpos.le ht.1) ht.1 hupos (by linarith [hu_hi])
  · exact div_le_div₀ (le_trans (le_trans hpos.le ht.1) ht.2) ht.2 (by linarith [hulo])
      (by linarith [hu_lo])

def tLo66 : ℚ := 10644129937770483091672488112161170989950327 / 1000000000000000000000000000000000000000000000000000000000000000

def tHi66 : ℚ := 10644129937770483091672488112161170989950329 / 1000000000000000000000000000000000000000000000000000000000000000

def uLoF : ℚ := 250000000000000000000000000000000000000014162187766517733531705067 / 250000000000000000000000000000000000000000000000000000000000000000

def uHiF : ℚ := 1000000000000000000000000000000000000000056648751066070934126820269 / 1000000000000000000000000000000000000000000000000000000000000000000

def piLo : ℚ := 1047197551196597746154214461093167628065762588160178374840418304000 / 333333333333333333333333333333333333333352216250355356978042273423

def piHi : ℚ := 340612158008655458933519619589157471678410528 / 108420217248550443400745280086994171142578125

theorem tan_trap0 : (1 : ℝ) ≤ tanSeq 0 ∧ tanSeq 0 ≤ 1 := by
  rw [tanSeq_zero]
  exact ⟨le_refl 1, le_refl 1⟩

end Pi

theorem tan_trap1 : ((414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 1 ∧ tanSeq 1 ≤ ((207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 1 = tanSeq 0 / (Real.sqrt (1 + tanSeq 0 ^ 2) + 1) := tanSeq_succ 0
  rw [h2]
  exact tan_trap_step (ulo := ((141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap0
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1/1))
    (by exact_mod_cast (by norm_num : (141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1/1 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1/1 : ℚ) ^ 2 ≤ (1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1/1 / (1414213562373095048801688724209698078569671875376948073176679737991/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1/1 / (141421356237309504880168872420969807856967187537694807317667973799/100000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap2 : ((39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 2 ∧ tanSeq 2 ≤ ((49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 2 = tanSeq 1 / (Real.sqrt (1 + tanSeq 1 ^ 2) + 1) := tanSeq_succ 1
  rw [h2]
  exact tan_trap_step (ulo := ((541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap1
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 414213562373095048801688724209698078569671875376948073176679737/1000000000000000000000000000000000000000000000000000000000000000 / (108239220029239396879944641073277884012214412675603088936259419131/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 207106781186547524400844362104849039284835937688474036588339869/500000000000000000000000000000000000000000000000000000000000000 / (541196100146196984399723205366389420061072063378015444681297095463/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap3 : ((2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 3 ∧ tanSeq 3 ≤ ((49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 3 = tanSeq 2 / (Real.sqrt (1 + tanSeq 2 ^ 2) + 1) := tanSeq_succ 2
  rw [h2]
  exact tan_trap_step (ulo := ((101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap2
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 39782473475931601382319524528935245719570100264318196384223399/200000000000000000000000000000000000000000000000000000000000000 / (509795579104159168941939803987843913682618491908935369726442937043/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 49728091844914501727899405661169057149462625330397745480279249/250000000000000000000000000000000000000000000000000000000000000 / (101959115820831833788387960797568782736523698381787073945288587389/100000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap4 : ((24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 4 ∧ tanSeq 4 ≤ ((2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 4 = tanSeq 3 / (Real.sqrt (1 + tanSeq 3 ^ 2) + 1) := tanSeq_succ 3
  rw [h2]
  exact tan_trap_step (ulo := ((502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap3
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 2462285083929106326929938032283185807326311267480067399522903/25000000000000000000000000000000000000000000000000000000000000 / (1004838572376311411023340238560241844957186743879259402008308613943/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 49245701678582126538598760645663716146526225349601347990458061/500000000000000000000000000000000000000000000000000000000000000 / (502419286188155705511670119280120922478593371939629701004154306873/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap5 : ((1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 5 ∧ tanSeq 5 ≤ ((12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 5 = tanSeq 4 / (Real.sqrt (1 + tanSeq 4 ^ 2) + 1) := tanSeq_succ 4
  rw [h2]
  exact tan_trap_step (ulo := ((500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap4
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 24563424884733627052671660635656808539847875776197343372197989/500000000000000000000000000000000000000000000000000000000000000 / (1001205996470392602691008213532764792235172651991837257330749874001/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2456342488473362705267166063565680853984787577619734337219799/50000000000000000000000000000000000000000000000000000000000000 / (500602998235196301345504106766382396117586325995918628665374936951/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap6 : ((12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 6 ∧ tanSeq 6 ≤ ((12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 6 = tanSeq 5 / (Real.sqrt (1 + tanSeq 5 ^ 2) + 1) := tanSeq_succ 5
  rw [h2]
  exact tan_trap_step (ulo := ((500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap5
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1227431105446272205228987698045436059623059935846994360769221/50000000000000000000000000000000000000000000000000000000000000 / (250075318010325494107385506355488292479874565051701798386795998429/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 12274311054462722052289876980454360596230599358469943607692211/500000000000000000000000000000000000000000000000000000000000000 / (500150636020650988214771012710976584959749130103403596773591996833/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap7 : ((3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 7 ∧ tanSeq 7 ≤ ((1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 7 = tanSeq 6 / (Real.sqrt (1 + tanSeq 6 ^ 2) + 1) := tanSeq_succ 6
  rw [h2]
  exact tan_trap_step (ulo := ((1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap6
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 12272462379566275230887553234270796445267702282123372592005961/1000000000000000000000000000000000000000000000000000000000000000 / (1000075303831095445935562781558109856950063307966899461290019575419/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 12272462379566275230887553234270796445267702282123372592005963/1000000000000000000000000000000000000000000000000000000000000000 / (1000075303831095445935562781558109856950063307966899461290019575393/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap8 : ((383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 8 ∧ tanSeq 8 ≤ ((1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 8 = tanSeq 7 / (Real.sqrt (1 + tanSeq 7 ^ 2) + 1) := tanSeq_succ 7
  rw [h2]
  exact tan_trap_step (ulo := ((50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap7
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 3068000078811700982147182800655417645602696309556067902540341/500000000000000000000000000000000000000000000000000000000000000 / (500009412535887756765128704691865335385231337579831068999058737437/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1534000039405850491073591400327708822801348154778033951270171/250000000000000000000000000000000000000000000000000000000000000 / (50000941253588775676512870469186533538523133757983106899905873743/50000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap9 : ((1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 9 ∧ tanSeq 9 ≤ ((1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 9 = tanSeq 8 / (Real.sqrt (1 + tanSeq 8 ^ 2) + 1) := tanSeq_succ 8
  rw [h2]
  exact tan_trap_step (ulo := ((500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap8
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 383496400177833123384239460265217286595736506116039621998209/125000000000000000000000000000000000000000000000000000000000000 / (1000004706212572161028025343424088178786525947528518859197159219853/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1533985600711332493536957841060869146382946024464158487992837/500000000000000000000000000000000000000000000000000000000000000 / (500002353106286080514012671712044089393262973764259429598579609923/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap10 : ((47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 10 ∧ tanSeq 10 ≤ ((383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 10 = tanSeq 9 / (Real.sqrt (1 + tanSeq 9 ^ 2) + 1) := tanSeq_succ 9
  rw [h2]
  exact tan_trap_step (ulo := ((250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap9
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1533981991088666528492720818350437473357476121075220197339827/1000000000000000000000000000000000000000000000000000000000000000 / (62500073534355147349835658413646006157225796595226381812154139583/62500000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1533981991088666528492720818350437473357476121075220197339829/1000000000000000000000000000000000000000000000000000000000000000 / (250000294137420589399342633654584024628903186380905527248616558331/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap11 : ((191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 11 ∧ tanSeq 11 ≤ ((47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 11 = tanSeq 10 / (Real.sqrt (1 + tanSeq 10 ^ 2) + 1) := tanSeq_succ 10
  rw [h2]
  exact tan_trap_step (ulo := ((125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap10
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 47936909021443287823325481976745235662177007751025050970327/62500000000000000000000000000000000000000000000000000000000000 / (100000029413720429750927596567742396412358236186502718333718210769/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 383495272171546302586603855813961885297416062008200407762617/500000000000000000000000000000000000000000000000000000000000000 / (125000036767150537188659495709677995515447795233128397917147763461/125000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap12 : ((95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 12 ∧ tanSeq 12 ≤ ((23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 12 = tanSeq 11 / (Real.sqrt (1 + tanSeq 11 ^ 2) + 1) := tanSeq_succ 11
  rw [h2]
  exact tan_trap_step (ulo := ((250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap11
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 191747607885720494172867092038609830536605651026129539754651/500000000000000000000000000000000000000000000000000000000000000 / (500000036767143778073158644006430203151034908839724964536382628547/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 47936901971430123543216773009652457634151412756532384938663/125000000000000000000000000000000000000000000000000000000000000 / (250000018383571889036579322003215101575517454419862482268191314273/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap13 : ((1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 13 ∧ tanSeq 13 ≤ ((11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 13 = tanSeq 12 / (Real.sqrt (1 + tanSeq 12 ^ 2) + 1) := tanSeq_succ 12
  rw [h2]
  exact tan_trap_step (ulo := ((500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap12
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 95873800417854442572888780431545527917038519898786899045803/500000000000000000000000000000000000000000000000000000000000000 / (125000002297946380518416400872133638334847781423451844044311880641/125000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 23968450104463610643222195107886381979259629974696724761451/125000000000000000000000000000000000000000000000000000000000000 / (500000009191785522073665603488534553339391125693807376177247522563/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap14 : ((9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 14 ∧ tanSeq 14 ≤ ((47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 14 = tanSeq 13 / (Real.sqrt (1 + tanSeq 13 ^ 2) + 1) := tanSeq_succ 13
  rw [h2]
  exact tan_trap_step (ulo := ((200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap13
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1917475990732060800922960931451461084249649283329452537939/20000000000000000000000000000000000000000000000000000000000000 / (1000000004595892708231257755358137371179838446978398742165331455157/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11984224942075380005768505821571631776560308020809078362119/125000000000000000000000000000000000000000000000000000000000000 / (200000000919178541646251551071627474235967689395679748433066291031/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap15 : ((4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 15 ∧ tanSeq 15 ≤ ((23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 15 = tanSeq 14 / (Real.sqrt (1 + tanSeq 14 ^ 2) + 1) := tanSeq_succ 14
  rw [h2]
  exact tan_trap_step (ulo := ((1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap14
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 9587379931629019245206552620761986085101986746763672559671/200000000000000000000000000000000000000000000000000000000000000 / (250000000287243293439366511175736362294061317006860825525675784553/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 47936899658145096226032763103809930425509933733818362798357/1000000000000000000000000000000000000000000000000000000000000000 / (1000000001148973173757466044702945449176245268027443302102703138211/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap16 : ((1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 16 ∧ tanSeq 16 ≤ ((5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 16 = tanSeq 15 / (Real.sqrt (1 + tanSeq 15 ^ 2) + 1) := tanSeq_succ 15
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap15
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 4793689963060599037169752988946294712257827727430504447011/200000000000000000000000000000000000000000000000000000000000000 / (250000000071810823308273684316262949839675366393842053382020306371/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 23968449815302995185848764944731473561289138637152522235057/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000287243293233094737265051799358701465575368213528081225483/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap17 : ((1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 17 ∧ tanSeq 17 ≤ ((5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 17 = tanSeq 16 / (Real.sqrt (1 + tanSeq 16 ^ 2) + 1) := tanSeq_succ 16
  rw [h2]
  exact tan_trap_step (ulo := ((200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap16
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1498028113241287934813954349331332664948141093003157736787/125000000000000000000000000000000000000000000000000000000000000 / (500000000035905411647690849229069865455170210507137348339115316983/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5992112452965151739255817397325330659792564372012630947149/500000000000000000000000000000000000000000000000000000000000000 / (200000000014362164659076339691627946182068084202854939335646126793/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap18 : ((299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 18 ∧ tanSeq 18 ≤ ((749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 18 = tanSeq 17 / (Real.sqrt (1 + tanSeq 17 ^ 2) + 1) := tanSeq_succ 17
  rw [h2]
  exact tan_trap_step (ulo := ((200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap17
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1198422490550000495000114815002336788252881779993804025303/200000000000000000000000000000000000000000000000000000000000000 / (250000000004488176455759918874644677285515130388301853243622212289/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5992112452750002475000574075011683941264408899969020126517/1000000000000000000000000000000000000000000000000000000000000000 / (200000000003590541164607935099715741828412104310641482594897769831/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap19 : ((1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 19 ∧ tanSeq 19 ≤ ((1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 19 = tanSeq 18 / (Real.sqrt (1 + tanSeq 18 ^ 2) + 1) := tanSeq_succ 18
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap18
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 299605622634810757946983006401007764040177333959638906421/100000000000000000000000000000000000000000000000000000000000000 / (100000000000448817645570955955490017077388106870427966825330469511/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 749014056587026894867457516002519410100443334899097266053/250000000000000000000000000000000000000000000000000000000000000 / (1000000000004488176455709559554900170773881068704279668253304695109/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap20 : ((374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 20 ∧ tanSeq 20 ≤ ((187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 20 = tanSeq 19 / (Real.sqrt (1 + tanSeq 19 ^ 2) + 1) := tanSeq_succ 19
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap19
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1498028113170692082481153174124110735909287936611276614701/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000280511028481060607810263530461023122146989096810615953/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1498028113170692082481153174124110735909287936611276614703/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000001122044113924242431241054121844092488587956387242463811/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap21 : ((14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 21 ∧ tanSeq 21 ≤ ((374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 21 = tanSeq 20 / (Real.sqrt (1 + tanSeq 20 ^ 2) + 1) := tanSeq_succ 20
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap20
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 374507028292462913916928884660439081981602830098574316761/500000000000000000000000000000000000000000000000000000000000000 / (500000000000140255514240431945858757458971497926701773301044475581/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 187253514146231456958464442330219540990801415049287158381/250000000000000000000000000000000000000000000000000000000000000 / (1000000000000280511028480863891717514917942995853403546602088951161/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap22 : ((187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 22 ∧ tanSeq 22 ≤ ((37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 22 = tanSeq 21 / (Real.sqrt (1 + tanSeq 21 ^ 2) + 1) := tanSeq_succ 21
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap21
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 14980281131696415489643563065829100761164486509300459407/40000000000000000000000000000000000000000000000000000000000000 / (1000000000000070127757120203678173581951722256769160864865533156709/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 374507028292410387241089076645727519029112162732511485177/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000017531939280050919543395487930564192290216216383289177/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap23 : ((11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 23 ∧ tanSeq 23 ≤ ((46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 23 = tanSeq 22 / (Real.sqrt (1 + tanSeq 22 ^ 2) + 1) := tanSeq_succ 22
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap22
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 187253514146198627786064563702366551255085872908895885543/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000008765969640025075560579094742351750311802913819744671/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 37450702829239725557212912740473310251017174581779177109/200000000000000000000000000000000000000000000000000000000000000 / (1000000000000017531939280050151121158189484703500623605827639489341/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap24 : ((46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 24 ∧ tanSeq 24 ≤ ((46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 24 = tanSeq 23 / (Real.sqrt (1 + tanSeq 23 ^ 2) + 1) := tanSeq_succ 23
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap23
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11703344634137311645465285633348506734971779231574912833/125000000000000000000000000000000000000000000000000000000000000 / (250000000000001095746205003122438474929055219417241333909604927551/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 46813378536549246581861142533394026939887116926299651333/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000004382984820012489753899716220877668965335638419710203/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap25 : ((1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 25 ∧ tanSeq 25 ≤ ((11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 25 = tanSeq 24 / (Real.sqrt (1 + tanSeq 24 ^ 2) + 1) := tanSeq_succ 24
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap24
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 46813378536549143990697392936693590761561737262174044169/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000547873102501559718412782304182952857200813498486727/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 46813378536549143990697392936693590761561737262174044171/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000001095746205003119436825564608365905714401626996973453/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap26 : ((11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 26 ∧ tanSeq 26 ≤ ((2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 26 = tanSeq 25 / (Real.sqrt (1 + tanSeq 25 ^ 2) + 1) := tanSeq_succ 25
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap25
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1170334463413727958572661388440069803143487448208272533/50000000000000000000000000000000000000000000000000000000000000 / (250000000000000068484137812694917900826468540939733135449148460539/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11703344634137279585726613884400698031434874482082725331/500000000000000000000000000000000000000000000000000000000000000 / (200000000000000054787310250155934320661174832751786508359318768431/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap27 : ((2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 27 ∧ tanSeq 27 ≤ ((1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 27 = tanSeq 26 / (Real.sqrt (1 + tanSeq 26 ^ 2) + 1) := tanSeq_succ 26
  rw [h2]
  exact tan_trap_step (ulo := ((8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap26
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11703344634137277982739680296958840466832845543838123443/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000017121034453173726543908409667616796526597509317469/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2340668926827455596547936059391768093366569108767624689/200000000000000000000000000000000000000000000000000000000000000 / (8000000000000000547873102501559249405069109363737488851120298159/8000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap28 : ((146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 28 ∧ tanSeq 28 ≤ ((1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 28 = tanSeq 27 / (Real.sqrt (1 + tanSeq 27 ^ 2) + 1) := tanSeq_succ 27
  rw [h2]
  exact tan_trap_step (ulo := ((125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap27
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 2925836158534319395498236725024614602516473030740654497/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000017121034453173725811083857800712415407197002735449/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1462918079267159697749118362512307301258236515370327249/250000000000000000000000000000000000000000000000000000000000000 / (125000000000000002140129306646715726385482225089051925899625341931/125000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap29 : ((1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 29 ∧ tanSeq 29 ≤ ((1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 29 = tanSeq 28 / (Real.sqrt (1 + tanSeq 28 ^ 2) + 1) := tanSeq_succ 28
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap28
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 146291807926715968522578294386042100522164073513724639/50000000000000000000000000000000000000000000000000000000000000 / (500000000000000002140129306646715703484714979248291211777075822707/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1462918079267159685225782943860421005221640735137246391/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000004280258613293431406969429958496582423554151645413/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap30 : ((365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 30 ∧ tanSeq 30 ≤ ((45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 30 = tanSeq 29 / (Real.sqrt (1 + tanSeq 29 ^ 2) + 1) := tanSeq_succ 29
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap29
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1462918079267159682094949089197449471414827509714553899/1000000000000000000000000000000000000000000000000000000000000000 / (125000000000000000133758081665419731109970197986756319249225513273/125000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1462918079267159682094949089197449471414827509714553901/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000001070064653323357848879761583894050553993804106183/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap31 : ((45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 31 ∧ tanSeq 31 ≤ ((36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 31 = tanSeq 30 / (Real.sqrt (1 + tanSeq 30 ^ 2) + 1) := tanSeq_succ 30
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap30
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 365729519816789920328060156382926647618942546459026087/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000267516163330839462041028151865381698338945552547/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 45716189977098740041007519547865830952367818307378261/62500000000000000000000000000000000000000000000000000000000000 / (500000000000000000133758081665419731020514075932690849169472776273/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap32 : ((1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 32 ∧ tanSeq 32 ≤ ((91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 32 = tanSeq 31 / (Real.sqrt (1 + tanSeq 31 ^ 2) + 1) := tanSeq_succ 31
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap31
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 45716189977098740034892609675477214699938944649103701/125000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000066879040832709865499075022709587240833890973963/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 36572951981678992027914087740381771759951155719282961/100000000000000000000000000000000000000000000000000000000000000 / (500000000000000000033439520416354932749537511354793620416945486981/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap33 : ((17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 33 ∧ tanSeq 33 ≤ ((45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 33 = tanSeq 32 / (Real.sqrt (1 + tanSeq 32 ^ 2) + 1) := tanSeq_succ 32
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap32
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1828647599083949601334555288295202425485537828592717/10000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000016719760208177466374069879723849423724187462573/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 91432379954197480066727764414760121274276891429635851/500000000000000000000000000000000000000000000000000000000000000 / (250000000000000000004179940052044366593517469930962355931046865643/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap34 : ((45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 34 ∧ tanSeq 34 ≤ ((1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 34 = tanSeq 33 / (Real.sqrt (1 + tanSeq 33 ^ 2) + 1) := tanSeq_succ 33
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap33
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 17857886709804195325383476695451473484944332401861/195312500000000000000000000000000000000000000000000000000000 / (1000000000000000000004179940052044366593473790183865644275781263047/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 45716189977098740032981700340355772121457490948764161/500000000000000000000000000000000000000000000000000000000000000 / (500000000000000000002089970026022183296736895091932822137890631523/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap35 : ((11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 35 ∧ tanSeq 35 ≤ ((5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 35 = tanSeq 34 / (Real.sqrt (1 + tanSeq 34 ^ 2) + 1) := tanSeq_succ 34
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap34
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 45716189977098740032886154873599699992538450380220573/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000261246253252772912091429390443216647622812601/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1828647599083949601315446194943987999701538015208823/40000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000001044985013011091648365717561772866590491250403/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap36 : ((11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 36 ∧ tanSeq 36 ≤ ((2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 36 = tanSeq 35 / (Real.sqrt (1 + tanSeq 35 ^ 2) + 1) := tanSeq_succ 35
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap35
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11429047494274685008215567126727670490077191280192573/500000000000000000000000000000000000000000000000000000000000000 / (50000000000000000000013062312662638645604562938321556005885971703/50000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5714523747137342504107783563363835245038595640096287/250000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000261246253252772912091258766431120117719434059/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap37 : ((5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 37 ∧ tanSeq 37 ≤ ((5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 37 = tanSeq 36 / (Real.sqrt (1 + tanSeq 36 ^ 2) + 1) := tanSeq_succ 36
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap36
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 11429047494274685008214074228809606863062837121518893/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000013062312662638645604560805521404799262179473/200000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2285809498854937001642814845761921372612567424303779/200000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000016327890828298307005701006901755999077724341/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap38 : ((1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 38 ∧ tanSeq 38 ≤ ((357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 38 = tanSeq 37 / (Real.sqrt (1 + tanSeq 37 ^ 2) + 1) := tanSeq_succ 37
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap37
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5714523747137342504106850502165045478154624327489047/1000000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000001632789082829830700570034040170874700778927/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5714523747137342504106850502165045478154624327489049/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000016327890828298307005700340401708747007789269/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap39 : ((285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 39 ∧ tanSeq 39 ≤ ((1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 39 = tanSeq 38 / (Real.sqrt (1 + tanSeq 38 ^ 2) + 1) := tanSeq_succ 38
  rw [h2]
  exact tan_trap_step (ulo := ((8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap38
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1428630936784335626026700962276276497452606442864171/500000000000000000000000000000000000000000000000000000000000000 / (125000000000000000000000510246588384322093928130430521779187197047/125000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 357157734196083906506675240569069124363151610716043/125000000000000000000000000000000000000000000000000000000000000 / (8000000000000000000000032655781656596614011400347553393867980611/8000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap40 : ((714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 40 ∧ tanSeq 40 ≤ ((142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 40 = tanSeq 39 / (Real.sqrt (1 + tanSeq 39 ^ 2) + 1) := tanSeq_succ 39
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap39
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 285726187356867125205339609292006055886218806629571/200000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000102049317676864418785625825752774879599591/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1428630936784335626026698046460030279431094033147857/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000001020493176768644187856258257527748795995909/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap41 : ((22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 41 ∧ tanSeq 41 ≤ ((35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 41 = tanSeq 40 / (Real.sqrt (1 + tanSeq 40 ^ 2) + 1) := tanSeq_succ 40
  rw [h2]
  exact tan_trap_step (ulo := ((100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap40
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 714315468392167813013348658752984362462857965360503/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000255123294192161046964064401662199100349091/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 142863093678433562602669731750596872492571593072101/200000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000025512329419216104696406440166219910034909/100000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap42 : ((178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 42 ∧ tanSeq 42 ≤ ((178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 42 = tanSeq 41 / (Real.sqrt (1 + tanSeq 41 ^ 2) + 1) := tanSeq_succ 41
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap41
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 22322358387255244156667142738553958379677678204913/62500000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000012756164709608052348203218049113228784331/200000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 35715773419608390650667428381686333407484285127861/100000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000031890411774020130870508045122783071960827/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap43 : ((44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 43 ∧ tanSeq 43 ≤ ((892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 43 = tanSeq 42 / (Real.sqrt (1 + tanSeq 42 ^ 2) + 1) := tanSeq_succ 42
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap42
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 178578867098041953253337136213478061142848159214099/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000015945205887010065435254021925767559032563/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 178578867098041953253337136213478061142848159214101/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000007972602943505032717627010962883779516281/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap44 : ((8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 44 ∧ tanSeq 44 ≤ ((44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 44 = tanSeq 43 / (Real.sqrt (1 + tanSeq 43 ^ 2) + 1) := tanSeq_succ 43
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap43
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 44644716774510488313334283697434914917301210651949/500000000000000000000000000000000000000000000000000000000000000 / (10000000000000000000000000039863014717525163588135054417153911989/10000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 892894335490209766266685673948698298346024213039/10000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000003986301471752516358813505441715391198899/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap45 : ((1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 45 ∧ tanSeq 45 ≤ ((11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 45 = tanSeq 44 / (Real.sqrt (1 + tanSeq 44 ^ 2) + 1) := tanSeq_succ 44
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap44
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 : ℚ) ≤ 8928943354902097662666856721690252965039700672811/200000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000996575367938129089703376357945941639773/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 44644716774510488313334283608451264825198503364057/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000249143841984532272425844089486485409943/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap46 : ((5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 46 ∧ tanSeq 46 ≤ ((2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 46 = tanSeq 45 / (Real.sqrt (1 + tanSeq 45 ^ 2) + 1) := tanSeq_succ 45
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap45
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1089958905627697468587262782866341608939766273/48828125000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000249143841984532272425844089331303774947/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 11161179193627622078333570896551338075543206635521/500000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000124571920992266136212922044665651887473/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap47 : ((5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 47 ∧ tanSeq 47 ≤ ((5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 47 = tanSeq 46 / (Real.sqrt (1 + tanSeq 46 ^ 2) + 1) := tanSeq_succ 46
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap46
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5580589596813811039166785447580484271427050917073/500000000000000000000000000000000000000000000000000000000000000 / (20000000000000000000000000001245719209922661362129220446462541831/20000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2790294798406905519583392723790242135713525458537/250000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000062285960496133068106461022323127091549/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap48 : ((2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 48 ∧ tanSeq 48 ≤ ((2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 48 = tanSeq 47 / (Real.sqrt (1 + tanSeq 47 ^ 2) + 1) := tanSeq_succ 47
  rw [h2]
  exact tan_trap_step (ulo := ((8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap47
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5580589596813811039166785447406688079840912816901/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000007785745062016633513307627790087797313/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5580589596813811039166785447406688079840912816903/1000000000000000000000000000000000000000000000000000000000000000 / (8000000000000000000000000000124571920992266136212922044641404757/8000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap49 : ((1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 49 ∧ tanSeq 49 ≤ ((1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 49 = tanSeq 48 / (Real.sqrt (1 + tanSeq 48 ^ 2) + 1) := tanSeq_succ 48
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap48
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 2790294798406905519583392723681619515972189145929/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000973218132752079189163453473751503129/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 2790294798406905519583392723681619515972189145931/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000778574506201663351330762779001202503/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap50 : ((697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 50 ∧ tanSeq 50 ≤ ((697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 50 = tanSeq 49 / (Real.sqrt (1 + tanSeq 49 ^ 2) + 1) := tanSeq_succ 49
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap49
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 1395147399203452759791696361838094192492561165149/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000194643626550415837832690694749827049/200000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1395147399203452759791696361838094192492561165151/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000243304533188019797290863368437283811/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap51 : ((348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 51 ∧ tanSeq 51 ≤ ((348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 51 = tanSeq 50 / (Real.sqrt (1 + tanSeq 50 ^ 2) + 1) := tanSeq_succ 50
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap50
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 697573699601726379895848180918707650559588906597/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000243304533188019797290863368437135819/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 697573699601726379895848180918707650559588906599/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000121652266594009898645431684218567909/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap52 : ((174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 52 ∧ tanSeq 52 ≤ ((34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 52 = tanSeq 51 / (Real.sqrt (1 + tanSeq 51 ^ 2) + 1) := tanSeq_succ 51
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap51
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 348786849800863189947924090459311394568957993801/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000030413066648502474661357921054637353/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 348786849800863189947924090459311394568957993803/1000000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000012165226659400989864543168421854941/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap53 : ((87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 53 ∧ tanSeq 53 ≤ ((87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 53 = tanSeq 52 / (Real.sqrt (1 + tanSeq 52 ^ 2) + 1) := tanSeq_succ 52
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap52
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 174393424900431594973962045229650393445624439463/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000015206533324251237330678960527318099/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 34878684980086318994792409045930078689124887893/200000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000007603266662125618665339480263659049/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap54 : ((8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 54 ∧ tanSeq 54 ≤ ((43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 54 = tanSeq 53 / (Real.sqrt (1 + tanSeq 53 ^ 2) + 1) := tanSeq_succ 53
  rw [h2]
  exact tan_trap_step (ulo := ((62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap53
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 87196712450215797486981022614824533742955400051/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000003801633331062809332669740131829489/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 87196712450215797486981022614824533742955400053/1000000000000000000000000000000000000000000000000000000000000000 / (62500000000000000000000000000000237602083191425583291858758239343/62500000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap55 : ((871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 55 ∧ tanSeq 55 ≤ ((21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 55 = tanSeq 54 / (Real.sqrt (1 + tanSeq 54 ^ 2) + 1) := tanSeq_succ 54
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap54
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 8719671245021579748698102261482436799799119513/200000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000000000000095040833276570233316743503295737/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 43598356225107898743490511307412183998995597567/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000950408332765702333167435032957369/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap56 : ((85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 56 ∧ tanSeq 56 ≤ ((5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 56 = tanSeq 55 / (Real.sqrt (1 + tanSeq 55 ^ 2) + 1) := tanSeq_succ 55
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap55
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 871967124502157974869810226148243265617501439/40000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000237602083191425583291858758239343/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 21799178112553949371745255653706081640437535977/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000118801041595712791645929379119671/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap57 : ((5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 57 ∧ tanSeq 57 ≤ ((5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 57 = tanSeq 56 / (Real.sqrt (1 + tanSeq 56 ^ 2) + 1) := tanSeq_succ 56
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap56
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 85153039502163864733379904897289371291689337/7812500000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000000014850130199464098955741172389959/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5449794528138487342936313913426519762668117569/500000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000000011880104159571279164592937911967/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap58 : ((340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 58 ∧ tanSeq 58 ≤ ((1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 58 = tanSeq 57 / (Real.sqrt (1 + tanSeq 57 ^ 2) + 1) := tanSeq_succ 57
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap57
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5449794528138487342936313913426519600807800961/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000014850130199464098955741172389959/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5449794528138487342936313913426519600807800963/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000007425065099732049477870586194979/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap59 : ((272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 59 ∧ tanSeq 59 ≤ ((1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 59 = tanSeq 58 / (Real.sqrt (1 + tanSeq 58 ^ 2) + 1) := tanSeq_succ 58
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap58
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 340612158008655458933519619589157472521420113/125000000000000000000000000000000000000000000000000000000000000 / (100000000000000000000000000000000000371253254986602473893529309749/100000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1362448632034621835734078478356629890085680453/500000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000003712532549866024738935293097489/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap60 : ((681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 60 ∧ tanSeq 60 ≤ ((681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 60 = tanSeq 59 / (Real.sqrt (1 + tanSeq 59 ^ 2) + 1) := tanSeq_succ 59
  rw [h2]
  exact tan_trap_step (ulo := ((250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap59
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 272489726406924367146815695671325977511322601/200000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000928133137466506184733823274373/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 1362448632034621835734078478356629887556613007/1000000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000000000232033284366626546183455818593/250000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap61 : ((5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 61 ∧ tanSeq 61 ≤ ((170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 61 = tanSeq 60 / (Real.sqrt (1 + tanSeq 60 ^ 2) + 1) := tanSeq_succ 60
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap60
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 681224316017310917867039239178314943462173071/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000000116016642183313273091727909297/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 681224316017310917867039239178314943462173073/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000232033284366626546183455818593/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap62 : ((170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 62 ∧ tanSeq 62 ≤ ((34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 62 = tanSeq 61 / (Real.sqrt (1 + tanSeq 61 ^ 2) + 1) := tanSeq_succ 61
  rw [h2]
  exact tan_trap_step (ulo := ((125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap61
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 5322064968885241545836244056080585495180779/15625000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000058008321091656636545863954649/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 170306079004327729466759809794578735845784929/500000000000000000000000000000000000000000000000000000000000000 / (125000000000000000000000000000000000007251040136457079568232994331/125000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap63 : ((85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 63 ∧ tanSeq 63 ≤ ((3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 63 = tanSeq 62 / (Real.sqrt (1 + tanSeq 62 ^ 2) + 1) := tanSeq_succ 62
  rw [h2]
  exact tan_trap_step (ulo := ((500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap62
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 170306079004327729466759809794578735840845343/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000014502080272914159136465988663/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 34061215800865545893351961958915747168169069/200000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000000007251040136457079568232994331/500000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap64 : ((4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 64 ∧ tanSeq 64 ≤ ((5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 64 = tanSeq 63 / (Real.sqrt (1 + tanSeq 63 ^ 2) + 1) := tanSeq_succ 63
  rw [h2]
  exact tan_trap_step (ulo := ((200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap63
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 85153039502163864733379904897289367919805223/1000000000000000000000000000000000000000000000000000000000000000 / (500000000000000000000000000000000000001812760034114269892058248583/500000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 3406121580086554589335196195891574716792209/40000000000000000000000000000000000000000000000000000000000000 / (200000000000000000000000000000000000000725104013645707956823299433/200000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap65 : ((21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ tanSeq 65 ∧ tanSeq 65 ≤ ((21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) := by
  have h2 : tanSeq 65 = tanSeq 64 / (Real.sqrt (1 + tanSeq 64 ^ 2) + 1) := tanSeq_succ 64
  rw [h2]
  exact tan_trap_step (ulo := ((1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap64
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 4257651975108193236668995244864468395982543/100000000000000000000000000000000000000000000000000000000000000 / (250000000000000000000000000000000000000226595004264283736507281073/250000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 5322064968885241545836244056080585494978179/125000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000000906380017057134946029124291/1000000000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))

theorem tan_trap66 : ((tLo66 : ℚ) : ℝ) ≤ tanSeq 66 ∧ tanSeq 66 ≤ ((tHi66 : ℚ) : ℝ) := by
  have h2 : tanSeq 66 = tanSeq 65 / (Real.sqrt (1 + tanSeq 65 ^ 2) + 1) := tanSeq_succ 65
  rw [h2]
  exact tan_trap_step (ulo := ((62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) (uhi := ((1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) tan_trap65
    (by exact_mod_cast (by norm_num : (0 : ℚ) < 21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ 1 + (21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : 1 + (21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2 ≤ (1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000 : ℚ) ^ 2))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000))
    (by exact_mod_cast (by norm_num : (10644129937770483091672488112161170989950327/1000000000000000000000000000000000000000000000000000000000000000 : ℚ) ≤ 21288259875540966183344976224322341979903067/1000000000000000000000000000000000000000000000000000000000000000 / (1000000000000000000000000000000000000000226595004264283736507281073/1000000000000000000000000000000000000000000000000000000000000000000 + 1)))
    (by exact_mod_cast (by norm_num : 21288259875540966183344976224322341979903069/1000000000000000000000000000000000000000000000000000000000000000 / (62500000000000000000000000000000000000014162187766517733531705067/62500000000000000000000000000000000000000000000000000000000000000 + 1) ≤ (10644129937770483091672488112161170989950329/1000000000000000000000000000000000000000000000000000000000000000 : ℚ)))
theorem pi_trap : (piLo : ℝ) ≤ π ∧ π ≤ (piHi : ℝ) := by
  have ht := tan_trap66
  have hθpos : (0 : ℝ) < π / 2 ^ (66 + 2) :=
    div_pos Real.pi_pos (by positivity)
  have hθlt : π / 2 ^ (66 + 2) < π / 2 := by
    have h1 : (π : ℝ) / 2 ^ (66 + 2) ≤ π / 4 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (66 + 2))
        (by norm_num : (0 : ℝ) < 4)]
      have h4 : (4 : ℝ) ≤ 2 ^ (66 + 2) := by norm_num [pow_succ]
      nlinarith [Real.pi_pos, h4]
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (π / 2 ^ (66 + 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
  have hsin : Real.sin (π / 2 ^ (66 + 2))
      = tanSeq 66 / Real.sqrt (1 + tanSeq 66 ^ 2) := by
    have h1 : tanSeq 66 = Real.tan (π / 2 ^ (66 + 2)) := rfl
    rw [h1, sqrt_one_add_tan_sq (θ := π / 2 ^ (66 + 2))
      ⟨by linarith [Real.pi_pos], hθlt⟩, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
  have huF : Real.sqrt (1 + tanSeq 66 ^ 2) ≤ (uHiF : ℝ) := by
    apply sqrt_le_of_le_sq (y := (uHiF : ℝ))
    · have h : (0 : ℚ) ≤ uHiF := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h
    · have hnn : (0 : ℝ) ≤ tanSeq 66 := le_trans (by
        have h : (0 : ℚ) ≤ tLo66 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
        exact_mod_cast h) ht.1
      have hsq : 1 + tanSeq 66 ^ 2 ≤ 1 + (tHi66 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ hnn ht.2 2
        linarith
      have h2 : ((1 + tHi66 ^ 2 : ℚ) : ℝ) = 1 + (tHi66 : ℝ) ^ 2 := by push_cast; ring
      have h3 : (1 : ℚ) + tHi66 ^ 2 ≤ uHiF ^ 2 := by
        norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h4 : ((1 + tHi66 ^ 2 : ℚ) : ℝ) ≤ ((uHiF ^ 2 : ℚ) : ℝ) := by exact_mod_cast h3
      have h5 : ((uHiF ^ 2 : ℚ) : ℝ) = (uHiF : ℝ) ^ 2 := by push_cast; ring
      exact le_trans hsq (le_trans (le_of_eq h2.symm) (le_trans h4 (le_of_eq h5)))
  have hsin_lo : ((tLo66 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)
      ≤ Real.sin (π / 2 ^ (66 + 2)) := by
    rw [hsin]
    exact div_le_div₀ (le_trans (by
      have h : (0 : ℚ) ≤ tLo66 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      exact_mod_cast h) ht.1) ht.1
      (Real.sqrt_pos_of_pos (by linarith [sq_nonneg (tanSeq 66)])) huF
  have hpi_eq : (2 : ℝ) ^ (66 + 2) * (π / 2 ^ (66 + 2)) = π := by
    field_simp
  constructor
  · have e1 : (piLo : ℝ)
        = (2 : ℝ) ^ (66 + 2) * (((tLo66 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ)) := by
      have h : piLo = 2 ^ (66 + 2) * (tLo66 / uHiF) := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piLo : ℚ) : ℝ)
          = ((2 ^ (66 + 2) * (tLo66 / uHiF) : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (66 + 2) * (((tLo66 : ℚ) : ℝ) / ((uHiF : ℚ) : ℝ))
        ≤ (2 : ℝ) ^ (66 + 2) * Real.sin (π / 2 ^ (66 + 2)) :=
      mul_le_mul_of_nonneg_left hsin_lo (by positivity)
    have s2 : (2 : ℝ) ^ (66 + 2) * Real.sin (π / 2 ^ (66 + 2))
        ≤ (2 : ℝ) ^ (66 + 2) * (π / 2 ^ (66 + 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.sin_lt hθpos)) (by positivity)
    exact le_trans (le_of_eq e1) (le_trans s1 (le_trans s2 (le_of_eq hpi_eq)))
  · have e2 : (piHi : ℝ)
        = (2 : ℝ) ^ (66 + 2) * ((tHi66 : ℚ) : ℝ) := by
      have h : piHi = 2 ^ (66 + 2) * tHi66 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi]
      have h2 : ((piHi : ℚ) : ℝ)
          = ((2 ^ (66 + 2) * tHi66 : ℚ) : ℝ) := by rw [h]
      rw [h2]; push_cast; ring
    have s1 : (2 : ℝ) ^ (66 + 2) * (π / 2 ^ (66 + 2))
        ≤ (2 : ℝ) ^ (66 + 2) * tanSeq 66 :=
      mul_le_mul_of_nonneg_left (le_of_lt (Real.lt_tan hθpos hθlt)) (by positivity)
    have s2 : (2 : ℝ) ^ (66 + 2) * tanSeq 66
        ≤ (2 : ℝ) ^ (66 + 2) * ((tHi66 : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    exact le_trans (le_of_eq hpi_eq.symm)
      (le_trans s1 (le_trans s2 (le_of_eq e2.symm)))

section Assembly

def omLoDec : ℚ := 299345864623195962983200997945250817779 / 100000000000000000000000000000000000000

def omHiDec : ℚ := 14967293231159798149160049897262540889 / 5000000000000000000000000000000000000

/-- The period expression built from the certified quantities:
Ω = π / (M · r) with M = agmLimit and r = rReal. The identification
of this expression with the period integral is the header citation
(DLMF §19.8, §19.12). -/
noncomputable def omegaExpr : ℝ := π / (agmLimit * rReal)

theorem omega_trap : (omLoDec : ℝ) ≤ omegaExpr ∧ omegaExpr ≤ (omHiDec : ℝ) := by
  obtain ⟨hMlo, hMhi⟩ := agmLimit_trap
  obtain ⟨hplo, hphi⟩ := pi_trap
  obtain ⟨hrlo, hrhi⟩ := r_trap
  have hMlo0 : (0 : ℝ) < (MLo : ℝ) := by
    have h : (0 : ℚ) < MLo := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hrlo0 : (0 : ℝ) < (rLo : ℝ) := by
    have h : (0 : ℚ) < rLo := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have hMpos : 0 < agmLimit := lt_of_lt_of_le hMlo0 hMlo
  have hrpos : 0 < rReal := lt_of_lt_of_le hrlo0 hrlo
  have hpiHi0 : (0 : ℝ) ≤ (piHi : ℝ) := by
    have h : (0 : ℚ) ≤ piHi := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  have h1 : ((piLo : ℚ) : ℝ) / ((MHi : ℝ) * (rHi : ℝ)) ≤ omegaExpr := by
    unfold omegaExpr
    exact div_le_div₀ Real.pi_pos.le hplo (mul_pos hMpos hrpos)
      (mul_le_mul hMhi hrhi hrpos.le (le_trans hMlo0.le (le_trans hMlo hMhi)))
  have h2 : omegaExpr ≤ ((piHi : ℚ) : ℝ) / ((MLo : ℝ) * (rLo : ℝ)) := by
    unfold omegaExpr
    exact div_le_div₀ hpiHi0 hphi (mul_pos hMlo0 hrlo0)
      (mul_le_mul hMlo hrlo hrlo0.le hMpos.le)
  refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
  · have h : omLoDec ≤ piLo / (MHi * rHi) := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h
  · have h : piHi / (MLo * rLo) ≤ omHiDec := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
    exact_mod_cast h

/-- The certified interval has width 10⁻³⁸, below 10⁻³⁷. -/
theorem omega_width : (omHiDec : ℝ) - (omLoDec : ℝ) ≤ 1 / 10 ^ 37 := by
  have h : omHiDec - omLoDec ≤ (1 : ℚ) / 10 ^ 37 := by norm_num [tLo66, tHi66, uHiF, piLo, piHi, MLo, MHi, rLo, rHi, omLoDec, omHiDec]
  have h2 : ((omHiDec - omLoDec : ℚ) : ℝ) ≤ ((1 / 10 ^ 37 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h2
  exact h2

end Assembly

end OmegaCert37

#print axioms OmegaCert37.omega_trap
#print axioms OmegaCert37.agmLimit_trap
#print axioms OmegaCert37.pi_trap
