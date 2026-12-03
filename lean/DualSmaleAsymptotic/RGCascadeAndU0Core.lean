/-
  DualSmaleAsymptotic/RGCascadeAndU0Core.lean

  Pure-kernel Lean 4.36.0 formalization of the Wave-8 Self-Similar RG Cascade
  and Universal `U₀(r_n)` 2D ACF Bounds (Report 21, Lemma 1.1, Lemma 1.2,
  Theorem 1, and Theorem 2):
    1. Exact RG Cascade Rational Constants (Report 21, Section 2.1):
         - `rgU0 = 1 + (3 / 2) * i`, `Complex.normSq rgU0 = ‖rgU0‖ ^ 2 = 13 / 4`.
         - `rgGamma = 1 + 2 * Re(rgU0) / ‖rgU0‖ ^ 2 = 21 / 13 > 1`, `rgGamma - 1 = 8 / 13`.
         - `rgGamma⁻¹ = 13 / 21 ∈ (0, 1)` and `(13 / 21) ^ 2 < 2 / 5`, `(13 / 21) ^ 3 < 2 / 5`.
    2. Exact RG Telescoping Identity & Perturbation Invariance (Report 21, Section 2.2):
         - Single-level cancellation: `m i * (2 * (rgZeta m₀ m i).re / ‖rgZeta m₀ m i‖ ^ 2) = (rgGamma - 1) * rgLambda m₀ i`.
         - Exact induction on `j`:
             `m₀ + ∑ i ∈ Finset.range j, m i * (2 * (rgZeta m₀ m i).re / ‖rgZeta m₀ m i‖ ^ 2) = (21 / 13) ^ j * m₀`
           completely independent of the positive multiplicities `m i > 0`!
         - Positivity of every quadratic factor `1 - (2 x / (x^2 + y^2)) t + t^2 / (x^2 + y^2) = ((t - x)^2 + y^2) / (x^2 + y^2) > 0`.
    3. AM–GM Derivative Bound & Steepest-Descent Real-Axis Decay (Report 21, Sections 2.2–2.3):
         - `2 * (t - x) / ((t - x) ^ 2 + y ^ 2) ≤ 1 / y` for all `t, x : ℝ` and `y > 0`.
         - Scaled level bound `m_i * (2 * (t - x) / ((t - x) ^ 2 + ((3 / 2) * (m_i / Λ)) ^ 2)) ≤ (2 / 3) * Λ`.
         - Universal real-axis saddle derivative bound `-1 + 2 * (x - 1) / ((x - 1) ^ 2 + 9 / 4) ≤ -1 / 3` (`∀ x : ℝ`).
    4. Exact Complex Saddle Verification (Report 21, Lemma 1.2):
         - For `rgSaddle = 2 + (√5 / 2) * i`:
             `(rgSaddle - 1) ^ 2 + 9 / 4 = 2 + √5 * i`,
             `Complex.normSq ((rgSaddle - 1) ^ 2 + 9 / 4) = ‖(rgSaddle - 1) ^ 2 + 9 / 4‖ ^ 2 = 9`,
             `‖(rgSaddle - 1) ^ 2 + 9 / 4‖ = 3`.
         - Exact saddle equation `φ'(rgSaddle) = -1 + 2 * (rgSaddle - 1) / ((rgSaddle - 1) ^ 2 + 9 / 4) = 0`.
         - Exact non-degenerate second derivative `φ''(rgSaddle) = -(5 / 9) - (2 √5 / 9) * i ≠ 0`
           with `‖φ''(rgSaddle)‖ ^ 2 = 5 / 9`.
    5. 2-Line Monotonicity Criterion & Real-Part Radius Boost (Report 21, Lemma 1.1 & Section 2.3):
         - `P'(t) > 0` on `[0, 1)`, `P'(1) ≥ 0`, continuous `P'` on `[0, 1]` implies `P` is strictly
           increasing on `[0, 1]`, and `P 0 = 0` implies `0 < P 1`.
         - Real-Part Radius Boost: `‖w‖ ^ 2 = r ^ 2 + 2 * r * (w - r).re + ‖w - r‖ ^ 2`, so
           `r > 0` and `(w - r).re > 0` imply `r ^ 2 < ‖w‖ ^ 2` and `r < ‖w‖`.
    6. 2D ACF Exponent Collapse on `U₀(r_n)` & Sharp `n = 2` Extremal (Report 21, Theorem 2):
         - `(a / (n * r)) ^ 4 ≤ 1 / n ^ 2` (`a ≥ 0, r > 0, n > 0`) implies `a / r ≤ √n`,
           plus its complex logarithmic-derivative form `‖z * P'z / Pz‖ ≤ √n`.
         - Sharp `n = 2` extremal constant: `0 < 4 - 2 √2 < √2` and `0.828 √2 < 4 - 2 √2`.
-/

import DualSmaleAsymptotic.EffectiveLockCore

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Exact RG Cascade Rational Constants (Report 21, Section 2.1) -/

/-- The exact rational base critical point `u₀ = 1 + (3 / 2) * i` of the RG cascade
    (Report 21, Section 2.1). -/
def rgU0 : ℂ := ⟨1, 3 / 2⟩

/-- The exact rational geometric growth factor `γ = 21 / 13` of the RG cascade
    (Report 21, Section 2.1). -/
def rgGamma : ℝ := 21 / 13

/-- The exact geometric decay rate `Λ_j = γ ^ j * m₀` at cascade level `j`
    (Report 21, Section 2.1). -/
def rgLambda (m₀ : ℝ) (j : ℕ) : ℝ := rgGamma ^ j * m₀

/-- The critical point `ζ_i = (m i / Λ_i) * u₀` at 0-indexed cascade level `i`
    (corresponding to `ζ_{i+1} = (m_{i+1} / Λ_i) * u₀` in Report 21, Section 2.1). -/
noncomputable def rgZeta (m₀ : ℝ) (m : ℕ → ℝ) (i : ℕ) : ℂ :=
  ((m i / rgLambda m₀ i : ℝ) : ℂ) * rgU0

/-- Exact norm squared of `rgU0`: `Complex.normSq rgU0 = 13 / 4` and `‖rgU0‖ ^ 2 = 13 / 4`. -/
theorem rgU0_norm_sq :
    Complex.normSq rgU0 = 13 / 4 ∧ ‖rgU0‖ ^ 2 = 13 / 4 := by
  have hns : Complex.normSq rgU0 = 13 / 4 := by
    unfold rgU0
    rw [Complex.normSq_apply]
    norm_num
  refine ⟨hns, ?_⟩
  rw [← Complex.normSq_eq_norm_sq]
  exact hns

/-- Exact RG growth factor formula `1 + 2 * rgU0.re / ‖rgU0‖ ^ 2 = rgGamma = 21 / 13`. -/
theorem rgGamma_eq_one_add :
    1 + 2 * rgU0.re / ‖rgU0‖ ^ 2 = rgGamma ∧ rgGamma = 21 / 13 := by
  rw [rgU0_norm_sq.2]
  unfold rgU0 rgGamma
  norm_num

/-- Strict growth of the RG cascade rate: `1 < rgGamma`, `rgGamma - 1 = 8 / 13`, and `0 < rgGamma - 1`. -/
theorem rgGamma_gt_one :
    (1 : ℝ) < rgGamma ∧ rgGamma - 1 = 8 / 13 ∧ (0 : ℝ) < rgGamma - 1 := by
  unfold rgGamma
  norm_num

/-- Inverse RG decay factor `rgGamma⁻¹ = 13 / 21 ∈ (0, 1)`. -/
theorem rgGamma_inv_bounds :
    rgGamma⁻¹ = 13 / 21 ∧ (0 : ℝ) < 13 / 21 ∧ (13 / 21 : ℝ) < 1 := by
  unfold rgGamma
  norm_num

/-- The RG geometric decay factor `(13 / 21) ^ M` already shatters Goel's `2 / 5` barrier
    at `M = 2` (`169 / 441 < 2 / 5`) and `M = 3` (`2197 / 9261 < 2 / 5`). -/
theorem rg_decay_shatters_two_fifths :
    (13 / 21 : ℝ) ^ 2 < 2 / 5 ∧ (13 / 21 : ℝ) ^ 3 < 2 / 5 := by
  norm_num

/-! ### Part 2: Exact RG Telescoping Identity & Perturbation Invariance (Report 21, Section 2.2) -/

/-- **Single-Level RG Cancellation**: for `m₀ > 0` and ANY `m i > 0`, the linear coefficient
    contribution at level `i` is completely independent of `m i`:
      `m i * (2 * (rgZeta m₀ m i).re / ‖rgZeta m₀ m i‖ ^ 2) = (rgGamma - 1) * rgLambda m₀ i`. -/
theorem rg_single_level_linear_coeff {m₀ : ℝ} (hm₀ : 0 < m₀) (m : ℕ → ℝ) (i : ℕ)
    (hmi : 0 < m i) :
    m i * (2 * (rgZeta m₀ m i).re / ‖rgZeta m₀ m i‖ ^ 2) =
      (rgGamma - 1) * rgLambda m₀ i := by
  have hγ_pos : 0 < rgGamma := by unfold rgGamma; norm_num
  have hΛ_pos : 0 < rgLambda m₀ i := mul_pos (pow_pos hγ_pos i) hm₀
  have hΛ_ne : rgLambda m₀ i ≠ 0 := ne_of_gt hΛ_pos
  set c : ℝ := m i / rgLambda m₀ i
  have hc_pos : 0 < c := div_pos hmi hΛ_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hre : (rgZeta m₀ m i).re = c := by
    unfold rgZeta rgU0
    change (((c : ℝ) : ℂ) * (⟨1, 3 / 2⟩ : ℂ)).re = c
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only
    ring
  have hnorm_sq : ‖rgZeta m₀ m i‖ ^ 2 = c ^ 2 * (13 / 4 : ℝ) := by
    unfold rgZeta
    change ‖((c : ℝ) : ℂ) * rgU0‖ ^ 2 = c ^ 2 * (13 / 4 : ℝ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, rgU0_norm_sq.2]
  have hmi_eq : m i = c * rgLambda m₀ i := (div_mul_cancel₀ (m i) hΛ_ne).symm
  rw [hre, hnorm_sq, hmi_eq]
  have hden_ne : c ^ 2 * (13 / 4 : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc_ne) (by norm_num)
  apply mul_right_cancel₀ hden_ne
  have h1 : (2 * c / (c ^ 2 * (13 / 4 : ℝ))) * (c ^ 2 * (13 / 4 : ℝ)) = 2 * c :=
    div_mul_cancel₀ _ hden_ne
  have hγ1 : rgGamma - 1 = 8 / 13 := rgGamma_gt_one.2.1
  rw [hγ1]
  calc c * rgLambda m₀ i * (2 * c / (c ^ 2 * (13 / 4 : ℝ))) * (c ^ 2 * (13 / 4 : ℝ))
      = c * rgLambda m₀ i * ((2 * c / (c ^ 2 * (13 / 4 : ℝ))) * (c ^ 2 * (13 / 4 : ℝ))) := by ring
    _ = c * rgLambda m₀ i * (2 * c) := by rw [h1]
    _ = (8 / 13 : ℝ) * rgLambda m₀ i * (c ^ 2 * (13 / 4 : ℝ)) := by ring

/-- **Exact RG Telescoping Identity** (Report 21, Section 2.2, proved by induction on `j`):
    For `m₀ > 0` and ANY sequence `m : ℕ → ℝ` of strictly positive multiplicities,
      `m₀ + ∑ i ∈ Finset.range j, m i * (2 * (rgZeta m₀ m i).re / ‖rgZeta m₀ m i‖ ^ 2) = (21 / 13) ^ j * m₀`. -/
theorem rg_telescoping_identity {m₀ : ℝ} (hm₀ : 0 < m₀) (m : ℕ → ℝ)
    (hm_pos : ∀ i : ℕ, 0 < m i) (j : ℕ) :
    m₀ + ∑ i ∈ Finset.range j, m i * (2 * (rgZeta m₀ m i).re / ‖rgZeta m₀ m i‖ ^ 2) =
      (21 / 13 : ℝ) ^ j * m₀ := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, rg_single_level_linear_coeff hm₀ m j (hm_pos j)]
    unfold rgLambda rgGamma
    rw [pow_succ]
    ring

/-- **Exact Perturbation Invariance of the RG Telescoping Rate** (Report 21, Section 2.2):
    Perturbing `m_i` arbitrarily among positive reals leaves the cumulative linear decay rate
    identically unchanged for every level `j`. -/
theorem rg_telescoping_perturbation_invariance {m₀ : ℝ} (hm₀ : 0 < m₀)
    (m₁ m₂ : ℕ → ℝ) (hm₁ : ∀ i : ℕ, 0 < m₁ i) (hm₂ : ∀ i : ℕ, 0 < m₂ i) (j : ℕ) :
    ∑ i ∈ Finset.range j, m₁ i * (2 * (rgZeta m₀ m₁ i).re / ‖rgZeta m₀ m₁ i‖ ^ 2) =
      ∑ i ∈ Finset.range j, m₂ i * (2 * (rgZeta m₀ m₂ i).re / ‖rgZeta m₀ m₂ i‖ ^ 2) := by
  have h1 := rg_telescoping_identity hm₀ m₁ hm₁ j
  have h2 := rg_telescoping_identity hm₀ m₂ hm₂ j
  linarith

/-- Exact quadratic-factor positivity on `ℝ` (Report 21, Section 2.2):
    for any `t, x, y : ℝ` with `y ≠ 0`,
      `1 - (2 * x / (x ^ 2 + y ^ 2)) * t + t ^ 2 / (x ^ 2 + y ^ 2) = ((t - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) > 0`. -/
theorem rg_quadratic_factor_pos (t x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    1 - (2 * x / (x ^ 2 + y ^ 2)) * t + t ^ 2 / (x ^ 2 + y ^ 2) =
      ((t - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) ∧
    (0 : ℝ) < ((t - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hden_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hden_ne : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hnum_pos : 0 < (t - x) ^ 2 + y ^ 2 := by positivity
  refine ⟨?_, div_pos hnum_pos hden_pos⟩
  apply mul_right_cancel₀ hden_ne
  have h1 : (2 * x / (x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) = 2 * x := div_mul_cancel₀ _ hden_ne
  have h2 : (t ^ 2 / (x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) = t ^ 2 := div_mul_cancel₀ _ hden_ne
  have h3 : (((t - x) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) = (t - x) ^ 2 + y ^ 2 :=
    div_mul_cancel₀ _ hden_ne
  linear_combination -t * h1 + h2 - h3

/-! ### Part 3: AM–GM Derivative Bound & Steepest-Descent Real-Axis Rate (Report 21) -/

/-- **AM–GM Derivative Bound** (Report 21, Section 2.2 line 123):
    For all `t, x : ℝ` and `0 < y`:
      `2 * (t - x) / ((t - x) ^ 2 + y ^ 2) ≤ 1 / y`. -/
theorem amgm_deriv_bound (t x : ℝ) {y : ℝ} (hy : 0 < y) :
    2 * (t - x) / ((t - x) ^ 2 + y ^ 2) ≤ 1 / y := by
  have hden_pos : 0 < (t - x) ^ 2 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_pos hy]
  have hsq : 0 ≤ (t - x - y) ^ 2 := sq_nonneg (t - x - y)
  have hexp : 1 * ((t - x) ^ 2 + y ^ 2) - 2 * (t - x) * y = (t - x - y) ^ 2 := by ring
  linarith

/-- Scaled RG level derivative upper bound (Report 21, Section 2.2 line 123):
    with `y_i = (3 / 2) * (m_i / Λ)` (`m_i > 0`, `Λ > 0`),
      `m_i * (2 * (t - x) / ((t - x) ^ 2 + ((3 / 2) * (m_i / Λ)) ^ 2)) ≤ (2 / 3) * Λ`. -/
theorem rg_level_deriv_upper_bound (t x : ℝ) {m_i Λ : ℝ} (hm : 0 < m_i) (hΛ : 0 < Λ) :
    m_i * (2 * (t - x) / ((t - x) ^ 2 + ((3 / 2 : ℝ) * (m_i / Λ)) ^ 2)) ≤ (2 / 3 : ℝ) * Λ := by
  have hy_pos : 0 < (3 / 2 : ℝ) * (m_i / Λ) := by positivity
  have hbound := amgm_deriv_bound t x hy_pos
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hm)
  have hrhs : m_i * (1 / ((3 / 2 : ℝ) * (m_i / Λ))) = (2 / 3 : ℝ) * Λ := by
    have hm_ne : m_i ≠ 0 := ne_of_gt hm
    have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ
    have hy_ne : (3 / 2 : ℝ) * (m_i / Λ) ≠ 0 := ne_of_gt hy_pos
    apply mul_right_cancel₀ hy_ne
    have h1 : (1 / ((3 / 2 : ℝ) * (m_i / Λ))) * ((3 / 2 : ℝ) * (m_i / Λ)) = 1 :=
      one_div_mul_cancel hy_ne
    have h2 : (m_i / Λ) * Λ = m_i := div_mul_cancel₀ _ hΛ_ne
    calc m_i * (1 / ((3 / 2 : ℝ) * (m_i / Λ))) * ((3 / 2 : ℝ) * (m_i / Λ))
        = m_i * ((1 / ((3 / 2 : ℝ) * (m_i / Λ))) * ((3 / 2 : ℝ) * (m_i / Λ))) := by ring
      _ = m_i := by rw [h1, mul_one]
      _ = (m_i / Λ) * Λ := h2.symm
      _ = (2 / 3 : ℝ) * Λ * ((3 / 2 : ℝ) * (m_i / Λ)) := by ring
  linarith

/-- **Universal Real-Axis Saddle Derivative Bound** (Report 21, Lemma 1.2 & Part 1A):
    For every `x : ℝ`, `φ'(x) = -1 + 2 * (x - 1) / ((x - 1) ^ 2 + 9 / 4) ≤ -(1 / 3)`. -/
theorem rg_phi_real_deriv_le_neg_third (x : ℝ) :
    -(1 : ℝ) + 2 * (x - 1) / ((x - 1) ^ 2 + 9 / 4) ≤ -(1 / 3 : ℝ) := by
  have h := amgm_deriv_bound x 1 (by norm_num : (0 : ℝ) < 3 / 2)
  have h94 : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
  have h23 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  rw [h94, h23] at h
  linarith

/-! ### Part 4: Exact Complex Saddle Verification (Report 21, Lemma 1.2) -/

/-- The exact upper-half-plane saddle point `s_+ = 2 + i * (√5 / 2)` of
    `φ(s) = -s + log (((s - 1) ^ 2 + 9 / 4) / (13 / 4))` (Report 21, Lemma 1.2). -/
noncomputable def rgSaddle : ℂ := ⟨2, Real.sqrt 5 / 2⟩

/-- Exact complex quadratic evaluation at the saddle point `rgSaddle`:
    `(rgSaddle - 1) ^ 2 + 9 / 4 = 2 + i * √5`. -/
theorem rgSaddle_quad_eq :
    (rgSaddle - 1) ^ 2 + (9 / 4 : ℂ) = ⟨2, Real.sqrt 5⟩ := by
  have h94 : (9 / 4 : ℂ) = ((9 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [h94]
  apply Complex.ext
  · unfold rgSaddle
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(1 / 4 : ℝ) * h5
  · unfold rgSaddle
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only
    ring

/-- Exact norm-squared evaluation at the saddle point:
    `Complex.normSq ((rgSaddle - 1) ^ 2 + 9 / 4) = 9`,
    `‖(rgSaddle - 1) ^ 2 + 9 / 4‖ ^ 2 = 9`, and `‖(rgSaddle - 1) ^ 2 + 9 / 4‖ = 3`. -/
theorem rgSaddle_quad_normSq_eq_nine :
    Complex.normSq ((rgSaddle - 1) ^ 2 + (9 / 4 : ℂ)) = 9 ∧
    ‖(rgSaddle - 1) ^ 2 + (9 / 4 : ℂ)‖ ^ 2 = 9 ∧
    ‖(rgSaddle - 1) ^ 2 + (9 / 4 : ℂ)‖ = 3 := by
  rw [rgSaddle_quad_eq]
  have hns : Complex.normSq (⟨2, Real.sqrt 5⟩ : ℂ) = 9 := by
    rw [Complex.normSq_apply]
    dsimp only
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hsq : ‖(⟨2, Real.sqrt 5⟩ : ℂ)‖ ^ 2 = 9 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hns
  have hnorm : ‖(⟨2, Real.sqrt 5⟩ : ℂ)‖ = 3 := by
    have hnn : 0 ≤ ‖(⟨2, Real.sqrt 5⟩ : ℂ)‖ := norm_nonneg _
    have hdiff : (‖(⟨2, Real.sqrt 5⟩ : ℂ)‖ - 3) * (‖(⟨2, Real.sqrt 5⟩ : ℂ)‖ + 3) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · linarith
  exact ⟨hns, hsq, hnorm⟩

/-- **Exact Complex Saddle Verification** (Report 21, Lemma 1.2):
    `φ'(rgSaddle) = -1 + 2 * (rgSaddle - 1) / ((rgSaddle - 1) ^ 2 + 9 / 4) = 0`. -/
theorem rgSaddle_phi_deriv_eq_zero :
    -(1 : ℂ) + 2 * (rgSaddle - 1) / ((rgSaddle - 1) ^ 2 + (9 / 4 : ℂ)) = 0 := by
  have hden_ne : (rgSaddle - 1) ^ 2 + (9 / 4 : ℂ) ≠ 0 := by
    intro h0
    have hsq := rgSaddle_quad_normSq_eq_nine.2.1
    rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    norm_num at hsq
  have hnum_eq : 2 * (rgSaddle - 1) = (rgSaddle - 1) ^ 2 + (9 / 4 : ℂ) := by
    rw [rgSaddle_quad_eq]
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2c]
    apply Complex.ext
    · unfold rgSaddle
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp only
      ring
    · unfold rgSaddle
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      dsimp only
      ring
  rw [hnum_eq, div_self hden_ne]
  ring

/-- **Exact Complex Second Derivative at the Saddle Point** (Report 21, Lemma 1.2):
    `φ''(rgSaddle) = 2 * (9 / 4 - (rgSaddle - 1) ^ 2) / ((rgSaddle - 1) ^ 2 + 9 / 4) ^ 2 = -(5 / 9) - i * (2 * √5 / 9)`. -/
theorem rgSaddle_phi_second_deriv_eq :
    2 * ((9 / 4 : ℂ) - (rgSaddle - 1) ^ 2) / ((rgSaddle - 1) ^ 2 + (9 / 4 : ℂ)) ^ 2 =
      ⟨-(5 / 9 : ℝ), -(2 * Real.sqrt 5 / 9)⟩ := by
  have hden_ne : (rgSaddle - 1) ^ 2 + (9 / 4 : ℂ) ≠ 0 := by
    intro h0
    have hsq := rgSaddle_quad_normSq_eq_nine.2.1
    rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    norm_num at hsq
  rw [div_eq_iff (pow_ne_zero 2 hden_ne), rgSaddle_quad_eq]
  have hsub : (9 / 4 : ℂ) - (rgSaddle - 1) ^ 2 = (9 / 2 : ℂ) - ⟨2, Real.sqrt 5⟩ := by
    have hq := rgSaddle_quad_eq
    linear_combination -hq
  rw [hsub]
  have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
  have h92 : (9 / 2 : ℂ) = ((9 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2c, h92]
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    dsimp only
    linear_combination -(13 / 9 : ℝ) * h5
  · simp only [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    dsimp only
    linear_combination -((2 / 9 : ℝ) * Real.sqrt 5) * h5

/-- Strict non-degeneracy of the saddle point `rgSaddle` (Report 21, Lemma 1.2):
    `φ''(rgSaddle) ≠ 0` and `‖φ''(rgSaddle)‖ ^ 2 = 5 / 9`. -/
theorem rgSaddle_phi_second_deriv_ne_zero :
    2 * ((9 / 4 : ℂ) - (rgSaddle - 1) ^ 2) / ((rgSaddle - 1) ^ 2 + (9 / 4 : ℂ)) ^ 2 ≠ 0 ∧
    ‖(⟨-(5 / 9 : ℝ), -(2 * Real.sqrt 5 / 9)⟩ : ℂ)‖ ^ 2 = 5 / 9 := by
  have hnorm_sq : ‖(⟨-(5 / 9 : ℝ), -(2 * Real.sqrt 5 / 9)⟩ : ℂ)‖ ^ 2 = 5 / 9 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp only
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    linear_combination (4 / 81 : ℝ) * h5
  refine ⟨?_, hnorm_sq⟩
  rw [rgSaddle_phi_second_deriv_eq]
  intro h0
  rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hnorm_sq
  norm_num at hnorm_sq

/-! ### Part 5: 2-Line Monotonicity Criterion & Real-Part Radius Boost (Report 21) -/

/-- **2-Line Monotonicity Criterion (Strict Monotonicity on `[0, 1]`)** (Report 21, Lemma 1.1):
    If `P` has continuous derivative `P'` on `[0, 1]` with `P'(t) > 0` on `[0, 1)` and `P'(1) ≥ 0`,
    then `P s < P t` whenever `0 ≤ s < t ≤ 1`. -/
theorem monotonicity_criterion_strictMono {P P' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt P (P' t) t)
    (hcont : ContinuousOn P' (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < P' t)
    (h1 : 0 ≤ P' 1)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    P s < P t := by
  have hs_lt1 : s < 1 := lt_of_lt_of_le hst ht1
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, le_of_lt hs_lt1⟩
  have hPs_pos : 0 < P' s := hpos s ⟨hs0, hs_lt1⟩
  have hcwa : ContinuousWithinAt P' (Set.Icc (0 : ℝ) 1) s := hcont s hs_mem
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcwa (P' s / 2) (by linarith)
  set a : ℝ := min t (s + δ / 2)
  have hs_lt_a : s < a := lt_min hst (by linarith)
  have ha_le_t : a ≤ t := min_le_left _ _
  have ha_le_1 : a ≤ 1 := le_trans ha_le_t ht1
  have ha_lt_sδ : a < s + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub_sa : Set.uIcc s a ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Set.uIcc_of_le (le_of_lt hs_lt_a)] at hx
    exact ⟨le_trans hs0 hx.1, le_trans hx.2 ha_le_1⟩
  have hint_sa : IntervalIntegrable P' MeasureTheory.volume s a :=
    (hcont.mono hsub_sa).intervalIntegrable
  have hftc_sa := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hderiv x (hsub_sa hx)) hint_sa
  have hpt_sa : ∀ x ∈ Set.Icc s a, P' s / 2 ≤ P' x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs0 hx.1, le_trans hx.2 ha_le_1⟩
    have hx_dist : dist x s < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - s)]
      linarith [hx.2, ha_lt_sδ]
    have hP'x := hδ hx_mem hx_dist
    rw [Real.dist_eq] at hP'x
    linarith [(abs_lt.mp hP'x).1]
  have hcont_c : Continuous (fun _ : ℝ => P' s / 2) := continuous_const
  have hconst_int : ∫ _x in s..a, P' s / 2 = (P' s / 2) * a - (P' s / 2) * s := by
    have hdc : ∀ x ∈ Set.uIcc s a, HasDerivAt (fun y : ℝ => (P' s / 2) * y) (P' s / 2) x :=
      fun x _ => ((hasDerivAt_id' x).const_mul (P' s / 2)).congr_deriv (by ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdc (hcont_c.intervalIntegrable s a)
  have hmono_sa := intervalIntegral.integral_mono_on (le_of_lt hs_lt_a)
    (hcont_c.intervalIntegrable s a) hint_sa hpt_sa
  have hpos_sa : 0 < (P' s / 2) * a - (P' s / 2) * s := by
    rw [← mul_sub]
    exact mul_pos (by linarith) (by linarith)
  have hPa_gt : P s < P a := by linarith
  have hsub_at : Set.uIcc a t ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Set.uIcc_of_le ha_le_t] at hx
    exact ⟨le_trans (le_trans hs0 (le_of_lt hs_lt_a)) hx.1, le_trans hx.2 ht1⟩
  have hint_at : IntervalIntegrable P' MeasureTheory.volume a t :=
    (hcont.mono hsub_at).intervalIntegrable
  have hftc_at := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hderiv x (hsub_at hx)) hint_at
  have hnn_at : 0 ≤ ∫ x in a..t, P' x := by
    refine intervalIntegral.integral_nonneg ha_le_t (fun x hx => ?_)
    by_cases hx1 : x = 1
    · rw [hx1]; exact h1
    · exact le_of_lt (hpos x
        ⟨le_trans (le_trans hs0 (le_of_lt hs_lt_a)) hx.1, lt_of_le_of_ne (le_trans hx.2 ht1) hx1⟩)
  linarith

/-- **2-Line Monotonicity Criterion (`P(1) > 0`)** (Report 21, Lemma 1.1):
    If `P 0 = 0`, `P` has continuous derivative `P'` on `[0, 1]` with `P'(t) > 0` on `[0, 1)`
    and `P'(1) ≥ 0` (e.g. `P'(1) = 0`), then `0 < P 1`. -/
theorem monotonicity_criterion_pos_at_one {P P' : ℝ → ℝ}
    (hP0 : P 0 = 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt P (P' t) t)
    (hcont : ContinuousOn P' (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < P' t)
    (h1 : 0 ≤ P' 1) :
    0 < P 1 := by
  have h := monotonicity_criterion_strictMono hderiv hcont hpos h1
    (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1) (le_rfl : (1 : ℝ) ≤ 1)
  linarith

/-- **Real-Part Radius Boost** (Report 21, Section 2.3 line 134):
    For any `w : ℂ` and `r : ℝ`:
      1. `‖w‖ ^ 2 = r ^ 2 + 2 * r * (w - (r : ℂ)).re + ‖w - (r : ℂ)‖ ^ 2`;
      2. If `0 < r` and `0 < (w - (r : ℂ)).re`, then `r ^ 2 < ‖w‖ ^ 2` and `r < ‖w‖`. -/
theorem real_part_radius_boost (w : ℂ) (r : ℝ) :
    ‖w‖ ^ 2 = r ^ 2 + 2 * r * (w - (r : ℂ)).re + ‖w - (r : ℂ)‖ ^ 2 ∧
    (0 < r → 0 < (w - (r : ℂ)).re → r ^ 2 < ‖w‖ ^ 2 ∧ r < ‖w‖) := by
  have hid : ‖w‖ ^ 2 = r ^ 2 + 2 * r * (w - (r : ℂ)).re + ‖w - (r : ℂ)‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  refine ⟨hid, fun hr hre => ?_⟩
  have hcross_pos : 0 < 2 * r * (w - (r : ℂ)).re := by positivity
  have hdiff_nn : 0 ≤ ‖w - (r : ℂ)‖ ^ 2 := sq_nonneg _
  have hsq_lt : r ^ 2 < ‖w‖ ^ 2 := by linarith
  have hlt : r < ‖w‖ := by
    refine lt_of_not_ge (fun hle => ?_)
    have hpow := pow_le_pow_left₀ (norm_nonneg w) hle 2
    linarith
  exact ⟨hsq_lt, hlt⟩

/-! ### Part 6: 2D ACF Exponent Collapse on `U₀(r_n)` & Sharp `n = 2` Extremal (Report 21, Theorem 2) -/

/-- **2D ACF Exponent Collapse (Theorem 2 of Report 21, Algebraic Core)**:
    If `0 ≤ a`, `0 < r`, `0 < n`, and `(a / (n * r)) ^ 4 ≤ 1 / n ^ 2`, then
      `a / r ≤ Real.sqrt n`. -/
theorem acf_exponent_collapse_u0 {a r n : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hn : 0 < n)
    (hacf : (a / (n * r)) ^ 4 ≤ 1 / n ^ 2) :
    a / r ≤ Real.sqrt n := by
  set x : ℝ := a / r
  have hx_nn : 0 ≤ x := div_nonneg ha (le_of_lt hr)
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hn4_pos : 0 < n ^ 4 := pow_pos hn 4
  have hn4_ne : n ^ 4 ≠ 0 := ne_of_gt hn4_pos
  have hdiv_eq : a / (n * r) = x / n := by
    dsimp only [x]
    rw [div_div, mul_comm r n]
  rw [hdiv_eq, div_pow] at hacf
  have hmul := mul_le_mul_of_nonneg_right hacf (le_of_lt hn4_pos)
  have hlhs : (x ^ 4 / n ^ 4) * n ^ 4 = x ^ 4 := div_mul_cancel₀ _ hn4_ne
  have hrhs : (1 / n ^ 2) * n ^ 4 = n ^ 2 := by
    rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring, ← mul_assoc,
      one_div_mul_cancel (pow_ne_zero 2 hn_ne), one_mul]
  have hx4 : x ^ 4 ≤ n ^ 2 := by linarith
  have hx2 : x ^ 2 ≤ n := by
    refine le_of_not_gt (fun hgt => ?_)
    have hsq : n ^ 2 < (x ^ 2) ^ 2 := by
      calc n ^ 2 = n * n := sq n
        _ < x ^ 2 * x ^ 2 := mul_lt_mul'' hgt hgt (le_of_lt hn) (le_of_lt hn)
        _ = (x ^ 2) ^ 2 := (sq (x ^ 2)).symm
    have hx4_eq : (x ^ 2) ^ 2 = x ^ 4 := by ring
    linarith
  refine le_of_not_gt (fun hgt => ?_)
  have hsq_lt : (Real.sqrt n) ^ 2 < x ^ 2 := by
    calc (Real.sqrt n) ^ 2 = Real.sqrt n * Real.sqrt n := sq (Real.sqrt n)
      _ < x * x := mul_lt_mul'' hgt hgt (Real.sqrt_nonneg n) (Real.sqrt_nonneg n)
      _ = x ^ 2 := (sq x).symm
  rw [Real.sq_sqrt (le_of_lt hn)] at hsq_lt
  linarith

/-- **Complex Degree-`n` Form of 2D ACF Exponent Collapse** (Report 21, Theorem 2):
    For `n ≥ 2` and `z, P'z, Pz : ℂ` with `Pz ≠ 0`,
      `(‖z‖ * ‖P'z‖ / (n * ‖Pz‖)) ^ 4 ≤ 1 / n ^ 2 → ‖z * P'z / Pz‖ ≤ Real.sqrt n`. -/
theorem acf_exponent_collapse_u0_nat {n : ℕ} (hn : 2 ≤ n) {z P'z Pz : ℂ} (hPz : Pz ≠ 0)
    (hacf : (‖z‖ * ‖P'z‖ / ((n : ℝ) * ‖Pz‖)) ^ 4 ≤ 1 / (n : ℝ) ^ 2) :
    ‖z * P'z / Pz‖ ≤ Real.sqrt (n : ℝ) := by
  rw [norm_div, norm_mul]
  exact acf_exponent_collapse_u0 (mul_nonneg (norm_nonneg z) (norm_nonneg P'z))
    (norm_pos_iff.mpr hPz) (Nat.cast_pos.mpr (by omega)) hacf

/-- **Sharp `n = 2` Extremal Constant Bounds** (Report 21, Theorem 2 Remark):
    On `P_ext` at `n = 2`, the sharp maximum `4 - 2 * √2` satisfies
      `0 < 4 - 2 * √2 < √2` and `(828 / 1000) * √2 < 4 - 2 * √2`. -/
theorem sharp_n2_extremal_lt_sqrt_two :
    (0 : ℝ) < 4 - 2 * Real.sqrt 2 ∧
    4 - 2 * Real.sqrt 2 < Real.sqrt 2 ∧
    (828 / 1000 : ℝ) * Real.sqrt 2 < 4 - 2 * Real.sqrt 2 := by
  have hs_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 2 * Real.sqrt 2 < 4 := by
    refine lt_of_not_ge (fun hge => ?_)
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hge 2
    rw [mul_pow, hs_sq] at hpow
    norm_num at hpow
  have h2 : 4 < 3 * Real.sqrt 2 := by
    refine lt_of_not_ge (fun hge => ?_)
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2) hge 2
    rw [mul_pow, hs_sq] at hpow
    norm_num at hpow
  have h3 : (2828 / 1000 : ℝ) * Real.sqrt 2 < 4 := by
    refine lt_of_not_ge (fun hge => ?_)
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hge 2
    rw [mul_pow, hs_sq] at hpow
    norm_num at hpow
  exact ⟨by linarith, by linarith, by linarith⟩

end DualSmaleAsymptotic
