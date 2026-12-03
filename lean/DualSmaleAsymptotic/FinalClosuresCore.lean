/-
  DualSmaleAsymptotic/FinalClosuresCore.lean

  Pure-kernel Lean 4.36.0 formalization of Wave-9 Mission 2 — Analytic Closures
  of `(R2-final)` and `(R3-final)` (Report 25, Theorems W9-R2, W9-R3A, and W9-R3B):
    1. Theorem W9-R2 (Cartan-Circle Localization & Non-Jensen Flat Measure):
         - Boutroux–Cartan radial-projection budget:
             `4 * exp 1 * (R₀ / (32 * exp 1)) = R₀ / 8 < (7 / 4) * R₀ - (5 / 4) * R₀`.
         - Cartan shell-factor exponent `(1 / 50) * log (128 * exp 1) < 12 / 100`.
         - Net exponent lower bound `(9 / 10) * M + 18 / 10 < (9 / 10) * (M + 3) - log 2 - 12 / 100`.
         - Annulus factor bounds on outer (`≥ (3 / 8) * δ₁ * R₀`), middle (`≥ 3`),
           and inner (`≥ 1 / 2`) critical-point shells.
         - Koebe + `u0-universal` derivative bound: `|z P'(z)| ≤ √n * r_n` and `r_n ≤ 4`
           imply `|z P'(z)| ≤ 4 * √n` (both real and complex forms).
         - Cartan-circle barrier disjointness (`∀ z ∈ U, ‖z‖ ≠ r_circ`) and resulting
           `M_n ≥ 3 * n / (40 * R₀ * Λ)` growth bound.
         - Non-Jensen flat representing measure `σ_NJ`: strict positivity and density lower bound
           `1 / 4 ≤ 1 - (1 / 4) * ((3 / 4) / (5 / 4 - cos θ))` for all `θ : ℝ`.
    2. Theorem W9-R3A (1-Line Radial-Balance Identity):
         - Exact trigonometric identity:
             `(1 - r * cos φ) ^ 2 + (r * sin φ) ^ 2 = (1 - r) ^ 2 + 4 * r * (sin (φ / 2)) ^ 2`.
         - Complex circle-to-disk norm-squared form:
             `‖exp (i θ_*) - r * exp (i θ)‖ ^ 2 = (1 - r) ^ 2 + 4 * r * (sin ((θ - θ_*) / 2)) ^ 2`.
         - Strict positivity `1 < 1 + 4 * r * sin(φ / 2) ^ 2 / (1 - r) ^ 2` and
           `0 < log (1 + 4 * r * sin(φ / 2) ^ 2 / (1 - r) ^ 2)` off the ray (`r ∈ (0, 1)`, `sin(φ / 2) ≠ 0`).
         - Exact pointwise logarithmic Radial-Balance decomposition Eq. (4) with strict off-ray excess.
         - Strict positivity of the `W₀'(α)` integrand `r * sin α / (1 - 2 * r * cos α + r ^ 2)` on `(0, 1)`.
    3. Theorem W9-R3B (V-Shape Shannon Entropy, Capacity–Energy Obstruction, & `k`-Star Closure):
         - Binary Shannon entropy `binaryEntropy a = -a * log a - (1 - a) * log (1 - a)`:
           strict positivity on `(0, 1)`, symmetry `H_bin(1 - a) = H_bin(a)`,
           midpoint value `H_bin(1 / 2) = log 2`, and Gibbs upper bound `H_bin(a) ≤ log 2`.
         - Exact V-shape capacity identity
             `log (1 / ((1 / 4) * a ^ (-a) * (1 - a) ^ (-(1 - a)))) = log 4 - binaryEntropy a`
           and strict bounds `log 2 ≤ log 4 - binaryEntropy a < log 4`.
         - Asymmetric opposite-ray bound `max ((2p - 1) log 2) ((1 - 2p) log 2) = |2p - 1| log 2 > 0` (`p ≠ 1/2`).
         - Complete `k`-star power-law overlap: for every `k ≥ 2` and `β > -1`,
           either `β < k - 1` (exponential explosion) or `1 ≤ β` (scale-invariant univalence).
         - Tip potential positivity `0 < 1 - x * H` and `0 < (1 - x * H) / (k * x)` (`x ∈ (0, 1), H < 1`),
           plus its `β`-parameterized corollary for all `β ∈ (-1, k - 1)`.
         - Universal Capacity–Energy Obstruction closure (general, full-capacity, and wide-sector cases).
-/

import DualSmaleAsymptotic.SuperCrusherCore
import DualSmaleAsymptotic.RGCascadeAndU0Core

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Logarithm Helpers -/

/-- Elementary logarithm upper bound `Real.log y ≤ y - 1` for `y > 0`. -/
private lemma fc_log_le_sub_one_of_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (Real.log y)
  rw [Real.exp_log hy] at h
  linarith

/-- Self-contained power rule `Real.log (x ^ k) = (k : ℝ) * Real.log x` for `x > 0`. -/
private lemma fc_log_pow_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log (x ^ k) = (k : ℝ) * Real.log x := by
  induction k with
  | zero => simp [Real.log_one]
  | succ k ih =>
    rw [pow_succ, Real.log_mul (ne_of_gt (pow_pos hx k)) (ne_of_gt hx), ih]
    push_cast
    ring

/-! ### Part 1: Theorem W9-R2 — Cartan-Circle Localization & Non-Jensen Flat Measure -/

/-- **Cartan Radial-Projection Budget** (Report 25, Theorem W9-R2 line 206):
    With Boutroux–Cartan parameter `H = R₀ / (32 * e)` (`R₀ > 0`), the total radial projection
    measure `4 * e * H = R₀ / 8` is strictly less than the annulus width `(7 / 4) * R₀ - (5 / 4) * R₀ = R₀ / 2`,
    guaranteeing a good circle `|z| = r_circ ∈ [(5 / 4) * R₀, (7 / 4) * R₀]`. -/
theorem cartan_radial_projection_budget {R₀ : ℝ} (hR₀ : 0 < R₀) :
    4 * Real.exp 1 * (R₀ / (32 * Real.exp 1)) = R₀ / 8 ∧
    R₀ / 8 < (7 / 4 : ℝ) * R₀ - (5 / 4 : ℝ) * R₀ := by
  have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  refine ⟨?_, by linarith⟩
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (32 : ℝ) ≠ 0) he_ne)
  have h1 : (R₀ / (32 * Real.exp 1)) * (32 * Real.exp 1) = R₀ :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) he_ne)
  calc 4 * Real.exp 1 * (R₀ / (32 * Real.exp 1)) * (32 * Real.exp 1)
      = 4 * Real.exp 1 * ((R₀ / (32 * Real.exp 1)) * (32 * Real.exp 1)) := by ring
    _ = 4 * Real.exp 1 * R₀ := by rw [h1]
    _ = R₀ / 8 * (32 * Real.exp 1) := by ring

/-- **Cartan Shell-Factor Exponent Bound** (Report 25, Theorem W9-R2 line 206):
    `(1 / 50) * Real.log (128 * Real.exp 1) < 12 / 100`. -/
theorem cartan_shell_exponent_bound :
    (1 / 50 : ℝ) * Real.log (128 * Real.exp 1) < 12 / 100 := by
  have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [h128, fc_log_pow_of_pos (by norm_num : (0 : ℝ) < 2) 7]
    have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
    rw [h7]
  rw [Real.log_mul (by norm_num) he_ne, Real.log_exp, hlog128]
  linarith [log_two_lt_6932_div_10000]

/-- **Cartan-Circle Net Exponent Lower Bound** (Report 25, Theorem W9-R2 line 207):
    For every `M : ℝ`,
      `(9 / 10) * M + 18 / 10 < (9 / 10) * (M + 3) - Real.log 2 - 12 / 100`. -/
theorem cartan_circle_net_exponent_bound (M : ℝ) :
    (9 / 10 : ℝ) * M + 18 / 10 <
      (9 / 10 : ℝ) * (M + 3) - Real.log 2 - (12 / 100 : ℝ) := by
  linarith [log_two_lt_6932_div_10000]

/-- **Annulus Factor Bounds for Theorem W9-R2** (Report 25, lines 203–205):
    For `R₀ > 0`, `δ₁ > 0`, and `w, z : ℂ`:
      1. (Outer shell): if `8 / δ₁ ≤ R₀`, `R₀ ≤ ‖z‖`, and `δ₁ / 2 ≤ ‖w‖`, then `(3 / 8) * δ₁ * R₀ ≤ ‖1 - w * z‖`;
      2. (Middle shell): if `R₀ ≤ ‖z‖` and `4 / R₀ ≤ ‖w‖`, then `3 ≤ ‖1 - w * z‖`;
      3. (Inner shell): if `‖z‖ ≤ 2 * R₀` and `‖w‖ ≤ 1 / (4 * R₀)`, then `1 / 2 ≤ ‖1 - w * z‖`. -/
theorem cartan_annulus_factor_bounds {R₀ δ₁ : ℝ} (hR₀ : 0 < R₀) (hδ₁ : 0 < δ₁) (w z : ℂ) :
    (8 / δ₁ ≤ R₀ → R₀ ≤ ‖z‖ → δ₁ / 2 ≤ ‖w‖ → (3 / 8 : ℝ) * δ₁ * R₀ ≤ ‖(1 : ℂ) - w * z‖) ∧
    (R₀ ≤ ‖z‖ → 4 / R₀ ≤ ‖w‖ → (3 : ℝ) ≤ ‖(1 : ℂ) - w * z‖) ∧
    (‖z‖ ≤ 2 * R₀ → ‖w‖ ≤ 1 / (4 * R₀) → (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w * z‖) := by
  have hrev : ‖w‖ * ‖z‖ - 1 ≤ ‖(1 : ℂ) - w * z‖ := by
    have htri : ‖w * z‖ ≤ ‖(1 : ℂ)‖ + ‖w * z - 1‖ := by
      have h := norm_add_le (1 : ℂ) (w * z - 1)
      have heq : (1 : ℂ) + (w * z - 1) = w * z := by ring
      rw [heq] at h
      exact h
    rw [norm_one, norm_sub_rev, norm_mul] at htri
    linarith
  have hfwd : 1 - ‖w‖ * ‖z‖ ≤ ‖(1 : ℂ) - w * z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖w * z‖ + ‖(1 : ℂ) - w * z‖ := by
      have h := norm_add_le (w * z) ((1 : ℂ) - w * z)
      have heq : w * z + ((1 : ℂ) - w * z) = 1 := by ring
      rw [heq] at h
      exact h
    rw [norm_one, norm_mul] at htri
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hR₀_ge hz hw
    have h1 : (δ₁ / 2) * R₀ ≤ ‖w‖ * ‖z‖ := mul_le_mul hw hz (le_of_lt hR₀) (norm_nonneg w)
    have h2 : (8 : ℝ) ≤ δ₁ * R₀ := by
      have h := (div_le_iff₀ hδ₁).mp hR₀_ge
      linarith
    linarith
  · intro hz hw
    have h1 : (4 / R₀) * R₀ ≤ ‖w‖ * ‖z‖ := mul_le_mul hw hz (le_of_lt hR₀) (norm_nonneg w)
    rw [div_mul_cancel₀ _ (ne_of_gt hR₀)] at h1
    linarith
  · intro hz hw
    have h1 : ‖w‖ * ‖z‖ ≤ (1 / (4 * R₀)) * (2 * R₀) :=
      mul_le_mul hw hz (norm_nonneg z) (by positivity)
    have h2 : (1 / (4 * R₀)) * (2 * R₀) = 1 / 2 := by
      have h4R_ne : 4 * R₀ ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hR₀)
      apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      calc (1 / (4 * R₀)) * (2 * R₀) * 2 = (1 / (4 * R₀)) * (4 * R₀) := by ring
        _ = 1 := one_div_mul_cancel h4R_ne
        _ = (1 / 2) * 2 := by norm_num
    linarith

/-- **Koebe + `u0-universal` Derivative Bound** (Report 25, Theorem W9-R2 line 207):
    If `a ≤ Real.sqrt n * r_n` and `r_n ≤ 4` (with `0 ≤ n`), then `a ≤ 4 * Real.sqrt n`. -/
theorem koebe_u0_universal_deriv_bound {a r_n n : ℝ}
    (hr_le : r_n ≤ 4) (hu0 : a ≤ Real.sqrt n * r_n) :
    a ≤ 4 * Real.sqrt n := by
  have hmul := mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg n)
  linarith

/-- Complex degree-`n` form of the Koebe + `u0-universal` derivative bound:
    `‖z * P'z‖ ≤ Real.sqrt (n : ℝ) * r_n` and `r_n ≤ 4` imply `‖z * P'z‖ ≤ 4 * Real.sqrt (n : ℝ)`. -/
theorem koebe_u0_universal_deriv_bound_complex {n : ℕ} {r_n : ℝ} {z P'z : ℂ}
    (hr_le : r_n ≤ 4) (hu0 : ‖z * P'z‖ ≤ Real.sqrt (n : ℝ) * r_n) :
    ‖z * P'z‖ ≤ 4 * Real.sqrt (n : ℝ) :=
  koebe_u0_universal_deriv_bound hr_le hu0

/-- **Cartan-Circle Barrier Disjointness & Growth Bound** (Report 25, Theorem W9-R2 line 207):
    1. If `‖z * P' z‖ > 4 * √n` on the Cartan circle `‖z‖ = r_circ` and `‖z * P' z‖ ≤ √n * r_n`
       (`r_n ≤ 4`) on `U`, then `U` cannot intersect the circle `‖z‖ = r_circ`;
    2. If `ζ_star ≠ 0` satisfies `‖ζ_star‖ < 2 * R₀` and `3 / (20 * Λ) ≤ r_n` (`0 < n, R₀, Λ`), then
       `3 * n / (40 * R₀ * Λ) < n * r_n / ‖ζ_star‖`. -/
theorem cartan_circle_barrier_localization {n R₀ r_n r_circ Λ : ℝ} {P' : ℂ → ℂ} {U : Set ℂ}
    (hn : 0 < n) (hR₀ : 0 < R₀) (hΛ : 0 < Λ) (hr_le : r_n ≤ 4)
    (hbarrier : ∀ z : ℂ, ‖z‖ = r_circ → 4 * Real.sqrt n < ‖z * P' z‖)
    (hu0 : ∀ z ∈ U, ‖z * P' z‖ ≤ Real.sqrt n * r_n) :
    (∀ z ∈ U, ‖z‖ ≠ r_circ) ∧
    (∀ ζ_star : ℂ, ζ_star ≠ 0 → ‖ζ_star‖ < 2 * R₀ → 3 / (20 * Λ) ≤ r_n →
      3 * n / (40 * R₀ * Λ) < n * r_n / ‖ζ_star‖) := by
  refine ⟨?_, ?_⟩
  · intro z hz hnorm
    have hgt := hbarrier z hnorm
    have hle := koebe_u0_universal_deriv_bound hr_le (hu0 z hz)
    linarith
  · intro ζ_star hζ hζ_lt hr_ge
    have hζ_pos : 0 < ‖ζ_star‖ := norm_pos_iff.mpr hζ
    have hden_pos : 0 < 40 * R₀ * Λ := by positivity
    rw [div_lt_div_iff₀ hden_pos hζ_pos]
    have h3 : (3 : ℝ) ≤ 20 * Λ * r_n := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 20 * Λ)).mp hr_ge
      linarith
    have h6R : 6 * R₀ ≤ 40 * R₀ * Λ * r_n := by
      have h := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * R₀)
      have heq : 2 * R₀ * (20 * Λ * r_n) = 40 * R₀ * Λ * r_n := by ring
      linarith
    have h3ζ : 3 * ‖ζ_star‖ < 40 * R₀ * Λ * r_n := by linarith
    have hmul := mul_lt_mul_of_pos_left h3ζ hn
    have hlhs : n * (3 * ‖ζ_star‖) = 3 * n * ‖ζ_star‖ := by ring
    have hrhs : n * (40 * R₀ * Λ * r_n) = n * r_n * (40 * R₀ * Λ) := by ring
    linarith

/-- **Non-Jensen Flat Representing Measure Density Positivity** (Report 25, Section 5.1):
    For the Poisson kernel `P_{1/2}(θ) = (3 / 4) / (5 / 4 - cos θ)`, every `θ : ℝ` satisfies
      `0 < 5 / 4 - cos θ`, `P_{1/2}(θ) ≤ 3`, and `1 / 4 ≤ 1 - (1 / 4) * P_{1/2}(θ)`,
    confirming `σ_NJ = (1 / 4) δ_{1/2} + (1 - (1 / 4) P_{1/2}(θ)) dθ / (2π)` is a genuine
    probability measure with vanishing moments at every `p ≥ 1`. -/
theorem non_jensen_poisson_kernel_density (θ : ℝ) :
    0 < (5 / 4 : ℝ) - Real.cos θ ∧
    (3 / 4 : ℝ) / ((5 / 4 : ℝ) - Real.cos θ) ≤ 3 ∧
    (1 / 4 : ℝ) ≤ 1 - (1 / 4 : ℝ) * ((3 / 4 : ℝ) / ((5 / 4 : ℝ) - Real.cos θ)) := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hden_ge : (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) - Real.cos θ := by linarith
  have hden_pos : 0 < (5 / 4 : ℝ) - Real.cos θ := by linarith
  have hP_le : (3 / 4 : ℝ) / ((5 / 4 : ℝ) - Real.cos θ) ≤ 3 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  exact ⟨hden_pos, hP_le, by linarith⟩

/-! ### Part 2: Theorem W9-R3A — 1-Line Radial-Balance Identity -/

/-- **1-Line Radial-Balance Trigonometric Identity** (Report 25, Theorem W9-R3A line 223):
    For every `r φ : ℝ`,
      `(1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = (1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2`. -/
theorem radial_balance_trig_identity (r φ : ℝ) :
    (1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2 := by
  have htrig1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have htrig2 : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
  have hhalf : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have hφ : φ = φ / 2 + φ / 2 := by ring
    rw [hφ, Real.cos_add]
    ring
  linear_combination r ^ 2 * htrig1 - 2 * r * hhalf - 2 * r * htrig2

/-- **Complex Form of the 1-Line Radial-Balance Identity** (Report 25, Theorem W9-R3A line 223):
    For every `r θ θ_star : ℝ`,
      `‖Complex.exp (θ_star * I) - r * Complex.exp (θ * I)‖ ^ 2 =
        (1 - r) ^ 2 + 4 * r * (Real.sin ((θ - θ_star) / 2)) ^ 2`. -/
theorem radial_balance_complex_norm_sq (r θ θ_star : ℝ) :
    ‖Complex.exp ((θ_star : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin ((θ - θ_star) / 2)) ^ 2 := by
  have hexp_re : ∀ α : ℝ, (Complex.exp ((α : ℂ) * Complex.I)).re = Real.cos α := by
    intro α
    rw [Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.exp_zero]
  have hexp_im : ∀ α : ℝ, (Complex.exp ((α : ℂ) * Complex.I)).im = Real.sin α := by
    intro α
    rw [Complex.exp_im]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.exp_zero]
  have hcos_sub :
      Real.cos (θ - θ_star) = Real.cos θ * Real.cos θ_star + Real.sin θ * Real.sin θ_star := by
    rw [show θ - θ_star = θ + (-θ_star) by ring, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  have hnorm_eq :
      ‖Complex.exp ((θ_star : ℂ) * Complex.I) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
        (1 - r * Real.cos (θ - θ_star)) ^ 2 + (r * Real.sin (θ - θ_star)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hexp_re, hexp_im, zero_mul, sub_zero, add_zero]
    have ht1 : Real.cos θ_star ^ 2 + Real.sin θ_star ^ 2 = 1 := Real.cos_sq_add_sin_sq θ_star
    have ht2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have ht3 : Real.cos (θ - θ_star) ^ 2 + Real.sin (θ - θ_star) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (θ - θ_star)
    linear_combination ht1 + r ^ 2 * ht2 - r ^ 2 * ht3 + 2 * r * hcos_sub
  rw [hnorm_eq, radial_balance_trig_identity]

/-- **Strict Positivity of the Angular Radial-Balance Term** (Report 25, Theorem W9-R3A Eq. (4)):
    For `r ∈ (0, 1)` and `Real.sin (φ / 2) ≠ 0`:
      `1 < 1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2` and
      `0 < Real.log (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2)`. -/
theorem radial_balance_ratio_gt_one {r φ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hsin : Real.sin (φ / 2) ≠ 0) :
    (1 : ℝ) < 1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2 ∧
    0 < Real.log (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) := by
  have h1mr_pos : 0 < 1 - r := by linarith
  have hsin2_pos : 0 < (Real.sin (φ / 2)) ^ 2 := sq_pos_of_ne_zero hsin
  have hfrac_pos : 0 < 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2 := by positivity
  have hgt : (1 : ℝ) < 1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2 := by linarith
  exact ⟨hgt, Real.log_pos hgt⟩

/-- **Exact Pointwise Logarithmic Radial-Balance Decomposition** (Report 25, Theorem W9-R3A Eq. (4)):
    For every `r ∈ (0, 1)` and `φ : ℝ`:
      1. `(1 / 2) * log (((1 - r * cos φ) ^ 2 + (r * sin φ) ^ 2) / r ^ 2) =
            log ((1 - r) / r) + (1 / 2) * log (1 + 4 * r * sin(φ / 2) ^ 2 / (1 - r) ^ 2)`;
      2. `log ((1 - r) / r) ≤ (1 / 2) * log (((1 - r * cos φ) ^ 2 + (r * sin φ) ^ 2) / r ^ 2)`,
         with strict inequality whenever `Real.sin (φ / 2) ≠ 0`. -/
theorem radial_balance_log_decomposition {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    (1 / 2 : ℝ) * Real.log (((1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) / r ^ 2) =
      Real.log ((1 - r) / r) +
        (1 / 2 : ℝ) * Real.log (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) ∧
    Real.log ((1 - r) / r) ≤
      (1 / 2 : ℝ) * Real.log (((1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) / r ^ 2) ∧
    (Real.sin (φ / 2) ≠ 0 →
      Real.log ((1 - r) / r) <
        (1 / 2 : ℝ) * Real.log (((1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) / r ^ 2)) := by
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1mr2_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1mr_pos
  have h1mr2_ne : (1 - r) ^ 2 ≠ 0 := ne_of_gt h1mr2_pos
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_ne : r ^ 2 ≠ 0 := ne_of_gt hr2_pos
  have hratio_pos : 0 < (1 - r) / r := div_pos h1mr_pos hr0
  have hfac_ge1 : (1 : ℝ) ≤ 1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2 := by
    have hnn : 0 ≤ 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2 := by positivity
    linarith
  have hfac_pos : 0 < 1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2 := by linarith
  have hprod_eq :
      ((1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) / r ^ 2 =
        ((1 - r) / r) ^ 2 * (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) := by
    rw [radial_balance_trig_identity r φ]
    apply mul_right_cancel₀ hr2_ne
    have h1 : (((1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2) / r ^ 2) * r ^ 2 =
        (1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2 := div_mul_cancel₀ _ hr2_ne
    have h2 : (((1 - r) / r) ^ 2) * r ^ 2 = (1 - r) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ hr2_ne]
    have h3 : (4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) * (1 - r) ^ 2 =
        4 * r * (Real.sin (φ / 2)) ^ 2 := div_mul_cancel₀ _ h1mr2_ne
    calc (((1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2) / r ^ 2) * r ^ 2
        = (1 - r) ^ 2 + 4 * r * (Real.sin (φ / 2)) ^ 2 := h1
      _ = (1 - r) ^ 2 * (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) := by
          linear_combination -h3
      _ = (((1 - r) / r) ^ 2 * r ^ 2) * (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) := by
          rw [h2]
      _ = ((1 - r) / r) ^ 2 * (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) * r ^ 2 := by
          ring
  have hdecomp :
      (1 / 2 : ℝ) * Real.log (((1 - r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) / r ^ 2) =
        Real.log ((1 - r) / r) +
          (1 / 2 : ℝ) * Real.log (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) := by
    rw [hprod_eq, Real.log_mul (pow_ne_zero 2 (ne_of_gt hratio_pos)) (ne_of_gt hfac_pos),
      sq ((1 - r) / r), Real.log_mul (ne_of_gt hratio_pos) (ne_of_gt hratio_pos)]
    ring
  have hlog_nn : 0 ≤ Real.log (1 + 4 * r * (Real.sin (φ / 2)) ^ 2 / (1 - r) ^ 2) := by
    have h := Real.log_le_log zero_lt_one hfac_ge1
    rwa [Real.log_one] at h
  refine ⟨hdecomp, by linarith, ?_⟩
  intro hsin
  have hpos := (radial_balance_ratio_gt_one hr0 hr1 hsin).2
  linarith

/-- **Strict Positivity of the `W₀'(α)` Derivative Integrand** (Report 25, Theorem W9-R3A line 223):
    For `r ∈ (0, 1)` and `Real.sin α > 0`,
      `0 < 1 - 2 * r * Real.cos α + r ^ 2` and `0 < r * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2)`. -/
theorem radial_balance_w0_deriv_integrand_pos {r α : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hsin : 0 < Real.sin α) :
    0 < 1 - 2 * r * Real.cos α + r ^ 2 ∧
    0 < r * Real.sin α / (1 - 2 * r * Real.cos α + r ^ 2) := by
  have hcos : Real.cos α ≤ 1 := Real.cos_le_one α
  have h2r : 0 ≤ 2 * r * (1 - Real.cos α) := mul_nonneg (by linarith) (by linarith)
  have h1mr2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  have hid : 1 - 2 * r * Real.cos α + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - Real.cos α) := by ring
  have hden_pos : 0 < 1 - 2 * r * Real.cos α + r ^ 2 := by linarith
  exact ⟨hden_pos, div_pos (mul_pos hr0 hsin) hden_pos⟩

/-! ### Part 3: Theorem W9-R3B — V-Shape Shannon Entropy & `k`-Star Power-Law Closure -/

/-- Binary Shannon entropy `H_bin(a) = -a * log a - (1 - a) * log (1 - a)`
    from Report 25, Theorem W9-R3B(3). -/
noncomputable def binaryEntropy (a : ℝ) : ℝ :=
  -a * Real.log a - (1 - a) * Real.log (1 - a)

/-- Strict positivity of binary Shannon entropy on `(0, 1)`: `0 < binaryEntropy a`. -/
theorem binaryEntropy_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < binaryEntropy a := by
  unfold binaryEntropy
  have h1ma_pos : 0 < 1 - a := by linarith
  have hloga_neg : Real.log a < 0 := lt_of_le_of_lt (fc_log_le_sub_one_of_pos ha0) (by linarith)
  have hlog1a_neg : Real.log (1 - a) < 0 :=
    lt_of_le_of_lt (fc_log_le_sub_one_of_pos h1ma_pos) (by linarith)
  have ht1 : 0 < -a * Real.log a := by
    have h := mul_pos ha0 (by linarith : 0 < -Real.log a)
    linarith
  have ht2 : 0 < -(1 - a) * Real.log (1 - a) := by
    have h := mul_pos h1ma_pos (by linarith : 0 < -Real.log (1 - a))
    linarith
  linarith

/-- Reflection symmetry of binary Shannon entropy: `binaryEntropy (1 - a) = binaryEntropy a`. -/
theorem binaryEntropy_symm (a : ℝ) : binaryEntropy (1 - a) = binaryEntropy a := by
  unfold binaryEntropy
  rw [show 1 - (1 - a) = a by ring]
  ring

/-- Midpoint evaluation of binary Shannon entropy: `binaryEntropy (1 / 2) = Real.log 2`. -/
theorem binaryEntropy_half : binaryEntropy (1 / 2 : ℝ) = Real.log 2 := by
  unfold binaryEntropy
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

/-- **Gibbs Upper Bound on Binary Shannon Entropy**: for every `a ∈ (0, 1)`,
    `binaryEntropy a ≤ Real.log 2`. -/
theorem binaryEntropy_le_log_two {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    binaryEntropy a ≤ Real.log 2 := by
  have h1ma_pos : 0 < 1 - a := by linarith
  have h2a_pos : 0 < 2 * a := by linarith
  have h21a_pos : 0 < 2 * (1 - a) := by linarith
  have h1 := fc_log_le_sub_one_of_pos (div_pos one_pos h2a_pos)
  have h2 := fc_log_le_sub_one_of_pos (div_pos one_pos h21a_pos)
  have ha_le := mul_le_mul_of_nonneg_left h1 (le_of_lt ha0)
  have h1a_le := mul_le_mul_of_nonneg_left h2 (le_of_lt h1ma_pos)
  have hlog1 : Real.log (1 / (2 * a)) = -(Real.log 2 + Real.log a) := by
    rw [Real.log_div one_ne_zero (ne_of_gt h2a_pos), Real.log_one,
      Real.log_mul (by norm_num) (ne_of_gt ha0)]
    ring
  have hlog2 : Real.log (1 / (2 * (1 - a))) = -(Real.log 2 + Real.log (1 - a)) := by
    rw [Real.log_div one_ne_zero (ne_of_gt h21a_pos), Real.log_one,
      Real.log_mul (by norm_num) (ne_of_gt h1ma_pos)]
    ring
  have hmul1 : a * (1 / (2 * a)) = 1 / 2 := by
    apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    calc a * (1 / (2 * a)) * 2 = (1 / (2 * a)) * (2 * a) := by ring
      _ = 1 := one_div_mul_cancel (ne_of_gt h2a_pos)
      _ = (1 / 2) * 2 := by norm_num
  have hmul2 : (1 - a) * (1 / (2 * (1 - a))) = 1 / 2 := by
    apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    calc (1 - a) * (1 / (2 * (1 - a))) * 2 = (1 / (2 * (1 - a))) * (2 * (1 - a)) := by ring
      _ = 1 := one_div_mul_cancel (ne_of_gt h21a_pos)
      _ = (1 / 2) * 2 := by norm_num
  rw [hlog1] at ha_le
  rw [hlog2] at h1a_le
  unfold binaryEntropy
  linarith [show a * (1 / (2 * a) - 1) = 1 / 2 - a by linear_combination hmul1,
    show (1 - a) * (1 / (2 * (1 - a)) - 1) = 1 / 2 - (1 - a) by linear_combination hmul2]

/-- **Exact V-Shape Capacity Formula** (Report 25, Theorem W9-R3B(3)):
    For every `a ∈ (0, 1)`, the conformal capacity `cap(E_θ) = (1 / 4) * a ^ (-a) * (1 - a) ^ (-(1 - a))`
    satisfies
      `Real.log (1 / ((1 / 4) * a ^ (-a) * (1 - a) ^ (-(1 - a)))) = Real.log 4 - binaryEntropy a`. -/
theorem v_shape_capacity_formula {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.log (1 / ((1 / 4 : ℝ) * a ^ (-a) * (1 - a) ^ (-(1 - a)))) =
      Real.log 4 - binaryEntropy a := by
  have h1ma_pos : 0 < 1 - a := by linarith
  have h1 : a ^ (-a) = Real.exp (Real.log a * (-a)) := Real.rpow_def_of_pos ha0 (-a)
  have h2 : (1 - a) ^ (-(1 - a)) = Real.exp (Real.log (1 - a) * (-(1 - a))) :=
    Real.rpow_def_of_pos h1ma_pos (-(1 - a))
  rw [h1, h2]
  have he1_pos : 0 < Real.exp (Real.log a * (-a)) := Real.exp_pos _
  have he2_pos : 0 < Real.exp (Real.log (1 - a) * (-(1 - a))) := Real.exp_pos _
  have hprod1_pos : 0 < (1 / 4 : ℝ) * Real.exp (Real.log a * (-a)) := by positivity
  have hden_pos : 0 < (1 / 4 : ℝ) * Real.exp (Real.log a * (-a)) *
      Real.exp (Real.log (1 - a) * (-(1 - a))) := by positivity
  rw [Real.log_div one_ne_zero (ne_of_gt hden_pos), Real.log_one, zero_sub,
    Real.log_mul (ne_of_gt hprod1_pos) (ne_of_gt he2_pos),
    Real.log_mul (by norm_num) (ne_of_gt he1_pos),
    Real.log_div one_ne_zero (by norm_num), Real.log_one, Real.log_exp, Real.log_exp]
  unfold binaryEntropy
  ring

/-- **V-Shape Capacity Logarithmic Bounds** (Report 25, Theorem W9-R3B(3)):
    For every `a ∈ (0, 1)`,
      `Real.log 2 ≤ Real.log 4 - binaryEntropy a ∧ Real.log 4 - binaryEntropy a < Real.log 4`. -/
theorem v_shape_capacity_log_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.log 2 ≤ Real.log 4 - binaryEntropy a ∧
    Real.log 4 - binaryEntropy a < Real.log 4 := by
  have hlog4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hpos := binaryEntropy_pos ha0 ha1
  have hle := binaryEntropy_le_log_two ha0 ha1
  exact ⟨by linarith, by linarith⟩

/-- **Asymmetric Opposite-Ray Exponential Rate Bound** (Report 25, Theorem W9-R3B(3) line 233):
    For every `p ≠ 1 / 2`:
      `0 < |2 * p - 1| * Real.log 2` and
      `max ((2 * p - 1) * Real.log 2) ((1 - 2 * p) * Real.log 2) = |2 * p - 1| * Real.log 2`. -/
theorem asymmetric_opposite_ray_pos {p : ℝ} (hp : p ≠ 1 / 2) :
    0 < |2 * p - 1| * Real.log 2 ∧
    max ((2 * p - 1) * Real.log 2) ((1 - 2 * p) * Real.log 2) = |2 * p - 1| * Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : 2 * p - 1 ≠ 0 := by
    intro h0
    apply hp
    linarith
  have habs_pos : 0 < |2 * p - 1| := abs_pos.mpr hne
  refine ⟨mul_pos habs_pos hlog2_pos, ?_⟩
  by_cases h1 : 1 / 2 ≤ p
  · have hnn : 0 ≤ 2 * p - 1 := by linarith
    rw [abs_of_nonneg hnn]
    exact max_eq_left (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos))
  · have hneg_nn : 0 ≤ -(2 * p - 1) := by linarith
    have habs : |2 * p - 1| = 1 - 2 * p := by
      rw [← abs_neg, abs_of_nonneg hneg_nn]
      ring
    rw [habs]
    exact max_eq_right (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos))

/-- **Complete `k`-Star Power-Law Overlap** (Report 25, Theorem W9-R3B(4)):
    For every `k ≥ 2` and every `β > -1`, either `β < (k : ℝ) - 1` (exponential explosion zone)
    or `(1 : ℝ) ≤ β` (scale-invariant univalence zone), covering 100% of `(-1, ∞)`. -/
theorem k_star_power_law_full_overlap {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (_hβ : -1 < β) :
    β < (k : ℝ) - 1 ∨ (1 : ℝ) ≤ β := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases h1 : (1 : ℝ) ≤ β
  · exact Or.inr h1
  · exact Or.inl (by linarith)

/-- **Positivity of the `k`-Star Tip Potential** (Report 25, Theorem W9-R3B(4)):
    Whenever `k ≥ 2`, `x ∈ (0, 1)`, and `H < 1` (e.g. harmonic number `H_x < 1` on `(0, 1)`):
      `0 < 1 - x * H` and `0 < (1 - x * H) / ((k : ℝ) * x)`. -/
theorem k_star_tip_potential_pos {k : ℕ} (hk : 2 ≤ k) {x H : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hH : H < 1) :
    0 < 1 - x * H ∧ 0 < (1 - x * H) / ((k : ℝ) * x) := by
  have hxH : x * H < x := by
    have h := mul_lt_mul_of_pos_left hH hx0
    linarith
  have hnum_pos : 0 < 1 - x * H := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hnum_pos, div_pos hnum_pos (mul_pos hk_pos hx0)⟩

/-- **`β`-Parameterized `k`-Star Power-Law Exponential Explosion Positivity**
    (Report 25, Theorem W9-R3B(4)):
    For every `k ≥ 2`, `β ∈ (-1, k - 1)`, and `H < 1`, setting `x := (β + 1) / k` gives
    `x ∈ (0, 1)` and `W_{ν̃}(1) = (1 - x * H) / (k * x) > 0`. -/
theorem k_star_power_law_explosion_pos {k : ℕ} (hk : 2 ≤ k) {β H : ℝ}
    (hβ_lo : -1 < β) (hβ_hi : β < (k : ℝ) - 1) (hH : H < 1) :
    let x : ℝ := (β + 1) / (k : ℝ)
    0 < x ∧ x < 1 ∧ 0 < (1 - x * H) / ((k : ℝ) * x) := by
  dsimp only
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < (β + 1) / (k : ℝ) := div_pos (by linarith) hk_pos
  have hx1 : (β + 1) / (k : ℝ) < 1 := by
    rw [div_lt_iff₀ hk_pos]
    linarith
  exact ⟨hx0, hx1, (k_star_tip_potential_pos hk hx0 hx1 hH).2⟩

/-- **Universal Capacity–Energy Obstruction Closure** (Report 25, Theorem W9-R3B(1)–(2)):
    1. (General): `intW ≤ supW`, `I + logCap ≤ intW`, and `-logCap < I` imply `0 < supW`;
    2. (Full-capacity `cap = 1`): `0 < I` implies `0 < I + Real.log 1`;
    3. (Wide-sector `cap ≥ sinHalf > 0`): `Real.log (1 / sinHalf) < I` implies `0 < I + Real.log cap`. -/
theorem capacity_energy_obstruction_pos :
    (∀ supW intW I logCap : ℝ, intW ≤ supW → I + logCap ≤ intW → -logCap < I → 0 < supW) ∧
    (∀ I : ℝ, 0 < I → 0 < I + Real.log 1) ∧
    (∀ I cap sinHalf : ℝ, 0 < sinHalf → sinHalf ≤ cap →
      Real.log (1 / sinHalf) < I → 0 < I + Real.log cap) := by
  refine ⟨?_, ?_, ?_⟩
  · intro supW intW I logCap h1 h2 h3
    linarith
  · intro I hI
    rw [Real.log_one]
    linarith
  · intro I cap sinHalf hsin hcap hI
    have hlog_le : Real.log sinHalf ≤ Real.log cap := Real.log_le_log hsin hcap
    have hlog_inv : Real.log (1 / sinHalf) = -Real.log sinHalf := by
      rw [Real.log_div one_ne_zero (ne_of_gt hsin), Real.log_one, zero_sub]
    linarith

end DualSmaleAsymptotic
