/-
  DualSmaleAsymptotic/ACFAlgebra.lean

  Core algebraic and analytic monotonicity steps for Section 5 (Lock 1 — 2D Alt–Caffarelli–
  Friedman Monotonicity & Maria-Split Lower Semicontinuity) and Section 6 (All-K Speiser
  2D ACF Strict Contraction):
    1. Exact Harmonic–Arithmetic Mean & Dead-Zone Strictness Step (Lemma 5.3 & Theorem 1.6(1)):
         for `r > 0`, `ℓ₁ > 0`, `ℓ₂ > 0`, `0 ≤ δ₀`, `ℓ₁ + ℓ₂ ≤ 2π - δ₀`:
           `(2π / r) * (1 / ℓ₁ + 1 / ℓ₂) - 4 / r ≥ 4 * δ₀ / (r * (2π - δ₀)) ≥ 0`
         (and strictly `> 0` whenever `δ₀ > 0`).
    2. Exact Wirtinger + AM–GM pointwise weighting step in Lemma 5.3 Step 3.
    3. Exact dead-zone logarithmic integral lower bound and strict contraction `|B(0)| > 1`.
    4. Exact Maria-Split Triangle Inequality (Lemma 5.2):
         if `u*` minimizes distance to `u` in `S₁`, then `∀ w ∈ S₁, ‖u* - w‖ ≤ 2 * ‖u - w‖`,
       and the resulting logarithmic kernel bound `log(1 / ‖u - w‖) ≤ log(1 / ‖u* - w‖) + log 2`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: 2D ACF Harmonic–Arithmetic Mean & Dead-Zone Strictness -/

/-- Exact Harmonic–Arithmetic Mean inequality in 2 variables:
    for `ℓ₁ > 0` and `ℓ₂ > 0`, `4 / (ℓ₁ + ℓ₂) ≤ 1 / ℓ₁ + 1 / ℓ₂`. -/
theorem harmonic_arith_mean_two {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    4 / (ℓ₁ + ℓ₂) ≤ 1 / ℓ₁ + 1 / ℓ₂ := by
  have hsum : 0 < ℓ₁ + ℓ₂ := add_pos h₁ h₂
  have hid : 1 / ℓ₁ + 1 / ℓ₂ - 4 / (ℓ₁ + ℓ₂) =
      (ℓ₁ - ℓ₂) ^ 2 / (ℓ₁ * ℓ₂ * (ℓ₁ + ℓ₂)) := by
    field_simp [ne_of_gt h₁, ne_of_gt h₂, ne_of_gt hsum]
    ring
  have hnn : 0 ≤ (ℓ₁ - ℓ₂) ^ 2 / (ℓ₁ * ℓ₂ * (ℓ₁ + ℓ₂)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- **Exact Harmonic–Arithmetic Mean + Dead-Zone Strictness Step** of 2D ACF Monotonicity
    (Lemma 5.3 Step 3 & Theorem 1.6(1)):
    For `r > 0`, `ℓ₁ > 0`, `ℓ₂ > 0`, `δ₀ ≥ 0`, and `ℓ₁ + ℓ₂ ≤ 2π - δ₀`:
      `(2π / r) * (1 / ℓ₁ + 1 / ℓ₂) - 4 / r ≥ 4 * δ₀ / (r * (2π - δ₀)) ≥ 0`. -/
theorem acf_dead_zone_step {r ℓ₁ ℓ₂ δ₀ : ℝ}
    (hr : 0 < r) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hδ₀ : 0 ≤ δ₀)
    (hsum_le : ℓ₁ + ℓ₂ ≤ 2 * Real.pi - δ₀) :
    4 * δ₀ / (r * (2 * Real.pi - δ₀)) ≤ (2 * Real.pi / r) * (1 / ℓ₁ + 1 / ℓ₂) - 4 / r ∧
    0 ≤ 4 * δ₀ / (r * (2 * Real.pi - δ₀)) := by
  set s : ℝ := ℓ₁ + ℓ₂
  have hs_pos : 0 < s := add_pos h₁ h₂
  have h2pi_sub_pos : 0 < 2 * Real.pi - δ₀ := lt_of_lt_of_le hs_pos hsum_le
  have hham : 4 / s ≤ 1 / ℓ₁ + 1 / ℓ₂ := harmonic_arith_mean_two h₁ h₂
  have h2pir_pos : 0 < 2 * Real.pi / r := div_pos (by linarith [Real.pi_pos]) hr
  have hstep1 : (2 * Real.pi / r) * (4 / s) - 4 / r ≤
      (2 * Real.pi / r) * (1 / ℓ₁ + 1 / ℓ₂) - 4 / r := by
    have := mul_le_mul_of_nonneg_left hham (le_of_lt h2pir_pos)
    linarith
  have hid : (2 * Real.pi / r) * (4 / s) - 4 / r = 4 * (2 * Real.pi - s) / (r * s) := by
    field_simp [ne_of_gt hr, ne_of_gt hs_pos]
    ring
  have hstep2 : 4 * δ₀ / (r * s) ≤ 4 * (2 * Real.pi - s) / (r * s) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hstep3 : 4 * δ₀ / (r * (2 * Real.pi - δ₀)) ≤ 4 * δ₀ / (r * s) := by
    rw [div_le_div_iff₀ (mul_pos hr h2pi_sub_pos) (mul_pos hr hs_pos)]
    have hmul : r * s ≤ r * (2 * Real.pi - δ₀) :=
      mul_le_mul_of_nonneg_left hsum_le (le_of_lt hr)
    exact mul_le_mul_of_nonneg_left hmul (by linarith)
  refine ⟨by linarith, div_nonneg (by linarith) (le_of_lt (mul_pos hr h2pi_sub_pos))⟩

/-- Strict positivity when a dead zone of angular length `δ₀ > 0` is present (Theorem 1.6(1)). -/
theorem acf_dead_zone_strict {r ℓ₁ ℓ₂ δ₀ : ℝ}
    (hr : 0 < r) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hδ₀ : 0 < δ₀)
    (hsum_le : ℓ₁ + ℓ₂ ≤ 2 * Real.pi - δ₀) :
    0 < 4 * δ₀ / (r * (2 * Real.pi - δ₀)) ∧
    4 * δ₀ / (r * (2 * Real.pi - δ₀)) ≤ (2 * Real.pi / r) * (1 / ℓ₁ + 1 / ℓ₂) - 4 / r := by
  have hmain := acf_dead_zone_step hr h₁ h₂ (le_of_lt hδ₀) hsum_le
  have h2pi_sub_pos : 0 < 2 * Real.pi - δ₀ := lt_of_lt_of_le (add_pos h₁ h₂) hsum_le
  exact ⟨div_pos (by linarith) (mul_pos hr h2pi_sub_pos), hmain.1⟩

/-- Nonnegativity of the 2D ACF log-derivative lower bound (`δ₀ = 0`, Lemma 5.3 Step 3). -/
theorem acf_log_deriv_nonneg {r ℓ₁ ℓ₂ : ℝ}
    (hr : 0 < r) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hsum_le : ℓ₁ + ℓ₂ ≤ 2 * Real.pi) :
    0 ≤ (2 * Real.pi / r) * (1 / ℓ₁ + 1 / ℓ₂) - 4 / r := by
  have h := acf_dead_zone_step hr h₁ h₂ le_rfl (by linarith)
  linarith [h.1, h.2]

/-- Exact Wirtinger + AM–GM pointwise inequality used in Lemma 5.3 Step 3:
    for `r > 0`, `ℓ > 0`, and any real `h, hr_val`:
      `h * hr_val * r ≤ (r * ℓ / (2π)) * (hr_val ^ 2 + (π / (r * ℓ)) ^ 2 * h ^ 2) * r`. -/
theorem acf_wirtinger_amgm_pointwise {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (h hr_val : ℝ) :
    h * hr_val * r ≤
      (r * ℓ / (2 * Real.pi)) * (hr_val ^ 2 + (Real.pi / (r * ℓ)) ^ 2 * h ^ 2) * r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrℓ : 0 < r * ℓ := mul_pos hr hℓ
  have hdiff :
      (r * ℓ / (2 * Real.pi)) * (hr_val ^ 2 + (Real.pi / (r * ℓ)) ^ 2 * h ^ 2) * r -
        h * hr_val * r =
      (r ^ 2 * ℓ / (2 * Real.pi)) * (hr_val - (Real.pi / (r * ℓ)) * h) ^ 2 := by
    field_simp [ne_of_gt hr, ne_of_gt hℓ, ne_of_gt hpi]
    ring
  have hnn : 0 ≤ (r ^ 2 * ℓ / (2 * Real.pi)) * (hr_val - (Real.pi / (r * ℓ)) * h) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Exact integrated dead-zone strictness bound (Theorem 1.6(1)):
    for `0 < r₁ < r₂` and `0 < δ₀ < 2π`,
      `∫ r in r₁..r₂, 4 * δ₀ / (r * (2π - δ₀)) = (4 * δ₀ / (2π - δ₀)) * log (r₂ / r₁) > 0`. -/
theorem acf_dead_zone_integral_pos {r₁ r₂ δ₀ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hδ₀ : 0 < δ₀) (hδ_lt : δ₀ < 2 * Real.pi) :
    ∫ r in r₁..r₂, 4 * δ₀ / (r * (2 * Real.pi - δ₀)) =
      (4 * δ₀ / (2 * Real.pi - δ₀)) * Real.log (r₂ / r₁) ∧
    0 < ∫ r in r₁..r₂, 4 * δ₀ / (r * (2 * Real.pi - δ₀)) := by
  set c : ℝ := 4 * δ₀ / (2 * Real.pi - δ₀)
  have hden_pos : 0 < 2 * Real.pi - δ₀ := by linarith
  have hc_pos : 0 < c := div_pos (by linarith) hden_pos
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have huicc : ∀ r ∈ Set.uIcc r₁ r₂, 0 < r := by
    intro r hr
    rw [Set.uIcc_of_le (le_of_lt hr₁₂)] at hr
    linarith [hr.1]
  have hderiv : ∀ r ∈ Set.uIcc r₁ r₂,
      HasDerivAt (fun x : ℝ => c * Real.log x) (4 * δ₀ / (r * (2 * Real.pi - δ₀))) r := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt (huicc r hr)
    convert (Real.hasDerivAt_log hr_ne).const_mul c using 1
    dsimp only [c]
    field_simp [hr_ne, ne_of_gt hden_pos]
    ring
  have hcont : ContinuousOn (fun r : ℝ => 4 * δ₀ / (r * (2 * Real.pi - δ₀))) (Set.uIcc r₁ r₂) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.mul continuousOn_const
    · intro r hr
      exact mul_ne_zero (ne_of_gt (huicc r hr)) (ne_of_gt hden_pos)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hval : c * Real.log r₂ - c * Real.log r₁ = c * Real.log (r₂ / r₁) := by
    rw [← mul_sub, ← Real.log_div (ne_of_gt hr₂) (ne_of_gt hr₁)]
  have hint_eq : ∫ r in r₁..r₂, 4 * δ₀ / (r * (2 * Real.pi - δ₀)) = c * Real.log (r₂ / r₁) := by
    rw [hftc, hval]
  refine ⟨hint_eq, ?_⟩
  rw [hint_eq]
  exact mul_pos hc_pos (Real.log_pos ((one_lt_div hr₁).mpr hr₁₂))

/-- Strict contraction deduction from `Φ(0^+) < Φ(+∞)` (Theorem 1.6(1)):
    if `0 < b` and `(π^2 / 4) * b ^ (-4 : ℤ) < π^2 / 4`, then `1 < b`. -/
theorem acf_strict_contraction_of_phi_lt {b : ℝ} (hb : 0 < b)
    (hphi : (Real.pi ^ 2 / 4) * b ^ (-4 : ℤ) < Real.pi ^ 2 / 4) :
    1 < b := by
  have hpi4 : 0 < Real.pi ^ 2 / 4 := by have := Real.pi_pos; positivity
  have hlt1 : b ^ (-4 : ℤ) < 1 := by nlinarith
  rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast] at hlt1
  have hb4_pos : 0 < b ^ 4 := pow_pos hb 4
  have h1_lt : 1 < b ^ 4 := by
    have hmul := mul_lt_mul_of_pos_right hlt1 hb4_pos
    rw [inv_mul_cancel₀ (ne_of_gt hb4_pos), one_mul] at hmul
    exact hmul
  by_contra hle
  push Not at hle
  have hpow_le : b ^ 4 ≤ 1 := by
    calc b ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hb) hle 4
      _ = 1 := one_pow 4
  linarith

/-! ### Part 2: Exact Maria-Split Triangle Inequality (Lemma 5.2) -/

/-- **Exact Maria-Split Triangle Inequality** (general normed additive group, Lemma 5.2):
    If `u_star` minimizes distance to `u` in `S₁`, i.e. `∀ w ∈ S₁, ‖u - u_star‖ ≤ ‖u - w‖`,
    then `∀ w ∈ S₁, ‖u_star - w‖ ≤ 2 * ‖u - w‖`. -/
theorem maria_split_triangle {E : Type*} [SeminormedAddCommGroup E]
    {S₁ : Set E} {u u_star : E}
    (hmin : ∀ w ∈ S₁, ‖u - u_star‖ ≤ ‖u - w‖) :
    ∀ w ∈ S₁, ‖u_star - w‖ ≤ 2 * ‖u - w‖ := by
  intro w hw
  calc ‖u_star - w‖
      = ‖(u_star - u) + (u - w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u_star - u‖ + ‖u - w‖ := norm_add_le _ _
    _ = ‖u - u_star‖ + ‖u - w‖ := by rw [norm_sub_rev]
    _ ≤ ‖u - w‖ + ‖u - w‖ := add_le_add_right (hmin w hw) _
    _ = 2 * ‖u - w‖ := by ring

/-- Specialized Maria-Split Triangle Inequality on `ℂ`. -/
theorem maria_split_triangle_complex {S₁ : Set ℂ} {u u_star : ℂ}
    (hmin : ∀ w ∈ S₁, ‖u - u_star‖ ≤ ‖u - w‖) :
    ∀ w ∈ S₁, ‖u_star - w‖ ≤ 2 * ‖u - w‖ :=
  maria_split_triangle hmin

/-- Pointwise logarithmic potential consequence of the Maria-Split Triangle Inequality
    (Lemma 5.2, yielding `U_{λ₁}(u) ≤ U_{λ₁}(u*) + λ₁(ℂ) * log 2`):
    if `‖u_star - w‖ ≤ 2 * ‖u - w‖`, `u ≠ w`, and `u_star ≠ w`, then
      `Real.log (1 / ‖u - w‖) ≤ Real.log (1 / ‖u_star - w‖) + Real.log 2`. -/
theorem maria_split_log_kernel_le {u u_star w : ℂ}
    (hdist : ‖u_star - w‖ ≤ 2 * ‖u - w‖) (hu : u ≠ w) (hustar : u_star ≠ w) :
    Real.log (1 / ‖u - w‖) ≤ Real.log (1 / ‖u_star - w‖) + Real.log 2 := by
  have hu_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hus_pos : 0 < ‖u_star - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hustar)
  have hinv_le : 1 / ‖u - w‖ ≤ (1 / ‖u_star - w‖) * 2 := by
    rw [div_le_iff₀ hu_pos]
    have hmul := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (le_of_lt hus_pos))
    have hlhs : ‖u_star - w‖⁻¹ * ‖u_star - w‖ = 1 := inv_mul_cancel₀ (ne_of_gt hus_pos)
    have hrhs : (1 / ‖u_star - w‖) * 2 * ‖u - w‖ = ‖u_star - w‖⁻¹ * (2 * ‖u - w‖) := by
      rw [one_div]; ring
    linarith
  have hlog := Real.log_le_log (div_pos one_pos hu_pos) hinv_le
  rw [Real.log_mul (ne_of_gt (div_pos one_pos hus_pos)) (by norm_num)] at hlog
  exact hlog

end DualSmaleAsymptotic
