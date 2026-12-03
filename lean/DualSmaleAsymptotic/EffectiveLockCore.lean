/-
  DualSmaleAsymptotic/EffectiveLockCore.lean

  Core algebraic and analytic pillars for Section 7 (v1.6 Effective Main Theorem 1)
  and Section 3 (v1.5 Sharpened Univalence Bounds, Theorem 3.3(1)):
    1. Upgraded W₂-Scaling Lock 2 1-Line AM–GM Tail Identity (Theorem 7.5):
         - Exact parallel-axis identity:
             `(1 / (n - 1)) * ∑ k, ‖1 - t * w k‖ ^ 2 = ‖1 - t * u‖ ^ 2 + t ^ 2 * varAbs (n - 1) w`
           whenever `meanW (n - 1) w = u`.
         - Pointwise quadratic bound:
             `‖1 - t * u‖ ^ 2 + (t ^ 2 / M ^ 2) * V ≤ 1 - t / (4 * M ^ 2)`
           whenever `t ∈ [0, 1]`, `V ≤ 1 / 64`, `M > 0`, `Re(u) ≥ 3 / (4 * M ^ 2)`, and `‖u‖ = 1 / M`.
         - AM–GM product bound:
             `‖∏ k, (1 - t * w k)‖ ^ 2 ≤ (1 - t / (4 * M ^ 2)) ^ (n - 1)`.
    2. Quantitative Mass-Term 2D ACF Algebra (Theorem 7.2):
         - Exact annulus integral `∫ r in (2 * R₁)..(4 * R₁), 1 / r ^ 3 = 3 / (32 * R₁ ^ 2)`.
         - Exact Schwarz–Pick radial integral `∫ s in (0 : ℝ)..1, (1 - s) / (1 + s) = 2 * log 2 - 1`.
         - Pointwise & integrated Schwarz–Pick monotonicity `(1 - s) / (1 + s) ≤ (1 - s) / (1 + h * s)`.
         - Self-contained rational lower bound `693 / 1000 < Real.log 2` and the exact constants
           `1 / 130 < (996 / 1000) / 128` and `1 / 340 < (2 * Real.log 2 - 1) / 130`.
    3. 5-Line Principal Univalence Elementary Lower Bounds (Theorem 3.3(1)):
         - Elementary factor bound `(1 / (2 * (n - 1))) * n = n / (2 * (n - 1)) > 1 / 2` (`n ≥ 2`).
         - Linear Bernoulli integral `∫ r in (0 : ℝ)..(1 / S₁), (1 - S₁ * r) = 1 / (2 * S₁)` (`S₁ > 0`).
         - Exact power integral `∫ r in (0 : ℝ)..ρ, (1 - r) ^ (n - 1) = (1 - (1 - ρ) ^ n) / n` (`n ≥ 1`).
         - Pointwise exponential bound `1 - exp (-n * ρ) ≤ 1 - (1 - ρ) ^ n` (`ρ ∈ [0, 1]`).
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.WeierstrassAndStability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Upgraded `W_2`-Scaling Lock 2 1-Line AM–GM Tail Identity (Theorem 7.5) -/

/-- Exact complex norm-squared expansion `‖1 - t * z‖ ^ 2 = 1 - 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2`. -/
private lemma norm_sq_one_sub_real_mul (t : ℝ) (z : ℂ) :
    ‖1 - (t : ℂ) * z‖ ^ 2 = 1 - 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- **Exact Parallel-Axis Identity for the AM–GM Average** (general `m ≥ 1`):
    `(1 / m) * ∑ k, ‖1 - t * w k‖ ^ 2 = ‖1 - t * meanW m w‖ ^ 2 + t ^ 2 * varAbs m w`. -/
theorem avg_norm_sq_one_sub_eq_parallel_axis {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) (t : ℝ) :
    (1 / (m : ℝ)) * (∑ k : Fin m, ‖1 - (t : ℂ) * w k‖ ^ 2) =
      ‖1 - (t : ℂ) * meanW m w‖ ^ 2 + t ^ 2 * varAbs m w := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlhs : (1 / (m : ℝ)) * (∑ k : Fin m, ‖1 - (t : ℂ) * w k‖ ^ 2) =
      1 - 2 * t * (meanW m w).re + t ^ 2 * moment2 m w := by
    simp_rw [norm_sq_one_sub_real_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    rw [meanW_re]
    unfold moment2
    apply mul_right_cancel₀ hm_ne
    have h1 : (1 / (m : ℝ)) * (m : ℝ) = 1 := one_div_mul_cancel hm_ne
    have h2 : ((∑ k : Fin m, (w k).re) / (m : ℝ)) * (m : ℝ) = ∑ k : Fin m, (w k).re :=
      div_mul_cancel₀ _ hm_ne
    have h3 : ((∑ k : Fin m, ‖w k‖ ^ 2) / (m : ℝ)) * (m : ℝ) = ∑ k : Fin m, ‖w k‖ ^ 2 :=
      div_mul_cancel₀ _ hm_ne
    linear_combination
      ((m : ℝ) - 2 * t * ∑ k : Fin m, (w k).re + t ^ 2 * ∑ k : Fin m, ‖w k‖ ^ 2) * h1 +
        2 * t * h2 - t ^ 2 * h3
  rw [hlhs, moment2_eq_varAbs_add_norm_meanW_sq hm w, norm_sq_one_sub_real_mul]
  ring

/-- Degree-`n` form (`n ≥ 2`) of the parallel-axis AM–GM identity when `meanW (n - 1) w = u`
    (Theorem 7.5):
      `(1 / (n - 1)) * ∑ k, ‖1 - t * w k‖ ^ 2 = ‖1 - t * u‖ ^ 2 + t ^ 2 * varAbs (n - 1) w`. -/
theorem w2_scaling_parallel_axis_n {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ) {u : ℂ}
    (hmean : meanW (n - 1) w = u) (t : ℝ) :
    (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k : Fin (n - 1), ‖1 - (t : ℂ) * w k‖ ^ 2) =
      ‖1 - (t : ℂ) * u‖ ^ 2 + t ^ 2 * varAbs (n - 1) w := by
  rw [← hmean]
  exact avg_norm_sq_one_sub_eq_parallel_axis (by omega) w t

/-- **Pointwise Upgraded `W_2`-Scaling Bound** (Theorem 7.5):
    Whenever `t ∈ [0, 1]`, `V ≤ 1 / 64`, `M > 0`, `3 / (4 * M ^ 2) ≤ u.re`, and `‖u‖ = 1 / M`:
      `‖1 - t * u‖ ^ 2 + (t ^ 2 / M ^ 2) * V ≤ 1 - t / (4 * M ^ 2)`. -/
theorem w2_scaling_pointwise_bound {t V M : ℝ} {u : ℂ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hV : V ≤ 1 / 64) (hM : 0 < M)
    (hu_re : 3 / (4 * M ^ 2) ≤ u.re) (hu_norm : ‖u‖ = 1 / M) :
    ‖1 - (t : ℂ) * u‖ ^ 2 + (t ^ 2 / M ^ 2) * V ≤ 1 - t / (4 * M ^ 2) := by
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  have hM2_ne : M ^ 2 ≠ 0 := ne_of_gt hM2_pos
  have hu_sq : ‖u‖ ^ 2 = 1 / M ^ 2 := by rw [hu_norm, div_pow, one_pow]
  rw [norm_sq_one_sub_real_mul, hu_sq]
  have hlhs_mul :
      (1 - 2 * t * u.re + t ^ 2 * (1 / M ^ 2) + (t ^ 2 / M ^ 2) * V) * M ^ 2 =
        M ^ 2 - 2 * t * (u.re * M ^ 2) + t ^ 2 + t ^ 2 * V := by
    have h1 : (1 / M ^ 2) * M ^ 2 = 1 := one_div_mul_cancel hM2_ne
    have h2 : (t ^ 2 / M ^ 2) * M ^ 2 = t ^ 2 := div_mul_cancel₀ _ hM2_ne
    linear_combination t ^ 2 * h1 + V * h2
  have hrhs_mul : (1 - t / (4 * M ^ 2)) * M ^ 2 = M ^ 2 - t / 4 := by
    have h3 : (t / (4 * M ^ 2)) * (4 * M ^ 2) = t :=
      div_mul_cancel₀ t (mul_ne_zero (by norm_num) hM2_ne)
    linear_combination -(1 / 4 : ℝ) * h3
  have hu_re_mul : (3 : ℝ) / 4 ≤ u.re * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hu_re (by positivity : (0 : ℝ) ≤ 4 * M ^ 2)
    rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hM2_ne)] at h
    have hmul_eq : u.re * (4 * M ^ 2) = 4 * (u.re * M ^ 2) := by ring
    linarith
  have h2t_re : (3 / 2 : ℝ) * t ≤ 2 * t * (u.re * M ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hu_re_mul (by linarith : (0 : ℝ) ≤ 2 * t)
    have hmul_eq : 2 * t * ((3 : ℝ) / 4) = (3 / 2 : ℝ) * t := by ring
    linarith
  have ht2_le : t ^ 2 ≤ t := by
    calc t ^ 2 = t * t := sq t
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht0
      _ = t := mul_one t
  have ht2V : t ^ 2 * V ≤ (1 / 64 : ℝ) * t := by
    calc t ^ 2 * V ≤ t ^ 2 * (1 / 64 : ℝ) := mul_le_mul_of_nonneg_left hV (sq_nonneg t)
      _ ≤ t * (1 / 64 : ℝ) := mul_le_mul_of_nonneg_right ht2_le (by norm_num)
      _ = (1 / 64 : ℝ) * t := by ring
  exact le_of_mul_le_mul_right (by linarith) hM2_pos

/-- **Upgraded `W_2`-Scaling AM–GM Tail Bound (Fractional-Power Form)** (Theorem 7.5):
    `‖∏ k, (1 - t * w k)‖ ^ (2 / (n - 1)) ≤ 1 - t / (4 * M ^ 2)`. -/
theorem w2_scaling_amgm_rpow_bound {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {u : ℂ} {t V M : ℝ}
    (hmean : meanW (n - 1) w = u)
    (hvar : varAbs (n - 1) w ≤ V / M ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hV : V ≤ 1 / 64) (hM : 0 < M)
    (hu_re : 3 / (4 * M ^ 2) ≤ u.re) (hu_norm : ‖u‖ = 1 / M) :
    ‖∏ k : Fin (n - 1), (1 - (t : ℂ) * w k)‖ ^ ((2 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
      1 - t / (4 * M ^ 2) := by
  have hm : 1 ≤ n - 1 := by omega
  have hamgm := amgm_tail_decay_avg hm w t
  have hpar : 1 - 2 * t * (meanW (n - 1) w).re + t ^ 2 * moment2 (n - 1) w =
      ‖1 - (t : ℂ) * u‖ ^ 2 + t ^ 2 * varAbs (n - 1) w := by
    rw [moment2_eq_varAbs_add_norm_meanW_sq hm w, hmean, norm_sq_one_sub_real_mul]
    ring
  have hvar_step : t ^ 2 * varAbs (n - 1) w ≤ (t ^ 2 / M ^ 2) * V := by
    have h := mul_le_mul_of_nonneg_left hvar (sq_nonneg t)
    have hrhs : t ^ 2 * (V / M ^ 2) = (t ^ 2 / M ^ 2) * V := by ring
    linarith
  have hpt := w2_scaling_pointwise_bound ht0 ht1 hV hM hu_re hu_norm
  linarith

/-- **Upgraded `W_2`-Scaling AM–GM Product Bound** (Theorem 7.5):
    `‖∏ k, (1 - t * w k)‖ ^ 2 ≤ (1 - t / (4 * M ^ 2)) ^ (n - 1)`. -/
theorem w2_scaling_amgm_prod_bound {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {u : ℂ} {t V M : ℝ}
    (hmean : meanW (n - 1) w = u)
    (hvar : varAbs (n - 1) w ≤ V / M ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hV : V ≤ 1 / 64) (hM : 0 < M)
    (hu_re : 3 / (4 * M ^ 2) ≤ u.re) (hu_norm : ‖u‖ = 1 / M) :
    ‖∏ k : Fin (n - 1), (1 - (t : ℂ) * w k)‖ ^ 2 ≤
      (1 - t / (4 * M ^ 2)) ^ (n - 1) := by
  have hbase := w2_scaling_amgm_rpow_bound hn w hmean hvar ht0 ht1 hV hM hu_re hu_norm
  have hlhs_nn : 0 ≤ ‖∏ k : Fin (n - 1), (1 - (t : ℂ) * w k)‖ ^ ((2 : ℝ) / ((n - 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hpow := pow_le_pow_left₀ hlhs_nn hbase (n - 1)
  have hlhs_eq :
      (‖∏ k : Fin (n - 1), (1 - (t : ℂ) * w k)‖ ^ ((2 : ℝ) / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) =
        ‖∏ k : Fin (n - 1), (1 - (t : ℂ) * w k)‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_cancel₀ _ hm_ne, Real.rpow_two]
  rw [hlhs_eq] at hpow
  exact hpow

/-! ### Part 2: Quantitative Mass-Term 2D ACF Algebra (Theorem 7.2) -/

/-- **Exact Annulus Integral** (Theorem 7.2):
    For every `R₁ > 0`, `∫ r in (2 * R₁)..(4 * R₁), 1 / r ^ 3 = 3 / (32 * R₁ ^ 2)`. -/
theorem integral_inv_cube_annulus {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∫ r in (2 * R₁)..(4 * R₁), (1 : ℝ) / r ^ 3 = 3 / (32 * R₁ ^ 2) := by
  have hle : 2 * R₁ ≤ 4 * R₁ := by linarith
  have huicc : ∀ r ∈ Set.uIcc (2 * R₁) (4 * R₁), 0 < r := by
    intro r hr
    rw [Set.uIcc_of_le hle] at hr
    linarith [hr.1]
  have hderiv : ∀ r ∈ Set.uIcc (2 * R₁) (4 * R₁),
      HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2)⁻¹) ((1 : ℝ) / r ^ 3) r := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt (huicc r hr)
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      refine ((hasDerivAt_id' r).pow 2).congr_deriv ?_
      simp
    have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      hpow.inv (pow_ne_zero 2 hr_ne)
    refine (hinv.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_ne
    have h1 : (-(2 * r) / (r ^ 2) ^ 2) * r ^ 4 = -(2 * r) := by
      rw [show (r ^ 2) ^ 2 = r ^ 4 by ring]
      exact div_mul_cancel₀ _ hr4_ne
    have h2 : ((1 : ℝ) / r ^ 3) * r ^ 4 = r := by
      rw [show r ^ 4 = r ^ 3 * r by ring, ← mul_assoc,
        one_div_mul_cancel (pow_ne_zero 3 hr_ne), one_mul]
    apply mul_right_cancel₀ hr4_ne
    linear_combination -(1 / 2 : ℝ) * h1 - h2
  have hcont : ContinuousOn (fun r : ℝ => (1 : ℝ) / r ^ 3) (Set.uIcc (2 * R₁) (4 * R₁)) :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun r hr => pow_ne_zero 3 (ne_of_gt (huicc r hr)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hR2_ne : R₁ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR₁)
  apply mul_right_cancel₀ hR2_ne
  have ha : ((4 * R₁) ^ 2)⁻¹ * R₁ ^ 2 = 1 / 16 := by
    apply mul_right_cancel₀ (by norm_num : (16 : ℝ) ≠ 0)
    calc ((4 * R₁) ^ 2)⁻¹ * R₁ ^ 2 * 16
        = ((4 * R₁) ^ 2)⁻¹ * (4 * R₁) ^ 2 := by ring
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num) (ne_of_gt hR₁)))
      _ = 1 / 16 * 16 := by norm_num
  have hb : ((2 * R₁) ^ 2)⁻¹ * R₁ ^ 2 = 1 / 4 := by
    apply mul_right_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    calc ((2 * R₁) ^ 2)⁻¹ * R₁ ^ 2 * 4
        = ((2 * R₁) ^ 2)⁻¹ * (2 * R₁) ^ 2 := by ring
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num) (ne_of_gt hR₁)))
      _ = 1 / 4 * 4 := by norm_num
  have hc : (3 / (32 * R₁ ^ 2)) * R₁ ^ 2 = 3 / 32 := by
    apply mul_right_cancel₀ (by norm_num : (32 : ℝ) ≠ 0)
    calc (3 / (32 * R₁ ^ 2)) * R₁ ^ 2 * 32
        = (3 / (32 * R₁ ^ 2)) * (32 * R₁ ^ 2) := by ring
      _ = 3 := div_mul_cancel₀ 3 (mul_ne_zero (by norm_num) hR2_ne)
      _ = 3 / 32 * 32 := by norm_num
  linear_combination -(1 / 2 : ℝ) * ha + (1 / 2 : ℝ) * hb - hc

/-- **Exact Schwarz–Pick Radial Integral** (Theorem 7.2):
    `∫ s in (0 : ℝ)..1, (1 - s) / (1 + s) = 2 * Real.log 2 - 1`. -/
theorem integral_schwarz_pick_radial :
    ∫ s in (0 : ℝ)..1, (1 - s) / (1 + s) = 2 * Real.log 2 - 1 := by
  have huicc : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    linarith [hs.1]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 2 * Real.log (1 + x) - x) ((1 - s) / (1 + s)) s := by
    intro s hs
    have hs_ne : 1 + s ≠ 0 := ne_of_gt (huicc s hs)
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + s)⁻¹ * 1) s :=
      (Real.hasDerivAt_log hs_ne).comp s hlin
    refine ((hlog.const_mul 2).sub (hasDerivAt_id' s)).congr_deriv ?_
    apply mul_right_cancel₀ hs_ne
    have h1 : (1 + s)⁻¹ * (1 + s) = 1 := inv_mul_cancel₀ hs_ne
    have h2 : ((1 - s) / (1 + s)) * (1 + s) = 1 - s := div_mul_cancel₀ _ hs_ne
    linear_combination 2 * h1 - h2
  have hcont : ContinuousOn (fun s : ℝ => (1 - s) / (1 + s)) (Set.uIcc (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      (fun s hs => ne_of_gt (huicc s hs))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11, add_zero, Real.log_one]
  ring

/-- **Pointwise Schwarz–Pick Monotonicity** (Theorem 7.2):
    For `h ∈ [0, 1]` and `s ∈ [0, 1]`, `(1 - s) / (1 + s) ≤ (1 - s) / (1 + h * s)`. -/
theorem schwarz_pick_integrand_mono {h s : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) / (1 + s) ≤ (1 - s) / (1 + h * s) := by
  have hden1 : 0 < 1 + h * s := by
    have : 0 ≤ h * s := mul_nonneg hh0 hs0
    linarith
  have hden2 : 0 < 1 + s := by linarith
  have hhs_le : 1 + h * s ≤ 1 + s := by
    have : h * s ≤ 1 * s := mul_le_mul_of_nonneg_right hh1 hs0
    linarith
  rw [div_le_div_iff₀ hden2 hden1]
  exact mul_le_mul_of_nonneg_left hhs_le (by linarith : 0 ≤ 1 - s)

/-- Integrated Schwarz–Pick radial lower bound for any `h ∈ [0, 1]` (Theorem 7.2):
    `2 * Real.log 2 - 1 ≤ ∫ s in (0 : ℝ)..1, (1 - s) / (1 + h * s)`. -/
theorem integral_schwarz_pick_ge {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    2 * Real.log 2 - 1 ≤ ∫ s in (0 : ℝ)..1, (1 - s) / (1 + h * s) := by
  have hcont_l : ContinuousOn (fun s : ℝ => (1 - s) / (1 + s)) (Set.uIcc (0 : ℝ) 1) := by
    refine (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id) ?_
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    change (1 : ℝ) + s ≠ 0
    exact ne_of_gt (by linarith [hs.1])
  have hcont_r : ContinuousOn (fun s : ℝ => (1 - s) / (1 + h * s)) (Set.uIcc (0 : ℝ) 1) := by
    refine (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have : 0 ≤ h * s := mul_nonneg hh0 hs.1
    change (1 : ℝ) + h * s ≠ 0
    exact ne_of_gt (by linarith)
  have hint_l : IntervalIntegrable (fun s : ℝ => (1 - s) / (1 + s)) MeasureTheory.volume 0 1 :=
    hcont_l.intervalIntegrable
  have hint_r : IntervalIntegrable (fun s : ℝ => (1 - s) / (1 + h * s)) MeasureTheory.volume 0 1 :=
    hcont_r.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_l hint_r (fun s hs => schwarz_pick_integrand_mono hh0 hh1 hs.1 hs.2)
  rwa [integral_schwarz_pick_radial] at hmono

/-- Self-contained rational lower bound `693 / 1000 < Real.log 2`, proved via FTC on `[0, 1/3]`
    for `t ↦ log(1 + t) - log(1 - t) - (2 t + (2/3) t^3 + (2/5) t^5)` whose derivative is
    `2 t^6 / ((1 + t)(1 - t)) ≥ 0`, giving `Real.log 2 ≥ 842 / 1215 > 693 / 1000`. -/
theorem log_two_gt_693_div_1000 : (693 / 1000 : ℝ) < Real.log 2 := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1 + t) - Real.log (1 - t) - (2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5)
  let g' : ℝ → ℝ := fun t => 2 * t ^ 6 / ((1 + t) * (1 - t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 3), HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    have h1p_ne : 1 + t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have h1m_ne : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have hlin1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1p_ne).comp t hlin1
    have hlin2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1m_ne).comp t hlin2
    have hp1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
      ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
      refine (((hasDerivAt_id' t).pow 3).const_mul (2 / 3 : ℝ)).congr_deriv ?_
      simp; ring
    have hp5 : HasDerivAt (fun s : ℝ => (2 / 5 : ℝ) * s ^ 5) (2 * t ^ 4) t := by
      refine (((hasDerivAt_id' t).pow 5).const_mul (2 / 5 : ℝ)).congr_deriv ?_
      simp; ring
    refine ((hlog1.sub hlog2).sub ((hp1.add hp3).add hp5)).congr_deriv ?_
    have hden_ne : (1 + t) * (1 - t) ≠ 0 := mul_ne_zero h1p_ne h1m_ne
    apply mul_right_cancel₀ hden_ne
    have ha : (1 + t)⁻¹ * ((1 + t) * (1 - t)) = 1 - t := by
      rw [← mul_assoc, inv_mul_cancel₀ h1p_ne, one_mul]
    have hb : (1 - t)⁻¹ * ((1 + t) * (1 - t)) = 1 + t := by
      rw [mul_comm (1 + t) (1 - t), ← mul_assoc, inv_mul_cancel₀ h1m_ne, one_mul]
    have hc : (2 * t ^ 6 / ((1 + t) * (1 - t))) * ((1 + t) * (1 - t)) = 2 * t ^ 6 :=
      div_mul_cancel₀ _ hden_ne
    dsimp only [g']
    linear_combination ha + hb - hc
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) (1 / 3)) := by
    dsimp only [g']
    refine (continuousOn_const.mul (continuousOn_id.pow 6)).div
      ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    change ((1 : ℝ) + t) * (1 - t) ≠ 0
    exact mul_ne_zero (ne_of_gt (by linarith [ht.1])) (ne_of_gt (by linarith [ht.2]))
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 3), g' t :=
    intervalIntegral.integral_nonneg (by norm_num) hnn
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp [Real.log_one]
  have hg13 : g (1 / 3) = Real.log 2 - 842 / 1215 := by
    dsimp only [g]
    have hlog2 : Real.log (1 + 1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hpoly :
        2 * (1 / 3 : ℝ) + (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ 3 + (2 / 5 : ℝ) * (1 / 3 : ℝ) ^ 5 =
          842 / 1215 := by norm_num
    linarith
  linarith

/-- Elementary numerical bound `1 / 130 < 0.996 / 128` used in Theorem 7.2(1). -/
theorem effective_acf_const_130 : (1 / 130 : ℝ) < (996 / 1000 : ℝ) / 128 := by
  norm_num

/-- Elementary numerical bound `1 / 340 < (2 * Real.log 2 - 1) / 130` used in Theorem 7.2(2). -/
theorem effective_acf_const_340 : (1 / 340 : ℝ) < (2 * Real.log 2 - 1) / 130 := by
  linarith [log_two_gt_693_div_1000]

/-! ### Part 3: 5-Line Principal Univalence Elementary Lower Bounds (Theorem 3.3(1)) -/

/-- **Elementary Degree-Factor Bound** (Theorem 3.3(1)):
    For all `n ≥ 2`, `(1 / (2 * (n - 1))) * n = n / (2 * (n - 1)) > 1 / 2`. -/
theorem principal_univalence_factor_gt_half {n : ℕ} (hn : 2 ≤ n) :
    (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (n : ℝ) = (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) ∧
    (1 / 2 : ℝ) < (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show (n - 1) + 1 = n by omega)
  refine ⟨by ring, ?_⟩
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ))]
  linarith

/-- **Linear Bernoulli Integral** (Theorem 3.3(1)):
    For every `S₁ > 0`, `∫ r in (0 : ℝ)..(1 / S₁), (1 - S₁ * r) = 1 / (2 * S₁)`. -/
theorem integral_bernoulli_linear {S₁ : ℝ} (hS₁ : 0 < S₁) :
    ∫ r in (0 : ℝ)..(1 / S₁), (1 - S₁ * r) = 1 / (2 * S₁) := by
  have hS_ne : S₁ ≠ 0 := ne_of_gt hS₁
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (1 / S₁),
      HasDerivAt (fun x : ℝ => x - (S₁ / 2) * x ^ 2) (1 - S₁ * r) r := by
    intro r _
    have hsq : HasDerivAt (fun x : ℝ => (S₁ / 2) * x ^ 2) (S₁ * r) r := by
      refine (((hasDerivAt_id' r).pow 2).const_mul (S₁ / 2)).congr_deriv ?_
      simp; ring
    exact (hasDerivAt_id' r).sub hsq
  have hcont : Continuous (fun r : ℝ => 1 - S₁ * r) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (1 / S₁))]
  apply mul_right_cancel₀ hS_ne
  have h1 : (1 / S₁) * S₁ = 1 := one_div_mul_cancel hS_ne
  have h2 : (S₁ / 2) * (1 / S₁) ^ 2 * S₁ = 1 / 2 := by
    calc (S₁ / 2) * (1 / S₁) ^ 2 * S₁
        = (1 / 2 : ℝ) * ((1 / S₁) * S₁) * ((1 / S₁) * S₁) := by ring
      _ = (1 / 2 : ℝ) * 1 * 1 := by rw [h1]
      _ = 1 / 2 := by ring
  have h3 : (1 / (2 * S₁)) * S₁ = 1 / 2 := by
    apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    calc (1 / (2 * S₁)) * S₁ * 2
        = (1 / (2 * S₁)) * (2 * S₁) := by ring
      _ = 1 := one_div_mul_cancel (mul_ne_zero (by norm_num) hS_ne)
      _ = 1 / 2 * 2 := by norm_num
  linear_combination h1 - h2 - h3

/-- **Exact Power Integral** (Theorem 3.3(1)):
    For `n ≥ 1` and any `ρ : ℝ` (in particular `ρ ∈ [0, 1]`),
      `∫ r in (0 : ℝ)..ρ, (1 - r) ^ (n - 1) = (1 - (1 - ρ) ^ n) / n`. -/
theorem integral_one_sub_pow_nat {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) :
    ∫ r in (0 : ℝ)..ρ, (1 - r) ^ (n - 1) = (1 - (1 - ρ) ^ n) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivAt (fun x : ℝ => -((1 - x) ^ n) / (n : ℝ)) ((1 - r) ^ (n - 1)) r := by
    intro r _
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)).congr_deriv (by ring)
    have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ n)
        ((n : ℝ) * (1 - r) ^ (n - 1) * (-1)) r := hlin.pow n
    refine (hpow.neg.div_const (n : ℝ)).congr_deriv ?_
    have hnum : -((n : ℝ) * (1 - r) ^ (n - 1) * (-1)) = (1 - r) ^ (n - 1) * (n : ℝ) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hn_ne]
  have hcont : Continuous (fun r : ℝ => (1 - r) ^ (n - 1)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 ρ)]
  rw [sub_zero, one_pow]
  ring

/-- **Pointwise Exponential Lower Bound** (Theorem 3.3(1)):
    For any `n : ℕ` and `ρ ∈ [0, 1]`, `1 - Real.exp (-(n : ℝ) * ρ) ≤ 1 - (1 - ρ) ^ n`. -/
theorem one_sub_exp_neg_le_one_sub_pow (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    1 - Real.exp (-(n : ℝ) * ρ) ≤ 1 - (1 - ρ) ^ n := by
  have h1 : 1 - ρ ≤ Real.exp (-ρ) := by
    have h := Real.add_one_le_exp (-ρ)
    linarith
  have hpow : (1 - ρ) ^ n ≤ (Real.exp (-ρ)) ^ n :=
    pow_le_pow_left₀ (by linarith) h1 n
  have hexp_pow : (Real.exp (-ρ)) ^ n = Real.exp (-(n : ℝ) * ρ) := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp_pow] at hpow
  linarith

/-- Combined exponential lower bound for `∫ r in (0 : ℝ)..ρ, (1 - r) ^ (n - 1)` (Theorem 3.3(1)):
    for `n ≥ 1` and `ρ ∈ [0, 1]`, `(1 - exp (-n * ρ)) / n ≤ ∫ r in (0 : ℝ)..ρ, (1 - r) ^ (n - 1)`. -/
theorem integral_one_sub_pow_ge_exp_bound {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - Real.exp (-(n : ℝ) * ρ)) / (n : ℝ) ≤ ∫ r in (0 : ℝ)..ρ, (1 - r) ^ (n - 1) := by
  rw [integral_one_sub_pow_nat hn ρ]
  exact div_le_div_of_nonneg_right (one_sub_exp_neg_le_one_sub_pow n hρ0 hρ1) (Nat.cast_nonneg n)

end DualSmaleAsymptotic
