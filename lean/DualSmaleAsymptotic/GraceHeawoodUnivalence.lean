/-
  DualSmaleAsymptotic/GraceHeawoodUnivalence.lean

  Pure-kernel Lean 4.36.0 formalization of the Wave-6 All-n Dual Smale Lower Bounds
  (Report 17, Theorems 1–4):
    1. Self-Contained Trigonometric & π Bounds via FTC:
         - `sin x ≤ x`, `1 - x ^ 2 / 2 ≤ cos x`, `x - x ^ 3 / 6 ≤ sin x`,
           and `cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24` for all `x ≥ 0`.
         - `3 < Real.pi` and `Real.pi < 7 / 2` proved completely from scratch via FTC.
    2. 95.68% Grace–Heawood Principal Univalence Bound (Report 17 Theorem 1):
         - Exact midpoint/half-difference parallelogram identity on `ℂ` and the
           Grace–Heawood Cauchy–Schwarz univalence disk bound.
         - Elementary logarithm lower bound `s + s ^ 2 / 2 ≤ -Real.log (1 - s)` (`0 ≤ s < 1`).
         - Strict all-`n` bound `(1 - sin (π / n)) ^ n < exp (-π)` and
           `1 - exp (-π) < 1 - (1 - sin (π / n)) ^ n` for every `n ≥ 2`.
         - Integrated form `1 - exp (-π) < n * ∫ r in 0..(sin (π / n)), (1 - r) ^ (n - 1)`.
         - Self-contained numerical bound `20 < exp π` and `95 / 100 < 1 - exp (-π)`.
         - Wide-annulus corollaries: `L / ζ₀ ≤ 19 / 8 → 2 / 5 < M` and
           `L / ζ₀ ≤ 19 / 10 → 1 / 2 < M`.
    3. 4-Line Beurling–Green Improvement Over Dubinin (2019) (Report 17 Theorem 3):
         - `tan (π / (4 * n)) < 1 / n` and `(1 / n) * tan (π / (4 * n)) < 1 / n ^ 2`
           for every `n ≥ 2`.
         - Green's function tip-asymptotic deduction `1 / n ^ 2 ≤ r_n / |ζ_*|`.
    4. Exact Case-2 Weight Split, Vieta Covering, & θ-Interpolation Dominance
       (Report 17 Theorems 2 & 4):
         - `S_in + S_out = S₁` and `S_out < 2 * c * S₁` implies `(1 - 2 * c) * S₁ < S_in`,
           plus the full quantitative degree-`n` weight-split bound.
         - Vieta covering lemma: `∑ k, (z k)⁻¹ = w⁻¹` implies `r ≤ n * ‖w‖`.
         - Unified `θ`-interpolation dominance `1 / 2 ≤ (1 - (1 - σ) ^ (1 + 1 / θ)) / (1 + θ)`.
-/

import DualSmaleAsymptotic.EffectiveLockCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Self-Contained Trigonometric & `π` Bounds via FTC -/

/-- Elementary upper bound `Real.sin x ≤ x` for all `x ≥ 0`, proved via FTC on `[0, x]`
    for `t ↦ t - Real.sin t` (whose derivative is `1 - Real.cos t ≥ 0`). -/
theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos t) t := by
    intro t _
    have hsin := (hasDerivAt_id' t).sin
    exact ((hasDerivAt_id' t).sub hsin).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => 1 - Real.cos t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (1 - Real.cos t) := by
    refine intervalIntegral.integral_nonneg hx ?_
    intro t _
    linarith [Real.cos_le_one t]
  have h0 : (0 : ℝ) - Real.sin 0 = 0 := by simp [Real.sin_zero]
  rw [h0, sub_zero] at hftc
  linarith

/-- Elementary lower bound `1 - x ^ 2 / 2 ≤ Real.cos x` for all `x ≥ 0`, proved via FTC on
    `[0, x]` for `t ↦ Real.cos t - (1 - t ^ 2 / 2)` (whose derivative is `t - Real.sin t ≥ 0`). -/
theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
    intro t _
    have hcos := (hasDerivAt_id' t).cos
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp; ring
    have hpoly : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hsq).congr_deriv (by ring)
    exact (hcos.sub hpoly).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => t - Real.sin t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (t - Real.sin t) := by
    refine intervalIntegral.integral_nonneg hx ?_
    intro t ht
    linarith [sin_le_self_of_nonneg ht.1]
  have h0 : Real.cos 0 - (1 - (0 : ℝ) ^ 2 / 2) = 0 := by simp [Real.cos_zero]
  rw [h0, sub_zero] at hftc
  linarith

/-- Elementary cubic lower bound `x - x ^ 3 / 6 ≤ Real.sin x` for all `x ≥ 0`, proved via FTC on
    `[0, x]` for `t ↦ Real.sin t - (t - t ^ 3 / 6)` (whose derivative is
    `Real.cos t - (1 - t ^ 2 / 2) ≥ 0`). -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6))
        (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have hsin := (hasDerivAt_id' t).sin
    have hcube : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp; ring
    have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t :=
      (hasDerivAt_id' t).sub hcube
    exact (hsin.sub hpoly).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.cos t - (1 - t ^ 2 / 2)) := by
    refine intervalIntegral.integral_nonneg hx ?_
    intro t ht
    linarith [one_sub_sq_div_two_le_cos ht.1]
  have h0 : Real.sin 0 - ((0 : ℝ) - (0 : ℝ) ^ 3 / 6) = 0 := by simp [Real.sin_zero]
  rw [h0, sub_zero] at hftc
  linarith

/-- Elementary quartic upper bound `Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24` for all `x ≥ 0`,
    proved via FTC on `[0, x]` from `sub_cube_div_six_le_sin`. -/
theorem cos_le_one_sub_sq_add_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
        (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t _
    have hcos := (hasDerivAt_id' t).cos
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp; ring
    have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
      refine (((hasDerivAt_id' t).pow 4).div_const 24).congr_deriv ?_
      simp; ring
    have hpoly := ((hasDerivAt_const t (1 : ℝ)).sub hsq).add h4
    exact (hpoly.sub hcos).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.sin t - (t - t ^ 3 / 6)) := by
    refine intervalIntegral.integral_nonneg hx ?_
    intro t ht
    linarith [sub_cube_div_six_le_sin ht.1]
  have h0 : (1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24) - Real.cos 0 = 0 := by simp [Real.cos_zero]
  rw [h0, sub_zero] at hftc
  linarith

/-- Auxiliary quintic upper bound `Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120` for `x ≥ 0`. -/
private lemma sin_le_sub_cube_add_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
        ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t _
    have hsin := (hasDerivAt_id' t).sin
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp; ring
    have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 120) (t ^ 4 / 24) t := by
      refine (((hasDerivAt_id' t).pow 5).div_const 120).congr_deriv ?_
      simp; ring
    have hpoly := ((hasDerivAt_id' t).sub h3).add h5
    exact (hpoly.sub hsin).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) := by
    refine intervalIntegral.integral_nonneg hx ?_
    intro t ht
    linarith [cos_le_one_sub_sq_add_quartic ht.1]
  have h0 : ((0 : ℝ) - (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 5 / 120) - Real.sin 0 = 0 := by
    simp [Real.sin_zero]
  rw [h0, sub_zero] at hftc
  linarith

/-- Auxiliary sextic lower bound `1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x`
    for `x ≥ 0`. -/
private lemma one_sub_sq_add_quartic_sub_sextic_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
        ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t _
    have hcos := (hasDerivAt_id' t).cos
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp; ring
    have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
      refine (((hasDerivAt_id' t).pow 4).div_const 24).congr_deriv ?_
      simp; ring
    have h6 : HasDerivAt (fun s : ℝ => s ^ 6 / 720) (t ^ 5 / 120) t := by
      refine (((hasDerivAt_id' t).pow 6).div_const 720).congr_deriv ?_
      simp; ring
    have hpoly := (((hasDerivAt_const t (1 : ℝ)).sub h2).add h4).sub h6
    exact (hcos.sub hpoly).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) := by
    refine intervalIntegral.integral_nonneg hx ?_
    intro t ht
    linarith [sin_le_sub_cube_add_quintic ht.1]
  have h0 : Real.cos 0 - (1 - (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 4 / 24 - (0 : ℝ) ^ 6 / 720) = 0 := by
    simp [Real.cos_zero]
  rw [h0, sub_zero] at hftc
  linarith

/-- Auxiliary sine positivity on `[0, 2]` deduced directly from `sub_cube_div_six_le_sin`. -/
private lemma sin_nonneg_on_zero_two {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : 0 ≤ Real.sin t := by
  have hlb := sub_cube_div_six_le_sin ht0
  have ht2_le : t ^ 2 ≤ 4 := by
    calc t ^ 2 = t * t := sq t
      _ ≤ 2 * 2 := mul_le_mul ht2 ht2 ht0 (by norm_num)
      _ = 4 := by norm_num
  have hfac : 0 ≤ t * (1 - t ^ 2 / 6) := mul_nonneg ht0 (by linarith)
  have hid : t - t ^ 3 / 6 = t * (1 - t ^ 2 / 6) := by ring
  linarith

/-- Self-contained rational upper bound `Real.pi < 7 / 2`, proved from
    `Real.cos (7 / 4) ≤ -863 / 6144 < 0` and FTC on `[7 / 4, π / 2]`. -/
theorem pi_lt_seven_div_two : Real.pi < 7 / 2 := by
  have hcos_neg : Real.cos (7 / 4 : ℝ) < 0 := by
    have h := cos_le_one_sub_sq_add_quartic (by norm_num : (0 : ℝ) ≤ 7 / 4)
    have hnum : (1 - (7 / 4 : ℝ) ^ 2 / 2 + (7 / 4 : ℝ) ^ 4 / 24) < 0 := by norm_num
    linarith
  refine lt_of_not_ge (fun hge => ?_)
  have hle : (7 / 4 : ℝ) ≤ Real.pi / 2 := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (7 / 4 : ℝ) (Real.pi / 2),
      HasDerivAt (fun s : ℝ => -Real.cos s) (Real.sin t) t := by
    intro t _
    exact (hasDerivAt_id' t).cos.neg.congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => Real.sin t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (7 / 4 : ℝ) (Real.pi / 2))
  have hnn : 0 ≤ ∫ t in (7 / 4 : ℝ)..(Real.pi / 2), Real.sin t := by
    refine intervalIntegral.integral_nonneg hle ?_
    intro t ht
    exact sin_nonneg_on_zero_two (by linarith [ht.1]) (by linarith [ht.2, Real.pi_lt_four])
  rw [Real.cos_pi_div_two] at hftc
  linarith

/-- Self-contained rational lower bound `3 < Real.pi`, proved from
    `0 < 359 / 5120 ≤ Real.cos (3 / 2)` and FTC on `[π / 2, 3 / 2]`. -/
theorem three_lt_pi : (3 : ℝ) < Real.pi := by
  have hcos_pos : 0 < Real.cos (3 / 2 : ℝ) := by
    have h := one_sub_sq_add_quartic_sub_sextic_le_cos (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hnum : (0 : ℝ) < 1 - (3 / 2 : ℝ) ^ 2 / 2 + (3 / 2 : ℝ) ^ 4 / 24 - (3 / 2 : ℝ) ^ 6 / 720 := by
      norm_num
    linarith
  refine lt_of_not_ge (fun hge => ?_)
  have hle : Real.pi / 2 ≤ (3 / 2 : ℝ) := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (Real.pi / 2) (3 / 2 : ℝ),
      HasDerivAt (fun s : ℝ => -Real.cos s) (Real.sin t) t := by
    intro t _
    exact (hasDerivAt_id' t).cos.neg.congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => Real.sin t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (Real.pi / 2) (3 / 2 : ℝ))
  have hnn : 0 ≤ ∫ t in (Real.pi / 2)..(3 / 2 : ℝ), Real.sin t := by
    refine intervalIntegral.integral_nonneg hle ?_
    intro t ht
    exact sin_nonneg_on_zero_two (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2])
  rw [Real.cos_pi_div_two] at hftc
  linarith

/-! ### Part 2: 95.68% Grace–Heawood Principal Univalence Bound (Report 17 Theorem 1) -/

/-- Exact midpoint / half-difference parallelogram identity on `ℂ` (Report 17 Theorem 1, Step 1):
    `‖(a + b) / 2‖ ^ 2 + ‖(b - a) / 2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2`. -/
theorem parallelogram_midpoint_half_diff (a b : ℂ) :
    ‖(a + b) / 2‖ ^ 2 + ‖(b - a) / 2‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [norm_div, norm_div, h2, div_pow, div_pow]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **Grace–Heawood Cauchy–Schwarz Univalence Disk Bound** (Report 17 Theorem 1, Step 1):
    If `a, b ∈ D(0, ρ)` and `sin θ > 0`, then every point in the closed Grace–Heawood disk
    around `(a + b) / 2` of radius `‖(b - a) / 2‖ * cot θ` lies strictly inside `D(0, ρ / sin θ)`.
    Setting `ρ = sin (π / n)` yields `< 1`, proving univalence on `D(0, sin (π / n))`. -/
theorem grace_heawood_disk_radius_lt {a b : ℂ} {ρ θ : ℝ}
    (hρ : 0 < ρ) (ha : ‖a‖ < ρ) (hb : ‖b‖ < ρ) (hs : 0 < Real.sin θ) :
    ‖(a + b) / 2‖ + ‖(b - a) / 2‖ * (Real.cos θ / Real.sin θ) < ρ / Real.sin θ := by
  set x : ℝ := ‖(a + b) / 2‖
  set y : ℝ := ‖(b - a) / 2‖
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have ha2 : ‖a‖ ^ 2 < ρ ^ 2 := by
    calc ‖a‖ ^ 2 = ‖a‖ * ‖a‖ := sq ‖a‖
      _ < ρ * ρ := mul_lt_mul'' ha ha (norm_nonneg a) (norm_nonneg a)
      _ = ρ ^ 2 := (sq ρ).symm
  have hb2 : ‖b‖ ^ 2 < ρ ^ 2 := by
    calc ‖b‖ ^ 2 = ‖b‖ * ‖b‖ := sq ‖b‖
      _ < ρ * ρ := mul_lt_mul'' hb hb (norm_nonneg b) (norm_nonneg b)
      _ = ρ ^ 2 := (sq ρ).symm
  have hxy_sq : x ^ 2 + y ^ 2 < ρ ^ 2 := by
    have hpar := parallelogram_midpoint_half_diff a b
    dsimp only [x, y]
    linarith
  have hcs_id : (x * s + y * c) ^ 2 + (x * c - y * s) ^ 2 = (x ^ 2 + y ^ 2) * (c ^ 2 + s ^ 2) := by
    ring
  have htrig : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [htrig, mul_one] at hcs_id
  have hsq_lt : (x * s + y * c) ^ 2 < ρ ^ 2 := by
    have hnn : 0 ≤ (x * c - y * s) ^ 2 := sq_nonneg _
    linarith
  have hlin_lt : x * s + y * c < ρ := by
    refine lt_of_not_ge (fun hge => ?_)
    have hle : ρ ^ 2 ≤ (x * s + y * c) ^ 2 := by
      calc ρ ^ 2 = ρ * ρ := sq ρ
        _ ≤ (x * s + y * c) * (x * s + y * c) := mul_le_mul hge hge (le_of_lt hρ) (by linarith)
        _ = (x * s + y * c) ^ 2 := (sq _).symm
    linarith
  have hlhs_mul : (x + y * (c / s)) * s = x * s + y * c := by
    have h1 : (c / s) * s = c := div_mul_cancel₀ c hs_ne
    linear_combination y * h1
  have hrhs_mul : (ρ / s) * s = ρ := div_mul_cancel₀ ρ hs_ne
  exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hs)

/-- Elementary quadratic logarithm lower bound `s + s ^ 2 / 2 ≤ -Real.log (1 - s)` for
    `s ∈ [0, 1)`, proved via FTC on `[0, s]` for `t ↦ -log(1 - t) - t - t ^ 2 / 2`
    (whose derivative is `t ^ 2 / (1 - t) ≥ 0`). -/
theorem neg_log_one_sub_ge_add_sq_div_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s + s ^ 2 / 2 ≤ -Real.log (1 - s) := by
  let g : ℝ → ℝ := fun t => -Real.log (1 - t) - t - t ^ 2 / 2
  let g' : ℝ → ℝ := fun t => t ^ 2 / (1 - t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hs0] at ht
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1t_ne).comp t hlin
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp; ring
    refine ((hlog.neg.sub (hasDerivAt_id' t)).sub hsq).congr_deriv ?_
    dsimp only [g']
    apply mul_right_cancel₀ h1t_ne
    have h1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1t_ne
    have h2 : (t ^ 2 / (1 - t)) * (1 - t) = t ^ 2 := div_mul_cancel₀ _ h1t_ne
    linear_combination h1 - h2
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) s) := by
    dsimp only [g']
    refine (continuousOn_id.pow 2).div (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    rw [Set.uIcc_of_le hs0] at ht
    change (1 : ℝ) - t ≠ 0
    exact ne_of_gt (by linarith [ht.2])
  have hint : IntervalIntegrable g' MeasureTheory.volume 0 s := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, g' t := by
    refine intervalIntegral.integral_nonneg hs0 ?_
    intro t ht
    dsimp only [g']
    exact div_nonneg (sq_nonneg t) (by linarith [ht.2])
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp [Real.log_one]
  dsimp only [g] at hftc hg0
  linarith

/-- **Strict All-`n` Grace–Heawood Exponential Dominance** (Report 17 Theorem 1):
    For every integer `n ≥ 2`, `(1 - Real.sin (Real.pi / n)) ^ n < Real.exp (-Real.pi)`. -/
theorem grace_heawood_pow_lt_exp_neg_pi {n : ℕ} (hn : 2 ≤ n) :
    (1 - Real.sin (Real.pi / (n : ℝ))) ^ n < Real.exp (-Real.pi) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hpi2 : (1 - Real.sin (Real.pi / ((2 : ℕ) : ℝ))) ^ 2 = 0 := by
      have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast, Real.sin_pi_div_two]
      norm_num
    rw [hpi2]
    exact Real.exp_pos (-Real.pi)
  · have hn3 : 3 ≤ n := by omega
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    set x : ℝ := Real.pi / (n : ℝ)
    have hx_pos : 0 < x := div_pos Real.pi_pos hn_pos
    have hxn : x * (n : ℝ) = Real.pi := div_mul_cancel₀ Real.pi hn_ne
    have hx_lt : x < 7 / 6 := by
      have h3x : x * 3 ≤ x * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge3 (le_of_lt hx_pos)
      linarith [pi_lt_seven_div_two]
    have hx2_lt : x ^ 2 < 49 / 36 := by
      calc x ^ 2 = x * x := sq x
        _ < (7 / 6 : ℝ) * (7 / 6 : ℝ) :=
          mul_lt_mul'' hx_lt hx_lt (le_of_lt hx_pos) (le_of_lt hx_pos)
        _ = 49 / 36 := by norm_num
    have hcos_pos : 0 < Real.cos x := by
      have h := one_sub_sq_div_two_le_cos (le_of_lt hx_pos)
      linarith
    set u : ℝ := x - x ^ 3 / 6
    have hu_eq : u = x * (1 - x ^ 2 / 6) := by dsimp only [u]; ring
    have h1mx2_gt : (3 / 4 : ℝ) < 1 - x ^ 2 / 6 := by linarith
    have hu_pos : 0 < u := by
      rw [hu_eq]
      exact mul_pos hx_pos (by linarith)
    set s : ℝ := Real.sin x
    have hu_le_s : u ≤ s := sub_cube_div_six_le_sin (le_of_lt hx_pos)
    have hs_pos : 0 < s := lt_of_lt_of_le hu_pos hu_le_s
    have hs_lt_one : s < 1 := by
      have htrig := Real.cos_sq_add_sin_sq x
      have hcos2_pos : 0 < Real.cos x ^ 2 := sq_pos_of_pos hcos_pos
      have hs2_lt : s ^ 2 < 1 := by dsimp only [s]; linarith
      refine lt_of_not_ge (fun hge => ?_)
      have h1 : (1 : ℝ) ≤ s ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ s * s := mul_le_mul hge hge zero_le_one (le_of_lt hs_pos)
          _ = s ^ 2 := (sq s).symm
      linarith
    have hquad_pos : 0 < (1 - x ^ 2 / 6) ^ 2 / 2 - x / 6 := by
      have hsq_gt : (9 / 16 : ℝ) < (1 - x ^ 2 / 6) ^ 2 := by
        calc (9 / 16 : ℝ) = (3 / 4 : ℝ) * (3 / 4 : ℝ) := by norm_num
          _ < (1 - x ^ 2 / 6) * (1 - x ^ 2 / 6) :=
            mul_lt_mul'' h1mx2_gt h1mx2_gt (by norm_num) (by norm_num)
          _ = (1 - x ^ 2 / 6) ^ 2 := (sq _).symm
      linarith
    have hx_lt_u : x < u + u ^ 2 / 2 := by
      have hid : u + u ^ 2 / 2 - x = x ^ 2 * ((1 - x ^ 2 / 6) ^ 2 / 2 - x / 6) := by
        dsimp only [u]; ring
      have hpos : 0 < x ^ 2 * ((1 - x ^ 2 / 6) ^ 2 / 2 - x / 6) :=
        mul_pos (sq_pos_of_pos hx_pos) hquad_pos
      linarith
    have hu2_le_s2 : u ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hu_pos) hu_le_s 2
    have hlog_ge : s + s ^ 2 / 2 ≤ -Real.log (1 - s) :=
      neg_log_one_sub_ge_add_sq_div_two (le_of_lt hs_pos) hs_lt_one
    have hlog_lt : Real.log (1 - s) < -x := by linarith
    have hmul_lt : (n : ℝ) * Real.log (1 - s) < -Real.pi := by
      have h := mul_lt_mul_of_pos_left hlog_lt hn_pos
      have hrhs : (n : ℝ) * (-x) = -Real.pi := by
        rw [mul_neg, mul_comm, hxn]
      linarith
    have hexp_lt : Real.exp ((n : ℝ) * Real.log (1 - s)) < Real.exp (-Real.pi) :=
      Real.exp_lt_exp.mpr hmul_lt
    rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < 1 - s)] at hexp_lt
    exact hexp_lt

/-- **95.68% Grace–Heawood Principal Univalence Bound** (Report 17 Theorem 1):
    For every integer `n ≥ 2`, `1 - Real.exp (-Real.pi) < 1 - (1 - Real.sin (Real.pi / n)) ^ n`. -/
theorem grace_heawood_univalence_gt_exp_bound {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.exp (-Real.pi) < 1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n := by
  linarith [grace_heawood_pow_lt_exp_neg_pi hn]

/-- Integrated lifted-curve form of Report 17 Theorem 1:
    for every `n ≥ 2`, `1 - Real.exp (-Real.pi) < n * ∫ r in 0..(sin (π / n)), (1 - r) ^ (n - 1)`. -/
theorem integral_grace_heawood_gt {n : ℕ} (hn : 2 ≤ n) :
    1 - Real.exp (-Real.pi) <
      (n : ℝ) * ∫ r in (0 : ℝ)..(Real.sin (Real.pi / (n : ℝ))), (1 - r) ^ (n - 1) := by
  rw [integral_one_sub_pow_nat (by omega)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * ((1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n) / (n : ℝ)) =
      1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn_ne
  rw [hmul]
  exact grace_heawood_univalence_gt_exp_bound hn

/-- Auxiliary degree-5 Taylor lower bound for `Real.exp` on `[0, ∞)`, proved via iterated FTC. -/
private lemma exp_taylor5_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2)) (Real.exp t - (1 + t)) t := by
      intro t _
      have hexp := (hasDerivAt_id' t).exp
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp; ring
      have hp := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp t])
    have h0 : Real.exp 0 - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2) = 0 := by simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have h3 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
          (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
      intro t _
      have hexp := (hasDerivAt_id' t).exp
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp; ring
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
        simp; ring
      have hp := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq).add hcu
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t + t ^ 2 / 2)) :=
      intervalIntegral.integral_nonneg hy (fun t ht => by linarith [h2 t ht.1])
    have h0 : Real.exp 0 - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6) = 0 := by
      simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have h4 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24))
          (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) t := by
      intro t _
      have hexp := (hasDerivAt_id' t).exp
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp; ring
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
        simp; ring
      have hqu : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
        refine (((hasDerivAt_id' t).pow 4).div_const 24).congr_deriv ?_
        simp; ring
      have hp := ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq).add hcu).add hqu
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) :=
      intervalIntegral.integral_nonneg hy (fun t ht => by linarith [h3 t ht.1])
    have h0 :
        Real.exp 0 - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 4 / 24) = 0 := by
      simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt
        (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120))
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) t := by
    intro t _
    have hexp := (hasDerivAt_id' t).exp
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp; ring
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp; ring
    have hqu : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
      refine (((hasDerivAt_id' t).pow 4).div_const 24).congr_deriv ?_
      simp; ring
    have hqi : HasDerivAt (fun s : ℝ => s ^ 5 / 120) (t ^ 4 / 24) t := by
      refine (((hasDerivAt_id' t).pow 5).div_const 120).congr_deriv ?_
      simp; ring
    have hp :=
      (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq).add hcu).add hqu).add hqi
    exact (hexp.sub hp).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) := by
    fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => by linarith [h4 t ht.1])
  have h0 :
      Real.exp 0 -
        (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 4 / 24 + (0 : ℝ) ^ 5 / 120) =
        0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

/-- Self-contained rational bound `20 < Real.exp Real.pi`, proved from `3 < Real.pi` and
    `(163 / 60) ^ 3 ≤ (Real.exp 1) ^ 3 = Real.exp 3 < Real.exp Real.pi`. -/
theorem twenty_lt_exp_pi : (20 : ℝ) < Real.exp Real.pi := by
  have he1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have h := exp_taylor5_le (by norm_num : (0 : ℝ) ≤ 1)
    have hval : (1 : ℝ) + 1 + 1 ^ 2 / 2 + 1 ^ 3 / 6 + 1 ^ 4 / 24 + 1 ^ 5 / 120 = 163 / 60 := by
      norm_num
    linarith
  have hpow : (163 / 60 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) he1 3
  have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    congr 1; norm_num
  have h20 : (20 : ℝ) < (163 / 60 : ℝ) ^ 3 := by norm_num
  have hlt : Real.exp 3 < Real.exp Real.pi := Real.exp_lt_exp.mpr three_lt_pi
  linarith

/-- Self-contained numerical lower bound `95 / 100 < 1 - Real.exp (-Real.pi)`
    (Report 17 Theorem 1). -/
theorem one_sub_exp_neg_pi_gt_95_div_100 : (95 / 100 : ℝ) < 1 - Real.exp (-Real.pi) := by
  have hexp_pos : 0 < Real.exp Real.pi := Real.exp_pos Real.pi
  have h20 := twenty_lt_exp_pi
  have hinv : Real.exp (-Real.pi) < 1 / 20 := by
    rw [Real.exp_neg]
    have hmul : (Real.exp Real.pi)⁻¹ * Real.exp Real.pi < (1 / 20 : ℝ) * Real.exp Real.pi := by
      rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)]
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hexp_pos)
  linarith

/-- Explicit rational Grace–Heawood lower bound for all `n ≥ 2`:
    `95 / 100 < 1 - (1 - Real.sin (Real.pi / n)) ^ n`. -/
theorem grace_heawood_univalence_gt_95_div_100 {n : ℕ} (hn : 2 ≤ n) :
    (95 / 100 : ℝ) < 1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n :=
  lt_trans one_sub_exp_neg_pi_gt_95_div_100 (grace_heawood_univalence_gt_exp_bound hn)

/-- **Wide-Annular Critical-Point Closure** (Report 17 Corollary 1.3):
    Whenever `n * r_n / ζ₀ ≥ 1 - (1 - sin (π / n)) ^ n`, `M ≥ n * r_n / L`, and `L / ζ₀ ≤ C`,
    we have `(1 - exp (-π)) / C < M` for every `n ≥ 2`. -/
theorem grace_heawood_wide_annulus_bound {n : ℕ} (hn : 2 ≤ n) {rn ζ₀ L M C : ℝ}
    (hζ₀ : 0 < ζ₀) (hL : 0 < L) (hC : 0 < C)
    (hrn : 1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n ≤ (n : ℝ) * rn / ζ₀)
    (hM : (n : ℝ) * rn / L ≤ M) (hratio : L / ζ₀ ≤ C) :
    (1 - Real.exp (-Real.pi)) / C < M := by
  have hgt : 1 - Real.exp (-Real.pi) < (n : ℝ) * rn / ζ₀ :=
    lt_of_lt_of_le (grace_heawood_univalence_gt_exp_bound hn) hrn
  have hpos_const : 0 < 1 - Real.exp (-Real.pi) := by
    linarith [one_sub_exp_neg_pi_gt_95_div_100]
  have hstep1 : (1 - Real.exp (-Real.pi)) * ζ₀ < (n : ℝ) * rn := by
    have h := mul_lt_mul_of_pos_right hgt hζ₀
    rwa [div_mul_cancel₀ _ (ne_of_gt hζ₀)] at h
  have hstep2 : (n : ℝ) * rn ≤ M * L := by
    have h := mul_le_mul_of_nonneg_right hM (le_of_lt hL)
    rwa [div_mul_cancel₀ _ (ne_of_gt hL)] at h
  have hML_pos : 0 < M * L :=
    lt_trans (mul_pos hpos_const hζ₀) (lt_of_lt_of_le hstep1 hstep2)
  have hM_pos : 0 < M := by
    refine lt_of_not_ge (fun hle => ?_)
    have : M * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hL)
    linarith
  have hL_le : L ≤ C * ζ₀ := (div_le_iff₀ hζ₀).mp hratio
  have hstep3 : M * L ≤ M * (C * ζ₀) := mul_le_mul_of_nonneg_left hL_le (le_of_lt hM_pos)
  have hchain : (1 - Real.exp (-Real.pi)) * ζ₀ < (M * C) * ζ₀ := by
    have hassoc : M * (C * ζ₀) = (M * C) * ζ₀ := by ring
    linarith
  have hcancel : 1 - Real.exp (-Real.pi) < M * C :=
    lt_of_mul_lt_mul_right hchain (le_of_lt hζ₀)
  exact (div_lt_iff₀ hC).mpr hcancel

/-- Corollary 1.3a (Beats Goel's `2 / 5` on Wide Annuli):
    For every `n ≥ 2`, if `L / ζ₀ ≤ 19 / 8` (`2.375`), then `2 / 5 < M`. -/
theorem grace_heawood_beats_goel_two_fifths {n : ℕ} (hn : 2 ≤ n) {rn ζ₀ L M : ℝ}
    (hζ₀ : 0 < ζ₀) (hL : 0 < L)
    (hrn : 1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n ≤ (n : ℝ) * rn / ζ₀)
    (hM : (n : ℝ) * rn / L ≤ M) (hratio : L / ζ₀ ≤ 19 / 8) :
    (2 / 5 : ℝ) < M := by
  have h := grace_heawood_wide_annulus_bound hn hζ₀ hL (by norm_num : (0 : ℝ) < 19 / 8)
    hrn hM hratio
  have hconst : (2 / 5 : ℝ) < (1 - Real.exp (-Real.pi)) / (19 / 8 : ℝ) := by
    linarith [one_sub_exp_neg_pi_gt_95_div_100]
  linarith

/-- Corollary 1.3b (Beats `1 / 2` on Wide Annuli):
    For every `n ≥ 2`, if `L / ζ₀ ≤ 19 / 10` (`1.9`), then `1 / 2 < M`. -/
theorem grace_heawood_beats_half {n : ℕ} (hn : 2 ≤ n) {rn ζ₀ L M : ℝ}
    (hζ₀ : 0 < ζ₀) (hL : 0 < L)
    (hrn : 1 - (1 - Real.sin (Real.pi / (n : ℝ))) ^ n ≤ (n : ℝ) * rn / ζ₀)
    (hM : (n : ℝ) * rn / L ≤ M) (hratio : L / ζ₀ ≤ 19 / 10) :
    (1 / 2 : ℝ) < M := by
  have h := grace_heawood_wide_annulus_bound hn hζ₀ hL (by norm_num : (0 : ℝ) < 19 / 10)
    hrn hM hratio
  have hconst : (1 / 2 : ℝ) < (1 - Real.exp (-Real.pi)) / (19 / 10 : ℝ) := by
    linarith [one_sub_exp_neg_pi_gt_95_div_100]
  linarith

/-! ### Part 3: 4-Line Beurling–Green Improvement Over Dubinin (2019) (Report 17 Theorem 3) -/

/-- Strict tangent comparison `Real.tan (Real.pi / (4 * n)) < 1 / n` for every `n ≥ 2`
    (Report 17 Theorem 3). -/
theorem tan_pi_div_four_n_lt_inv {n : ℕ} (hn : 2 ≤ n) :
    Real.tan (Real.pi / (4 * (n : ℝ))) < 1 / (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h4n_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  set x : ℝ := Real.pi / (4 * (n : ℝ))
  have hx_pos : 0 < x := div_pos Real.pi_pos h4n_pos
  have hx4n : x * (4 * (n : ℝ)) = Real.pi := div_mul_cancel₀ Real.pi (ne_of_gt h4n_pos)
  have hx_lt : x < 7 / 16 := by
    have h8x : x * 8 ≤ x * (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hx_pos)
    linarith [pi_lt_seven_div_two]
  have hx2_lt : x ^ 2 < 49 / 256 := by
    calc x ^ 2 = x * x := sq x
      _ < (7 / 16 : ℝ) * (7 / 16 : ℝ) :=
        mul_lt_mul'' hx_lt hx_lt (le_of_lt hx_pos) (le_of_lt hx_pos)
      _ = 49 / 256 := by norm_num
  have hcos_gt : (7 / 8 : ℝ) < Real.cos x := by
    have h := one_sub_sq_div_two_le_cos (le_of_lt hx_pos)
    linarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have hsin_le : Real.sin x ≤ x := sin_le_self_of_nonneg (le_of_lt hx_pos)
  have hsin_mul : Real.sin x * (n : ℝ) ≤ x * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hsin_le (le_of_lt hn_pos)
  have h4xn : x * (4 * (n : ℝ)) = 4 * (x * (n : ℝ)) := by ring
  have hxn_eq : x * (n : ℝ) = Real.pi / 4 := by linarith
  have hnum_lt : Real.sin x * (n : ℝ) < 1 * Real.cos x := by
    linarith [pi_lt_seven_div_two]
  rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos hn_pos]
  exact hnum_lt

/-- **4-Line Beurling–Green Improvement Over Dubinin (2019)** (Report 17 Theorem 3):
    For every integer `n ≥ 2`, `(1 / n) * Real.tan (Real.pi / (4 * n)) < 1 / n ^ 2`. -/
theorem beurling_green_beats_dubinin {n : ℕ} (hn : 2 ≤ n) :
    (1 / (n : ℝ)) * Real.tan (Real.pi / (4 * (n : ℝ))) < 1 / ((n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  have h := mul_lt_mul_of_pos_left (tan_pi_div_four_n_lt_inv hn) hinv_pos
  have hrhs : (1 / (n : ℝ)) * (1 / (n : ℝ)) = 1 / ((n : ℝ) ^ 2) := by
    rw [← sq, div_pow, one_pow]
  linarith

/-- Step 4 of Report 17 Theorem 3: from the Green's function tip-asymptotic comparison
    `2 / (n * √r_n) ≤ 2 / √|ζ_*|`, deduce `1 / n ^ 2 ≤ r_n / |ζ_*|`. -/
theorem beurling_green_ratio_from_asymptotic {n : ℕ} (hn : 2 ≤ n) {rn ζ_star : ℝ}
    (hrn : 0 < rn) (hζ : 0 < ζ_star)
    (hasymp : 2 / ((n : ℝ) * Real.sqrt rn) ≤ 2 / Real.sqrt ζ_star) :
    1 / ((n : ℝ) ^ 2) ≤ rn / ζ_star := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsrn_pos : 0 < Real.sqrt rn := Real.sqrt_pos.mpr hrn
  have hsζ_pos : 0 < Real.sqrt ζ_star := Real.sqrt_pos.mpr hζ
  rw [div_le_div_iff₀ (mul_pos hn_pos hsrn_pos) hsζ_pos] at hasymp
  have hsqrt_le : Real.sqrt ζ_star ≤ (n : ℝ) * Real.sqrt rn := by linarith
  have hsq_le : Real.sqrt ζ_star ^ 2 ≤ ((n : ℝ) * Real.sqrt rn) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg ζ_star) hsqrt_le 2
  rw [Real.sq_sqrt (le_of_lt hζ), mul_pow, Real.sq_sqrt (le_of_lt hrn)] at hsq_le
  rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hζ]
  have hcomm : rn * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * rn := by ring
  linarith

/-! ### Part 4: Exact Case-2 Weight Split, Vieta Covering, & `θ`-Interpolation (Theorems 2 & 4) -/

/-- **Exact Case-2 Weight Split** (Report 17 Theorem 4(2)):
    If `S_in + S_out = S₁` and `S_out < 2 * c * S₁`, then `(1 - 2 * c) * S₁ < S_in`. -/
theorem case2_weight_split_in_gt {S_in S_out S₁ c : ℝ}
    (hsum : S_in + S_out = S₁) (hout : S_out < 2 * c * S₁) :
    (1 - 2 * c) * S₁ < S_in := by
  have hid : (1 - 2 * c) * S₁ = S₁ - 2 * c * S₁ := by ring
  linarith

/-- Full quantitative Case-2 reciprocal-weight split (Report 17 Theorem 4(2)):
    combining `1 / (2 * S₁) ≤ r_n` and `S_out ≤ K_out * c / (n * r_n)` with `K_out < n`
    gives `S_out < 2 * c * S₁` and `(1 - 2 * c) * S₁ < S_in`. -/
theorem case2_weight_split_full {n K_out : ℕ} (hn : 2 ≤ n) (hKout_lt : K_out < n)
    {S_in S_out S₁ rn c : ℝ}
    (hS₁ : 0 < S₁) (hrn : 0 < rn) (hc0 : 0 < c)
    (hsum : S_in + S_out = S₁)
    (huniv : 1 / (2 * S₁) ≤ rn)
    (hSout_le : S_out ≤ (K_out : ℝ) * c / ((n : ℝ) * rn)) :
    S_out < 2 * c * S₁ ∧ (1 - 2 * c) * S₁ < S_in := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_lt : (K_out : ℝ) < (n : ℝ) := by exact_mod_cast hKout_lt
  have hK_nn : (0 : ℝ) ≤ (K_out : ℝ) := Nat.cast_nonneg K_out
  have h1_le : 1 ≤ 2 * S₁ * rn := by
    have h := mul_le_mul_of_nonneg_left huniv (by positivity : (0 : ℝ) ≤ 2 * S₁)
    have hlhs : 2 * S₁ * (1 / (2 * S₁)) = 1 := by
      rw [mul_comm]
      exact one_div_mul_cancel (ne_of_gt (by positivity : (0 : ℝ) < 2 * S₁))
    linarith
  have hnum_le : (K_out : ℝ) * c ≤ (K_out : ℝ) * c * (2 * S₁ * rn) := by
    have h := mul_le_mul_of_nonneg_left h1_le (mul_nonneg hK_nn (le_of_lt hc0))
    rwa [mul_one] at h
  have hnum_lt : (K_out : ℝ) * c * (2 * S₁ * rn) < (2 * c * S₁) * ((n : ℝ) * rn) := by
    have h := mul_lt_mul_of_pos_right hK_lt (by positivity : 0 < c * (2 * S₁ * rn))
    have hlhs : (K_out : ℝ) * (c * (2 * S₁ * rn)) = (K_out : ℝ) * c * (2 * S₁ * rn) := by ring
    have hrhs : (n : ℝ) * (c * (2 * S₁ * rn)) = (2 * c * S₁) * ((n : ℝ) * rn) := by ring
    linarith
  have hout_lt : S_out < 2 * c * S₁ := by
    have hdiv : (K_out : ℝ) * c / ((n : ℝ) * rn) < 2 * c * S₁ :=
      (div_lt_iff₀ (mul_pos hn_pos hrn)).mpr (lt_of_le_of_lt hnum_le hnum_lt)
    linarith
  exact ⟨hout_lt, case2_weight_split_in_gt hsum hout_lt⟩

/-- **1-Line Vieta Covering Lemma** (Report 17 Theorem 4(1)):
    If `z : Fin n → ℂ` are nonzero roots of `P(z) = w` (`w ≠ 0`) with `∑ k, (z k)⁻¹ = w⁻¹`
    and `∀ k, r ≤ ‖z k‖` (`r > 0`), then `r ≤ n * ‖w‖`. -/
theorem vieta_covering_min_root_le {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hw : w ≠ 0) (hvieta : ∑ k : Fin n, (z k)⁻¹ = w⁻¹)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : ∀ k : Fin n, r ≤ ‖z k‖) :
    r ≤ (n : ℝ) * ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hinv_le : ∀ k : Fin n, ‖z k‖⁻¹ ≤ r⁻¹ := by
    intro k
    have hzk_pos : 0 < ‖z k‖ := lt_of_lt_of_le hr_pos (hr_le k)
    have hmul : ‖z k‖⁻¹ * (‖z k‖ * r) ≤ r⁻¹ * (‖z k‖ * r) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hzk_pos), one_mul]
      rw [mul_comm ‖z k‖ r, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr_pos), one_mul]
      exact hr_le k
    exact le_of_mul_le_mul_right hmul (mul_pos hzk_pos hr_pos)
  have htri : ‖w‖⁻¹ ≤ (n : ℝ) * r⁻¹ := by
    calc ‖w‖⁻¹ = ‖w⁻¹‖ := (norm_inv w).symm
      _ = ‖∑ k : Fin n, (z k)⁻¹‖ := by rw [← hvieta]
      _ ≤ ∑ k : Fin n, ‖(z k)⁻¹‖ := norm_sum_le Finset.univ (fun k : Fin n => (z k)⁻¹)
      _ = ∑ k : Fin n, ‖z k‖⁻¹ := by simp_rw [norm_inv]
      _ ≤ ∑ _k : Fin n, r⁻¹ := Finset.sum_le_sum (fun k _ => hinv_le k)
      _ = (n : ℝ) * r⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right htri (mul_nonneg (le_of_lt hw_pos) (le_of_lt hr_pos))
  have hlhs : ‖w‖⁻¹ * (‖w‖ * r) = r := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hw_pos), one_mul]
  have hrhs : ((n : ℝ) * r⁻¹) * (‖w‖ * r) = (n : ℝ) * ‖w‖ := by
    calc ((n : ℝ) * r⁻¹) * (‖w‖ * r)
        = (n : ℝ) * ‖w‖ * (r⁻¹ * r) := by ring
      _ = (n : ℝ) * ‖w‖ * 1 := by rw [inv_mul_cancel₀ (ne_of_gt hr_pos)]
      _ = (n : ℝ) * ‖w‖ := mul_one _
  linarith

/-- **Unified `θ`-Interpolation Elementary Dominance Over `1 / 2`** (Report 17 Theorem 2, Step 5):
    For `0 < θ ≤ 1` and `θ ≤ σ ≤ 1`,
      `1 / 2 ≤ (1 - (1 - σ) ^ (1 + 1 / θ)) / (1 + θ)`. -/
theorem theta_interpolation_dominance {θ σ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ_ge : θ ≤ σ) (hσ_le : σ ≤ 1) :
    (1 / 2 : ℝ) ≤ (1 - (1 - σ) ^ (1 + 1 / θ)) / (1 + θ) := by
  have h1pθ_pos : 0 < 1 + θ := by linarith
  have hexp_pos : 0 < 1 + 1 / θ := by positivity
  have hpow_mono : (1 - σ) ^ (1 + 1 / θ) ≤ (1 - θ) ^ (1 + 1 / θ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (le_of_lt hexp_pos)
  have hbound : (1 - θ) ^ (1 + 1 / θ) ≤ (1 - θ) / 2 := by
    by_cases hθeq : θ = 1
    · subst hθeq
      rw [sub_self, Real.zero_rpow (ne_of_gt hexp_pos)]
      norm_num
    · have h1mθ_pos : 0 < 1 - θ := by
        have hlt : θ < 1 := lt_of_le_of_ne hθ1 hθeq
        linarith
      rw [Real.rpow_add h1mθ_pos, Real.rpow_one]
      have h1mθ_exp : 1 - θ ≤ Real.exp (-θ) := by
        have h := Real.add_one_le_exp (-θ)
        linarith
      have hrpow_le : (1 - θ) ^ (1 / θ) ≤ (Real.exp (-θ)) ^ (1 / θ) :=
        Real.rpow_le_rpow (le_of_lt h1mθ_pos) h1mθ_exp (by positivity)
      have hexp_rpow : (Real.exp (-θ)) ^ (1 / θ) = Real.exp (-1) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos (-θ)), Real.log_exp]
        congr 1
        have h1 : θ * (1 / θ) = 1 := by
          rw [mul_comm]
          exact one_div_mul_cancel (ne_of_gt hθ0)
        linear_combination -h1
      have hexp_neg1_le : Real.exp (-1) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have h := Real.add_one_le_exp (1 : ℝ)
          linarith
        rw [Real.exp_neg]
        have hmul : (Real.exp 1)⁻¹ * Real.exp 1 ≤ (1 / 2 : ℝ) * Real.exp 1 := by
          rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos 1))]
          linarith
        exact le_of_mul_le_mul_right hmul (Real.exp_pos 1)
      have hfac : (1 - θ) ^ (1 / θ) ≤ 1 / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hfac (le_of_lt h1mθ_pos)
      have hrhs : (1 - θ) * (1 / 2 : ℝ) = (1 - θ) / 2 := by ring
      linarith
  rw [le_div_iff₀ h1pθ_pos]
  linarith

end DualSmaleAsymptotic
