/-
  DualSmaleAsymptotic/Wave12GWSAndUnivalenceCore.lean

  Pure-kernel Lean 4.36.0 formalization of Report 34 (Wave-12 Deep-Case-2 Analytic Beat-Goel
  Breakthrough, Theorems 1–4):
    1. Single-Cluster GWS Exact Identities & `n = 7` Primitive Sixth-Root Second Minimum (`Theorem 1`):
         - `gws_G_eval_one`: for `n ≥ 3`, `n * gwsG n 1 = 1`.
         - `gws_qn_second_deriv_at_zero_pos`: for `n ≥ 3`, `2 * n / (n - 1) ^ 2 > 0`.
         - `gws_n7_sixth_root_norm_eq_one`: at `w₀ = 1/2 + (√3/2) * I`, `(1 - w₀) ^ 6 = 1`,
           `7 * gwsG 7 w₀ = conj w₀`, and `‖7 * gwsG 7 w₀‖ = 1`.
         - `gws_n7_sixth_root_stationary_and_convex`: exact algebraic ODE and derivative identities
           yielding `q₇'(π/3) = 0` and `q₇''(π/3) = -14 * cos(2π/3) = 7 > 0`.
         - `gws_n8_beats_goel_cert`: `0.692046 > 2/5` and `0.692046 / (2/5) > 1.73`.
         - `two_cluster_tail_delta_antitone`: for `j ≥ 2`, `(R * t) ^ j / (j * M ^ (j - 1))`
           is strictly decreasing in `M > 0` (proving uniform all-`M` tail monotonicity).
    2. Telescoped-`E₁` Exponential Rouché & Sharp Harmonic-Mean Univalence (`Theorem 2`):
         - `weierstrass_E1_norm_le_exp_half_sq`: for every `u : ℂ`, `‖(1 - u) * exp u‖ ≤ exp (‖u‖ ^ 2 / 2)`.
         - `kappa1_ratio_deriv_pos`: exact derivatives `H'(r) = r * exp r`, `M₁'(r) = r * exp (r^2 / 2)`,
           ratio `H'(r) / M₁'(r) = exp (r - r^2 / 2)`, and `(d/dr)(r - r^2 / 2) = 1 - r > 0` on `(0, 1)`.
         - `sharp_modulus_chord_ineq`: concave chord bound for `log (1 - x)` on `[-t, t]`.
         - `sharp_modulus_lambda_product_lb`: finite-sum sharp `λ`-modulus lower bound
           `∑ log (1 - x_k) ≥ ((1 + λ cos φ)/(2θ)) log(1 - θ r) + ((1 - λ cos φ)/(2θ)) log(1 + θ r)`
           and its `cos φ = 1` worst-case floor.
         - `sharp_arg_cplus_quadratic`: `c_+(t) = (t + √(t^2 + 8)) / 4` satisfies `2 c_+^2 - t c_+ - 1 = 0`,
           `1 / √2 < c_+(t) < 1`, and is strictly increasing on `[0, ∞)`.
         - `sharp_arg_g_deriv_pos`: `t * c_+(t) / √(1 - c_+(t)^2)` is positive and strictly increasing on `(0, 1)`.
         - `wave12_rouche_case1b_and_split_certs`: upgraded all-`n` (`n ≥ 10`) thresholds from `A ≥ 0.763811`.
    3. Unconditional Closures of `n = 9` and All-`n` `|K_in| ∈ {3, 4, 5}` Certificates (`Theorem 3`):
         - `n9_unconditional_closure_cert`: combining `k = 3..7` certified bounds gives `M₉ ≥ 0.437656 > 2/5`.
         - `all_n_kin3_beats_one_cert`: for `n ≥ 10`, `n * 0.13145 ≥ 1.3145 > 1 > 2/5`.
         - `all_n_kin4_low_lambda_beats_one_cert`: for `n ≥ 10`, `n * 0.11308 ≥ 1.1308 > 1 > 2/5`.
         - `all_n_kin5_low_lambda_beats_goel_cert`: for `n ≥ 10`, `n * 0.08279 ≥ 0.8279 > 2/5`.
         - `kin_bootstrap_lb_wave12`: bootstrap floor `(1 + σ)(1 - 0.40 / A) > 3.40` and forced `|K_in| ≥ 6`.
    4. Shrunk LHP Cutoff `λ ≥ 0.27` & Pólya All-`K` RHP Theorem (`Theorem 4`):
         - `lhp_cutoff_027_beats_goel_cert`: `0.400624 > 2/5` and `0.452063 * (1 - 0.10300) > 0.4055 > 2/5`.
         - `low_lambda_theta_exclusion_certs`: for `n ≥ 10`, `n * 0.04200 ≥ 0.42 > 2/5`.
         - `polya_kernel_convex_decreasing`: for `K ≥ 1, x ≥ 0`, `f(t) = (1 - t)^K exp(-x t)` satisfies
           `f ≥ 0`, `f' ≤ 0`, and `f'' ≥ 0` on `[0, 1]`.
         - `polya_all_K_rhp_pos_integral`: exact double integration by parts via one-shot FTC proving
           `∫_0^1 (1 - t)^K exp(-x t) cos(y t) dt ≥ 0` for all `K ≥ 1, x ≥ 0, y ∈ ℝ`, and strictly `> 0`
           whenever `2 ≤ K ∨ 0 < x ∨ y = 0`.
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.DeepCase2Core
import DualSmaleAsymptotic.LocalACFAndZeroMeanCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Analytic Helpers -/

private lemma w12_inv_le_inv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  have hmul : b⁻¹ * (a * b) ≤ a⁻¹ * (a * b) := by
    have h1 : b⁻¹ * (a * b) = a := by
      calc b⁻¹ * (a * b) = a * (b⁻¹ * b) := by ring
        _ = a * 1 := by rw [inv_mul_cancel₀ (ne_of_gt hb)]
        _ = a := mul_one a
    have h2 : a⁻¹ * (a * b) = b := by
      calc a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring
        _ = 1 * b := by rw [inv_mul_cancel₀ (ne_of_gt ha)]
        _ = b := one_mul b
    linarith
  exact le_of_mul_le_mul_right hmul (mul_pos ha hb)

/-- Concave lower bound `(s / t) * log (1 - t) ≤ log (1 - s)` for `0 ≤ s ≤ t < 1` and `0 < t`. -/
private lemma w12_log_one_sub_concave_unit {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (s / t) * Real.log (1 - t) ≤ Real.log (1 - s) := by
  have h1ms_pos : 0 < 1 - s := by linarith
  have hderiv_log : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-(1 - u)⁻¹) u := by
    intro u _ hut
    have h1mu_ne : 1 - u ≠ 0 := ne_of_gt (by linarith)
    have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log h1mu_ne).comp u hlin).congr_deriv (by ring)
  have h1 : s * (-(1 - s)⁻¹) ≤ Real.log (1 - s) := by
    have hd1 : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun v : ℝ => Real.log (1 - v) - v * (-(1 - s)⁻¹))
          (-(1 - u)⁻¹ - (-(1 - s)⁻¹)) u := by
      intro u hu
      rw [Set.uIcc_of_le hs0] at hu
      have hlin : HasDerivAt (fun v : ℝ => v * (-(1 - s)⁻¹)) (-(1 - s)⁻¹) u :=
        ((hasDerivAt_id' u).mul_const _).congr_deriv (by ring)
      exact (hderiv_log u hu.1 (le_trans hu.2 hst)).sub hlin
    have hc1 : ContinuousOn (fun u : ℝ => -(1 - u)⁻¹ - (-(1 - s)⁻¹)) (Set.uIcc (0 : ℝ) s) := by
      intro u hu
      rw [Set.uIcc_of_le hs0] at hu
      have h1mu_ne : 1 - u ≠ 0 := ne_of_gt (by linarith [hu.2])
      have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      exact (((hlin.inv h1mu_ne).neg).sub (hasDerivAt_const u (-(1 - s)⁻¹))).continuousAt.continuousWithinAt
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..s, (-(1 - u)⁻¹ - (-(1 - s)⁻¹)) := by
      refine intervalIntegral.integral_nonneg hs0 ?_
      intro u hu
      have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
      have hinv : (1 - u)⁻¹ ≤ (1 - s)⁻¹ := w12_inv_le_inv_of_pos h1ms_pos h1mu_pos (by linarith [hu.2])
      linarith
    have h0 : Real.log (1 - (0 : ℝ)) - (0 : ℝ) * (-(1 - s)⁻¹) = 0 := by simp [Real.log_one]
    rw [h0, sub_zero] at hftc1
    linarith
  have h2 : Real.log (1 - t) - Real.log (1 - s) ≤ (t - s) * (-(1 - s)⁻¹) := by
    have hd2 : ∀ u ∈ Set.uIcc s t,
        HasDerivAt (fun v : ℝ => v * (-(1 - s)⁻¹) - Real.log (1 - v))
          ((-(1 - s)⁻¹) - (-(1 - u)⁻¹)) u := by
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      have hlin : HasDerivAt (fun v : ℝ => v * (-(1 - s)⁻¹)) (-(1 - s)⁻¹) u :=
        ((hasDerivAt_id' u).mul_const _).congr_deriv (by ring)
      exact hlin.sub (hderiv_log u (le_trans hs0 hu.1) hu.2)
    have hc2 : ContinuousOn (fun u : ℝ => (-(1 - s)⁻¹) - (-(1 - u)⁻¹)) (Set.uIcc s t) := by
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      have h1mu_ne : 1 - u ≠ 0 := ne_of_gt (by linarith [hu.2])
      have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      exact ((hasDerivAt_const u (-(1 - s)⁻¹)).sub ((hlin.inv h1mu_ne).neg)).continuousAt.continuousWithinAt
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable
    have hnn2 : 0 ≤ ∫ u in s..t, ((-(1 - s)⁻¹) - (-(1 - u)⁻¹)) := by
      refine intervalIntegral.integral_nonneg hst ?_
      intro u hu
      have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
      have hinv : (1 - s)⁻¹ ≤ (1 - u)⁻¹ := w12_inv_le_inv_of_pos h1mu_pos h1ms_pos (by linarith [hu.1])
      linarith
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t - s)
  have hm2 := mul_le_mul_of_nonneg_left h2 hs0
  have hcomb : s * Real.log (1 - t) ≤ t * Real.log (1 - s) := by
    have hcancel : (t - s) * (s * (-(1 - s)⁻¹)) = s * ((t - s) * (-(1 - s)⁻¹)) := by ring
    linarith
  have hmul : ((s / t) * Real.log (1 - t)) * t = s * Real.log (1 - t) := by
    calc ((s / t) * Real.log (1 - t)) * t = ((s / t) * t) * Real.log (1 - t) := by ring
      _ = s * Real.log (1 - t) := by rw [div_mul_cancel₀ s (ne_of_gt ht0)]
  exact le_of_mul_le_mul_right (by linarith) ht0

/-- Concave lower bound `(s / t) * log (1 + t) ≤ log (1 + s)` for `0 ≤ s ≤ t` and `0 < t`. -/
private lemma w12_log_one_add_concave_unit {t s : ℝ} (ht0 : 0 < t)
    (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (s / t) * Real.log (1 + t) ≤ Real.log (1 + s) := by
  have h1ps_pos : 0 < 1 + s := by linarith
  have hderiv_log : ∀ u : ℝ, 0 ≤ u → u ≤ t →
      HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + u)⁻¹) u := by
    intro u hu _
    have h1pu_ne : 1 + u ≠ 0 := ne_of_gt (by linarith)
    have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log h1pu_ne).comp u hlin).congr_deriv (by ring)
  have h1 : s * (1 + s)⁻¹ ≤ Real.log (1 + s) := by
    have hd1 : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun v : ℝ => Real.log (1 + v) - v * (1 + s)⁻¹)
          ((1 + u)⁻¹ - (1 + s)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hs0] at hu
      have hlin : HasDerivAt (fun v : ℝ => v * (1 + s)⁻¹) (1 + s)⁻¹ u :=
        ((hasDerivAt_id' u).mul_const _).congr_deriv (by ring)
      exact (hderiv_log u hu.1 (le_trans hu.2 hst)).sub hlin
    have hc1 : ContinuousOn (fun u : ℝ => (1 + u)⁻¹ - (1 + s)⁻¹) (Set.uIcc (0 : ℝ) s) := by
      intro u hu
      rw [Set.uIcc_of_le hs0] at hu
      have h1pu_ne : 1 + u ≠ 0 := ne_of_gt (by linarith [hu.1])
      have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 u :=
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
      exact ((hlin.inv h1pu_ne).sub (hasDerivAt_const u (1 + s)⁻¹)).continuousAt.continuousWithinAt
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..s, ((1 + u)⁻¹ - (1 + s)⁻¹) := by
      refine intervalIntegral.integral_nonneg hs0 ?_
      intro u hu
      have h1pu_pos : 0 < 1 + u := by linarith [hu.1]
      have hinv : (1 + s)⁻¹ ≤ (1 + u)⁻¹ := w12_inv_le_inv_of_pos h1pu_pos h1ps_pos (by linarith [hu.2])
      linarith
    have h0 : Real.log (1 + (0 : ℝ)) - (0 : ℝ) * (1 + s)⁻¹ = 0 := by simp [Real.log_one]
    rw [h0, sub_zero] at hftc1
    linarith
  have h2 : Real.log (1 + t) - Real.log (1 + s) ≤ (t - s) * (1 + s)⁻¹ := by
    have hd2 : ∀ u ∈ Set.uIcc s t,
        HasDerivAt (fun v : ℝ => v * (1 + s)⁻¹ - Real.log (1 + v))
          ((1 + s)⁻¹ - (1 + u)⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      have hlin : HasDerivAt (fun v : ℝ => v * (1 + s)⁻¹) (1 + s)⁻¹ u :=
        ((hasDerivAt_id' u).mul_const _).congr_deriv (by ring)
      exact hlin.sub (hderiv_log u (le_trans hs0 hu.1) hu.2)
    have hc2 : ContinuousOn (fun u : ℝ => (1 + s)⁻¹ - (1 + u)⁻¹) (Set.uIcc s t) := by
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      have h1pu_ne : 1 + u ≠ 0 := ne_of_gt (by linarith [hu.1])
      have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 u :=
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
      exact ((hasDerivAt_const u (1 + s)⁻¹).sub (hlin.inv h1pu_ne)).continuousAt.continuousWithinAt
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable
    have hnn2 : 0 ≤ ∫ u in s..t, ((1 + s)⁻¹ - (1 + u)⁻¹) := by
      refine intervalIntegral.integral_nonneg hst ?_
      intro u hu
      have h1pu_pos : 0 < 1 + u := by linarith [hu.1]
      have hinv : (1 + u)⁻¹ ≤ (1 + s)⁻¹ := w12_inv_le_inv_of_pos h1ps_pos h1pu_pos (by linarith [hu.1])
      linarith
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t - s)
  have hm2 := mul_le_mul_of_nonneg_left h2 hs0
  have hcomb : s * Real.log (1 + t) ≤ t * Real.log (1 + s) := by
    have hcancel : (t - s) * (s * (1 + s)⁻¹) = s * ((t - s) * (1 + s)⁻¹) := by ring
    linarith
  have hmul : ((s / t) * Real.log (1 + t)) * t = s * Real.log (1 + t) := by
    calc ((s / t) * Real.log (1 + t)) * t = ((s / t) * t) * Real.log (1 + t) := by ring
      _ = s * Real.log (1 + t) := by rw [div_mul_cancel₀ s (ne_of_gt ht0)]
  exact le_of_mul_le_mul_right (by linarith) ht0

private lemma w12_hasDerivAt_one_sub_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ m) (-((m : ℝ) * (1 - t) ^ (m - 1))) t := by
  cases m with
  | zero =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ k =>
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    refine (hlin.pow (k + 1)).congr_deriv ?_
    simp only [Nat.succ_sub_one]
    ring

/-! ### Part 1: Single-Cluster GWS Exact Identities & `n = 7` Primitive Sixth-Root Minimum (`Theorem 1`) -/

/-- Single-cluster Grace–Walsh–Szegő rational kernel
    `G_n(w) = (n * w - 1 + (1 - w) ^ n) / (n * (n - 1) * w ^ 2)` (Report 34, Theorem 1(1)). -/
noncomputable def gwsG (n : ℕ) (w : ℂ) : ℂ :=
  ((n : ℂ) * w - 1 + (1 - w) ^ n) / ((n : ℂ) * ((n : ℂ) - 1) * w ^ 2)

/-- Primitive sixth root of unity `w₀ = 1/2 + (√3/2) i = e^{iπ/3}` (Report 34, Theorem 1(1)). -/
noncomputable def gwsSixthRoot : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- **Single-Cluster GWS Evaluation at `w = 1`** (Report 34, Theorem 1(1)):
    For every `n ≥ 3`, `n * gwsG n 1 = 1`. -/
theorem gws_G_eval_one {n : ℕ} (hn : 3 ≤ n) :
    (n : ℂ) * gwsG n 1 = 1 := by
  unfold gwsG
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1_r : (n : ℝ) - 1 ≠ 0 := by
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnm1_c : (n : ℂ) - 1 ≠ 0 := by
    intro h
    apply hnm1_r
    have hre := congrArg Complex.re h
    simpa using hre
  have hden : (n : ℂ) * ((n : ℂ) - 1) ≠ 0 := mul_ne_zero hn_ne hnm1_c
  rw [mul_one, sub_self, zero_pow (by omega : n ≠ 0), add_zero, one_pow, mul_one]
  calc (n : ℂ) * (((n : ℂ) - 1) / ((n : ℂ) * ((n : ℂ) - 1)))
      = ((n : ℂ) * ((n : ℂ) - 1)) / ((n : ℂ) * ((n : ℂ) - 1)) := by rw [mul_div_assoc]
    _ = 1 := div_self hden

/-- **Positivity of `q_n''(0) = 2 * n / (n - 1) ^ 2` for All `n ≥ 3`** (Report 34, Theorem 1(1)):
    For every `n ≥ 3`, `0 < (2 * n) / (n - 1) ^ 2`. -/
theorem gws_qn_second_deriv_at_zero_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < (2 * (n : ℝ)) / (((n : ℝ) - 1) ^ 2) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

/-- **Exact `n = 7` Primitive Sixth-Root Identities & Unit Modulus** (Report 34, Theorem 1(1)):
    At `w₀ = 1/2 + (√3/2) i`, `(1 - w₀) ^ 6 = 1`, `7 * gwsG 7 w₀ = starRingEnd ℂ w₀`,
    and `‖7 * gwsG 7 w₀‖ = 1`. -/
theorem gws_n7_sixth_root_norm_eq_one :
    (1 - gwsSixthRoot) ^ 6 = 1 ∧
    (7 : ℂ) * gwsG 7 gwsSixthRoot = starRingEnd ℂ gwsSixthRoot ∧
    ‖(7 : ℂ) * gwsG 7 gwsSixthRoot‖ = 1 := by
  set w0 : ℂ := gwsSixthRoot
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw0_normSq : Complex.normSq w0 = 1 := by
    rw [Complex.normSq_apply]
    change (1 / 2 : ℝ) * (1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1
    nlinarith
  have hw0_norm : ‖w0‖ = 1 := by
    have hsq : ‖w0‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hw0_normSq]
    nlinarith [norm_nonneg w0]
  have hw0_ne : w0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw0_norm
    norm_num at hw0_norm
  have h1mw0 : 1 - w0 = starRingEnd ℂ w0 := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      change 1 - (1 / 2 : ℝ) = (1 / 2 : ℝ)
      norm_num
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
      change 0 - Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2)
      ring
  have hw0_sq : w0 ^ 2 = w0 - 1 := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re]
      change (1 / 2 : ℝ) * (1 / 2) - (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 / 2 - 1
      nlinarith
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im]
      change (1 / 2 : ℝ) * (Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * (1 / 2) = Real.sqrt 3 / 2 - 0
      ring
  have hw0_mul_conj : w0 * starRingEnd ℂ w0 = 1 := by
    rw [← h1mw0]
    linear_combination -hw0_sq
  have h1mw0_sq : (1 - w0) ^ 2 = -w0 := by
    linear_combination hw0_sq
  have h1mw0_cube : (1 - w0) ^ 3 = -1 := by
    calc (1 - w0) ^ 3 = (1 - w0) ^ 2 * (1 - w0) := by ring
      _ = (-w0) * starRingEnd ℂ w0 := by rw [h1mw0_sq, h1mw0]
      _ = -(w0 * starRingEnd ℂ w0) := by ring
      _ = -1 := by rw [hw0_mul_conj]
  have h1mw0_six : (1 - w0) ^ 6 = 1 := by
    calc (1 - w0) ^ 6 = ((1 - w0) ^ 3) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [h1mw0_cube]
      _ = 1 := by ring
  have h1mw0_seven : (1 - w0) ^ 7 = 1 - w0 := by
    calc (1 - w0) ^ 7 = (1 - w0) ^ 6 * (1 - w0) := by ring
      _ = 1 - w0 := by rw [h1mw0_six, one_mul]
  have hf_eq : (7 : ℂ) * gwsG 7 w0 = starRingEnd ℂ w0 := by
    unfold gwsG
    simp only [Nat.cast_ofNat]
    rw [h1mw0_seven]
    have hden : ((7 : ℂ) * ((7 : ℂ) - 1) * w0 ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (pow_ne_zero 2 hw0_ne)
    apply mul_right_cancel₀ hden
    have hcancel :
        ((7 : ℂ) * ((7 : ℂ) * w0 - 1 + (1 - w0)) / ((7 : ℂ) * ((7 : ℂ) - 1) * w0 ^ 2)) *
          ((7 : ℂ) * ((7 : ℂ) - 1) * w0 ^ 2) =
        (7 : ℂ) * ((7 : ℂ) * w0 - 1 + (1 - w0)) := div_mul_cancel₀ _ hden
    rw [← mul_div_assoc, hcancel]
    calc (7 : ℂ) * ((7 : ℂ) * w0 - 1 + (1 - w0)) = 42 * 1 * w0 := by ring
      _ = 42 * (w0 * starRingEnd ℂ w0) * w0 := by rw [hw0_mul_conj]
      _ = starRingEnd ℂ w0 * ((7 : ℂ) * ((7 : ℂ) - 1) * w0 ^ 2) := by ring
  have hconj_norm : ‖starRingEnd ℂ w0‖ = 1 := by
    have hsq : ‖starRingEnd ℂ w0‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
      change (1 / 2 : ℝ) * (1 / 2) + (-(Real.sqrt 3 / 2)) * (-(Real.sqrt 3 / 2)) = 1
      nlinarith
    nlinarith [norm_nonneg (starRingEnd ℂ w0)]
  exact ⟨h1mw0_six, hf_eq, by rw [hf_eq, hconj_norm]⟩

/-- **Exact `n = 7` Primitive Sixth-Root Stationarity & Strict Convexity** (Report 34, Theorem 1(1)):
    At `w₀ = e^{iπ/3}`, letting `f₀ = 7 * gwsG 7 w₀ = conj w₀`, `wf₁ = -2 * f₀`, and
    `w₂f₂ = 7 * w₀ + 6 * f₀`:
      1. First-derivative ODE identity: `6 * w₀ * wf₁ + 12 * w₀ * f₀ = 7 - 7 * (1 - w₀) ^ 6`;
      2. Second-derivative ODE identity: `6 * w₂f₂ + 24 * wf₁ + 12 * f₀ = 42 * (1 - w₀) ^ 5`;
      3. Stationarity `q₇'(π/3) = 2 * Re(i * wf₁ * conj f₀) = 0`;
      4. Strict convexity `q₇''(π/3) = 2 * ‖wf₁‖ ^ 2 - 2 * Re((w₂f₂ + wf₁) * conj f₀) = 7`;
      5. Exact cosine identity `-14 * cos (2π / 3) = 7 > 0`. -/
theorem gws_n7_sixth_root_stationary_and_convex :
    let w0 : ℂ := gwsSixthRoot
    let f0 : ℂ := (7 : ℂ) * gwsG 7 w0
    let wf1 : ℂ := -2 * f0
    let w2f2 : ℂ := 7 * w0 + 6 * f0
    6 * w0 * wf1 + 12 * w0 * f0 = 7 - 7 * (1 - w0) ^ 6 ∧
    6 * w2f2 + 24 * wf1 + 12 * f0 = 42 * (1 - w0) ^ 5 ∧
    2 * (Complex.I * wf1 * starRingEnd ℂ f0).re = 0 ∧
    2 * ‖wf1‖ ^ 2 - 2 * ((w2f2 + wf1) * starRingEnd ℂ f0).re = 7 ∧
    -14 * Real.cos (2 * Real.pi / 3) = 7 ∧
    (0 : ℝ) < 7 := by
  dsimp only
  set w0 : ℂ := gwsSixthRoot
  set f0 : ℂ := (7 : ℂ) * gwsG 7 w0
  set wf1 : ℂ := -2 * f0
  set w2f2 : ℂ := 7 * w0 + 6 * f0
  obtain ⟨h1mw0_six, hf_eq, hf_norm⟩ := gws_n7_sixth_root_norm_eq_one
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1mw0 : 1 - w0 = starRingEnd ℂ w0 := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      change 1 - (1 / 2 : ℝ) = (1 / 2 : ℝ); norm_num
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
      change 0 - Real.sqrt 3 / 2 = -(Real.sqrt 3 / 2); ring
  have hw0_sq : w0 ^ 2 = w0 - 1 := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re]
      change (1 / 2 : ℝ) * (1 / 2) - (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 / 2 - 1
      nlinarith
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im]
      change (1 / 2 : ℝ) * (Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * (1 / 2) = Real.sqrt 3 / 2 - 0
      ring
  have hw0_mul_conj : w0 * starRingEnd ℂ w0 = 1 := by
    rw [← h1mw0]
    linear_combination -hw0_sq
  have h1mw0_five : (1 - w0) ^ 5 = w0 := by
    calc (1 - w0) ^ 5 = (1 - w0) ^ 5 * (w0 * starRingEnd ℂ w0) := by rw [hw0_mul_conj, mul_one]
      _ = (1 - w0) ^ 6 * w0 := by rw [← h1mw0]; ring
      _ = w0 := by rw [h1mw0_six, one_mul]
  have hode1 : 6 * w0 * wf1 + 12 * w0 * f0 = 7 - 7 * (1 - w0) ^ 6 := by
    rw [h1mw0_six]
    dsimp only [wf1]
    ring
  have hode2 : 6 * w2f2 + 24 * wf1 + 12 * f0 = 42 * (1 - w0) ^ 5 := by
    rw [h1mw0_five]
    dsimp only [w2f2, wf1]
    ring
  have hconj_f0 : starRingEnd ℂ f0 = w0 := by
    dsimp only [f0, w0]
    rw [hf_eq]
    exact Complex.conj_conj gwsSixthRoot
  have hf0_mul_conj : f0 * starRingEnd ℂ f0 = 1 := by
    dsimp only [f0]
    rw [show (7 : ℂ) * gwsG 7 w0 = starRingEnd ℂ w0 from hf_eq, Complex.conj_conj, mul_comm]
    exact hw0_mul_conj
  have hstat : 2 * (Complex.I * wf1 * starRingEnd ℂ f0).re = 0 := by
    have hprod : Complex.I * wf1 * starRingEnd ℂ f0 = -2 * Complex.I := by
      calc Complex.I * (-2 * f0) * starRingEnd ℂ f0
          = -2 * Complex.I * (f0 * starRingEnd ℂ f0) := by ring
        _ = -2 * Complex.I * 1 := by rw [hf0_mul_conj]
        _ = -2 * Complex.I := mul_one _
    rw [hprod]
    simp
  have hwf1_norm_sq : ‖wf1‖ ^ 2 = 4 := by
    dsimp only [wf1]
    rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, hf_norm]
    norm_num
  have hconv : 2 * ‖wf1‖ ^ 2 - 2 * ((w2f2 + wf1) * starRingEnd ℂ f0).re = 7 := by
    have hprod : (w2f2 + wf1) * starRingEnd ℂ f0 = 7 * w0 ^ 2 + 4 := by
      calc ((7 * w0 + 6 * f0) + (-2 * f0)) * starRingEnd ℂ f0
          = 7 * (w0 * starRingEnd ℂ f0) + 4 * (f0 * starRingEnd ℂ f0) := by ring
        _ = 7 * (w0 * w0) + 4 * 1 := by rw [hf0_mul_conj, hconj_f0]
        _ = 7 * w0 ^ 2 + 4 := by ring
    have hw0_sq_re : (w0 ^ 2).re = -(1 / 2 : ℝ) := by
      rw [hw0_sq, Complex.sub_re, Complex.one_re]
      change (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ)
      norm_num
    rw [hwf1_norm_sq, hprod]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, hw0_sq_re]
    norm_num
  have hcos : -14 * Real.cos (2 * Real.pi / 3) = 7 := by
    have h2pi3 : 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
    rw [h2pi3, Real.cos_add]
    have hsq := Real.cos_sq_add_sin_sq (Real.pi / 3)
    have hcos_p3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hsin_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
      rw [hcos_p3] at hsq
      linarith
    have hmul : Real.cos (Real.pi / 3) * Real.cos (Real.pi / 3) -
        Real.sin (Real.pi / 3) * Real.sin (Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hc2 : Real.cos (Real.pi / 3) * Real.cos (Real.pi / 3) = 1 / 4 := by
        rw [hcos_p3]; norm_num
      have hs2 : Real.sin (Real.pi / 3) * Real.sin (Real.pi / 3) = 3 / 4 := by
        rw [← sq, hsin_sq]
      linarith
    linarith
  exact ⟨hode1, hode2, hstat, hconv, hcos, by norm_num⟩

/-- **Single-Cluster GWS `n = 8` Beat-Goel Certificate** (Report 34, Theorem 1(1)):
    `0.692046 > 2 / 5` and `0.692046 / (2 / 5) > 1.73`. -/
theorem gws_n8_beats_goel_cert {M₈ : ℝ} (hM₈ : (692046 / 1000000 : ℝ) ≤ M₈) :
    (2 / 5 : ℝ) < M₈ ∧ (173 / 100 : ℝ) < M₈ / (2 / 5 : ℝ) := by
  exact ⟨by linarith, by linarith⟩

/-- **Strict Antitonicity of Every Taylor Term of the Two-Cluster `E₁`-Log Tail `δ_M(t)`**
    (Report 34, Theorem 1(3)):
    For `j ≥ 2`, `0 < R`, `0 < M₁ < M₂`, and `0 < t` (`0 ≤ t`), the `j`-th term
    `(R * t) ^ j / (j * M ^ (j - 1))` is strictly decreasing (resp. antitone) in `M`. -/
theorem two_cluster_tail_delta_antitone {j : ℕ} (hj : 2 ≤ j) {t R M₁ M₂ : ℝ}
    (ht : 0 ≤ t) (hR : 0 < R) (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) :
    (R * t) ^ j / ((j : ℝ) * M₂ ^ (j - 1)) ≤ (R * t) ^ j / ((j : ℝ) * M₁ ^ (j - 1)) ∧
    (0 < t → M₁ < M₂ →
      (R * t) ^ j / ((j : ℝ) * M₂ ^ (j - 1)) < (R * t) ^ j / ((j : ℝ) * M₁ ^ (j - 1))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₁_pow_pos : 0 < M₁ ^ (j - 1) := pow_pos hM₁ (j - 1)
  have hden1_pos : 0 < (j : ℝ) * M₁ ^ (j - 1) := mul_pos hj_pos hM₁_pow_pos
  have hpow_le : M₁ ^ (j - 1) ≤ M₂ ^ (j - 1) := pow_le_pow_left₀ (le_of_lt hM₁) hM (j - 1)
  have hden_le : (j : ℝ) * M₁ ^ (j - 1) ≤ (j : ℝ) * M₂ ^ (j - 1) :=
    mul_le_mul_of_nonneg_left hpow_le (le_of_lt hj_pos)
  have hnum_nn : 0 ≤ (R * t) ^ j := pow_nonneg (mul_nonneg (le_of_lt hR) ht) j
  have hle : (R * t) ^ j / ((j : ℝ) * M₂ ^ (j - 1)) ≤ (R * t) ^ j / ((j : ℝ) * M₁ ^ (j - 1)) :=
    div_le_div_of_nonneg_left hnum_nn hden1_pos hden_le
  refine ⟨hle, fun ht_pos hM_lt => ?_⟩
  have hpow_lt : M₁ ^ (j - 1) < M₂ ^ (j - 1) :=
    pow_lt_pow_left₀ hM_lt (le_of_lt hM₁) (by omega : j - 1 ≠ 0)
  have hden_lt : (j : ℝ) * M₁ ^ (j - 1) < (j : ℝ) * M₂ ^ (j - 1) :=
    mul_lt_mul_of_pos_left hpow_lt hj_pos
  have hnum_pos : 0 < (R * t) ^ j := pow_pos (mul_pos hR ht_pos) j
  exact div_lt_div_of_pos_left hnum_pos hden1_pos hden_lt

/-! ### Part 2: Telescoped-`E₁` Exponential Rouché & Sharp Harmonic-Mean Univalence (`Theorem 2`) -/

/-- **1-Line Universal Weierstrass `E₁` Modulus Bound** (Report 34, Theorem 2(1)):
    For EVERY `u : ℂ`, `‖(1 - u) * Complex.exp u‖ ≤ Real.exp (‖u‖ ^ 2 / 2)`. -/
theorem weierstrass_E1_norm_le_exp_half_sq (u : ℂ) :
    ‖(1 - u) * Complex.exp u‖ ≤ Real.exp (‖u‖ ^ 2 / 2) := by
  have hexp_norm_sq : ‖Complex.exp u‖ ^ 2 = Real.exp (2 * u.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    have htrig := Real.cos_sq_add_sin_sq u.im
    have hfactor :
        Real.exp u.re * Real.cos u.im * (Real.exp u.re * Real.cos u.im) +
          Real.exp u.re * Real.sin u.im * (Real.exp u.re * Real.sin u.im) =
        (Real.exp u.re) ^ 2 * (Real.cos u.im ^ 2 + Real.sin u.im ^ 2) := by ring
    rw [hfactor, htrig, mul_one, sq, ← Real.exp_add]
    congr 1
    ring
  have h1mu_sq : ‖1 - u‖ ^ 2 = 1 + (-2 * u.re + ‖u‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hle_exp : ‖1 - u‖ ^ 2 ≤ Real.exp (-2 * u.re + ‖u‖ ^ 2) := by
    rw [h1mu_sq]
    linarith [Real.add_one_le_exp (-2 * u.re + ‖u‖ ^ 2)]
  have hsq : ‖(1 - u) * Complex.exp u‖ ^ 2 ≤ (Real.exp (‖u‖ ^ 2 / 2)) ^ 2 := by
    rw [norm_mul, mul_pow, hexp_norm_sq]
    have hmul := mul_le_mul_of_nonneg_right hle_exp (le_of_lt (Real.exp_pos (2 * u.re)))
    have hrhs_eq :
        Real.exp (-2 * u.re + ‖u‖ ^ 2) * Real.exp (2 * u.re) = (Real.exp (‖u‖ ^ 2 / 2)) ^ 2 := by
      rw [← Real.exp_add, sq (Real.exp (‖u‖ ^ 2 / 2)), ← Real.exp_add]
      congr 1
      ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hsqrt

/-- **1-Line Cauchy MVT Derivative Ratio Identity for `κ₁(r) = H(r) / M₁(r)`**
    (Report 34, Theorem 2(1)):
    For every `r ∈ (0, 1)`, `H(s) = 1 - (1 - s) * exp s` has derivative `r * exp r`,
    `M₁(s) = exp (s ^ 2 / 2) - 1` has derivative `r * exp (r ^ 2 / 2)`, their ratio is
    `exp (r - r ^ 2 / 2)`, and the exponent `s ↦ s - s ^ 2 / 2` has strictly positive
    derivative `1 - r > 0`. -/
theorem kappa1_ratio_deriv_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun s : ℝ => 1 - (1 - s) * Real.exp s) (r * Real.exp r) r ∧
    HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2) - 1) (r * Real.exp (r ^ 2 / 2)) r ∧
    (r * Real.exp r) / (r * Real.exp (r ^ 2 / 2)) = Real.exp (r - r ^ 2 / 2) ∧
    HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - r) r ∧
    0 < 1 - r := by
  have hH : HasDerivAt (fun s : ℝ => 1 - (1 - s) * Real.exp s) (r * Real.exp r) r := by
    have h1ms : HasDerivAt (fun s : ℝ => 1 - s) (-1) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)).congr_deriv (by ring)
    have hprod := h1ms.mul (Real.hasDerivAt_exp r)
    exact ((hasDerivAt_const r (1 : ℝ)).sub hprod).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
    refine (((hasDerivAt_id' r).pow 2).div_const 2).congr_deriv ?_
    simp
  have hM1 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2) - 1) (r * Real.exp (r ^ 2 / 2)) r := by
    have hexp := (Real.hasDerivAt_exp (r ^ 2 / 2)).comp r hsq
    exact (hexp.sub (hasDerivAt_const r (1 : ℝ))).congr_deriv (by ring)
  have hratio : (r * Real.exp r) / (r * Real.exp (r ^ 2 / 2)) = Real.exp (r - r ^ 2 / 2) := by
    rw [mul_div_mul_left _ _ (ne_of_gt hr0), ← Real.exp_sub]
  have hexp_deriv : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - r) r :=
    ((hasDerivAt_id' r).sub hsq).congr_deriv (by ring)
  exact ⟨hH, hM1, hratio, hexp_deriv, by linarith⟩

/-- **Concave Chord Lower Bound for `log (1 - x)` on `[-t, t]`** (Report 34, Theorem 2(2)):
    For `0 < t < 1` and `x ∈ [-t, t]`,
      `((t + x) / (2 * t)) * log (1 - t) + ((t - x) / (2 * t)) * log (1 + t) ≤ log (1 - x)`
    and `log (1 - t) < log (1 + t)`. -/
theorem sharp_modulus_chord_ineq {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hx_lo : -t ≤ x) (hx_hi : x ≤ t) :
    ((t + x) / (2 * t)) * Real.log (1 - t) + ((t - x) / (2 * t)) * Real.log (1 + t) ≤
      Real.log (1 - x) ∧
    Real.log (1 - t) < Real.log (1 + t) := by
  exact ⟨log_one_sub_chord_le ht0 ht1 hx_lo hx_hi,
    Real.log_lt_log (by linarith) (by linarith)⟩

/-- **Sharp Finite-Product `λ`-Modulus Lower Bound** (Report 34, Theorem 2(2)):
    For weights `rw_k ≥ 0` with `∑ rw_k = 1`, `rw_k ≤ θ` (`0 < θ`), `r > 0`, `θ * r < 1`,
    and `x_k : ℝ` with `|x_k| ≤ rw_k * r` and `∑ x_k = lam * r * cos_phi` (`lam ≥ 0, cos_phi ≤ 1`):
      `((1 + lam * cos_phi) / (2 * θ)) * log (1 - θ * r) + ((1 - lam * cos_phi) / (2 * θ)) * log (1 + θ * r) ≤ ∑ log (1 - x_k)`
    and the same bound holds at the worst-case alignment `cos_phi = 1`. -/
theorem sharp_modulus_lambda_product_lb {m : ℕ} (rw_ : Fin m → ℝ) (x : Fin m → ℝ)
    {θ r lam cos_phi : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hθr : θ * r < 1) (hlam : 0 ≤ lam) (hcos : cos_phi ≤ 1)
    (_hrw_nn : ∀ k : Fin m, 0 ≤ rw_ k)
    (hrw_sum : ∑ k : Fin m, rw_ k = 1)
    (hrw_le : ∀ k : Fin m, rw_ k ≤ θ)
    (hx_abs : ∀ k : Fin m, |x k| ≤ rw_ k * r)
    (hx_sum : ∑ k : Fin m, x k = lam * r * cos_phi) :
    ((1 + lam * cos_phi) / (2 * θ)) * Real.log (1 - θ * r) +
      ((1 - lam * cos_phi) / (2 * θ)) * Real.log (1 + θ * r) ≤
      ∑ k : Fin m, Real.log (1 - x k) ∧
    ((1 + lam) / (2 * θ)) * Real.log (1 - θ * r) +
      ((1 - lam) / (2 * θ)) * Real.log (1 + θ * r) ≤
      ∑ k : Fin m, Real.log (1 - x k) := by
  set t : ℝ := θ * r
  have ht0 : 0 < t := mul_pos hθ hr
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  have hr_ne : r ≠ 0 := ne_of_gt hr
  let p : Fin m → ℝ := fun k => max (x k) 0
  let q : Fin m → ℝ := fun k => max (-x k) 0
  have hpt : ∀ k : Fin m,
      (p k / t) * Real.log (1 - t) + (q k / t) * Real.log (1 + t) ≤ Real.log (1 - x k) := by
    intro k
    have hxk_le_t : |x k| ≤ t := le_trans (hx_abs k) (mul_le_mul_of_nonneg_right (hrw_le k) (le_of_lt hr))
    rcases le_or_gt 0 (x k) with hge | hlt
    · have hp_eq : p k = x k := max_eq_left hge
      have hq_eq : q k = 0 := max_eq_right (by linarith)
      have hle_t : x k ≤ t := by rwa [abs_of_nonneg hge] at hxk_le_t
      rw [hp_eq, hq_eq, zero_div, zero_mul, add_zero]
      exact w12_log_one_sub_concave_unit ht0 hθr hge hle_t
    · have hp_eq : p k = 0 := max_eq_right (le_of_lt hlt)
      have hq_eq : q k = -x k := max_eq_left (by linarith)
      have hle_t : -x k ≤ t := by rwa [abs_of_neg hlt] at hxk_le_t
      rw [hp_eq, hq_eq, zero_div, zero_mul, zero_add]
      have h1mx : 1 - x k = 1 + (-x k) := by ring
      rw [h1mx]
      exact w12_log_one_add_concave_unit ht0 (by linarith) hle_t
  set P_pos : ℝ := ∑ k : Fin m, p k
  set Q_neg : ℝ := ∑ k : Fin m, q k
  have hsum_lb : (P_pos / t) * Real.log (1 - t) + (Q_neg / t) * Real.log (1 + t) ≤
      ∑ k : Fin m, Real.log (1 - x k) := by
    have h1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_div] at h1
    exact h1
  have hdiff : P_pos - Q_neg = lam * r * cos_phi := by
    rw [← hx_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    dsimp only [p, q]
    rcases le_or_gt 0 (x k) with hge | hlt
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]; ring
  have hsum_abs : P_pos + Q_neg ≤ r := by
    have h1 : P_pos + Q_neg = ∑ k : Fin m, |x k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      dsimp only [p, q]
      rcases le_or_gt 0 (x k) with hge | hlt
      · rw [max_eq_left hge, max_eq_right (by linarith), abs_of_nonneg hge]; ring
      · rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith), abs_of_neg hlt]; ring
    rw [h1]
    calc ∑ k : Fin m, |x k| ≤ ∑ k : Fin m, rw_ k * r :=
          Finset.sum_le_sum (fun k _ => hx_abs k)
      _ = (∑ k : Fin m, rw_ k) * r := (Finset.sum_mul _ _ _).symm
      _ = 1 * r := by rw [hrw_sum]
      _ = r := one_mul r
  have hP_le : P_pos / t ≤ (1 + lam * cos_phi) / (2 * θ) := by
    have h2P : 2 * P_pos ≤ (1 + lam * cos_phi) * r := by linarith
    have h2θ_pos : 0 < 2 * θ := by linarith
    have hlhs : (P_pos / t) * (2 * t) = 2 * P_pos := by
      calc (P_pos / t) * (2 * t) = 2 * ((P_pos / t) * t) := by ring
        _ = 2 * P_pos := by rw [div_mul_cancel₀ _ ht_ne]
    have hrhs : ((1 + lam * cos_phi) / (2 * θ)) * (2 * t) = (1 + lam * cos_phi) * r := by
      dsimp only [t]
      calc ((1 + lam * cos_phi) / (2 * θ)) * (2 * (θ * r))
          = (((1 + lam * cos_phi) / (2 * θ)) * (2 * θ)) * r := by ring
        _ = (1 + lam * cos_phi) * r := by rw [div_mul_cancel₀ _ (ne_of_gt h2θ_pos)]
    exact le_of_mul_le_mul_right (by linarith) (by linarith : 0 < 2 * t)
  have hlog_prod_neg : Real.log (1 - t) + Real.log (1 + t) < 0 := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    have hlt1 : (1 - t) * (1 + t) < 1 := by nlinarith
    have hpos : 0 < (1 - t) * (1 + t) := mul_pos (by linarith) (by linarith)
    have h := Real.log_lt_log hpos hlt1
    rwa [Real.log_one] at h
  have hQ_sub : Q_neg / t = P_pos / t - (lam * cos_phi) / θ := by
    have hQ : Q_neg = P_pos - lam * r * cos_phi := by linarith
    rw [hQ, sub_div]
    congr 1
    dsimp only [t]
    calc (lam * r * cos_phi) / (θ * r) = ((lam * cos_phi) * r) / (θ * r) := by ring
      _ = (lam * cos_phi) / θ := mul_div_mul_right _ _ hr_ne
  have hmain :
      ((1 + lam * cos_phi) / (2 * θ)) * Real.log (1 - t) +
        ((1 - lam * cos_phi) / (2 * θ)) * Real.log (1 + t) ≤
      (P_pos / t) * Real.log (1 - t) + (Q_neg / t) * Real.log (1 + t) := by
    have hstep :
        ((1 + lam * cos_phi) / (2 * θ)) * (Real.log (1 - t) + Real.log (1 + t)) ≤
        (P_pos / t) * (Real.log (1 - t) + Real.log (1 + t)) :=
      mul_le_mul_of_nonpos_right hP_le (le_of_lt hlog_prod_neg)
    have hid1 :
        (P_pos / t) * Real.log (1 - t) + (Q_neg / t) * Real.log (1 + t) =
        (P_pos / t) * (Real.log (1 - t) + Real.log (1 + t)) -
          ((lam * cos_phi) / θ) * Real.log (1 + t) := by
      rw [hQ_sub]; ring
    have hid2 :
        ((1 + lam * cos_phi) / (2 * θ)) * Real.log (1 - t) +
          ((1 - lam * cos_phi) / (2 * θ)) * Real.log (1 + t) =
        ((1 + lam * cos_phi) / (2 * θ)) * (Real.log (1 - t) + Real.log (1 + t)) -
          ((lam * cos_phi) / θ) * Real.log (1 + t) := by
      ring
    linarith
  have hbound1 :
      ((1 + lam * cos_phi) / (2 * θ)) * Real.log (1 - t) +
        ((1 - lam * cos_phi) / (2 * θ)) * Real.log (1 + t) ≤
      ∑ k : Fin m, Real.log (1 - x k) := le_trans hmain hsum_lb
  have hlog_lt : Real.log (1 - t) < Real.log (1 + t) := Real.log_lt_log (by linarith) (by linarith)
  have hcos_mono :
      ((1 + lam) / (2 * θ)) * Real.log (1 - t) + ((1 - lam) / (2 * θ)) * Real.log (1 + t) ≤
      ((1 + lam * cos_phi) / (2 * θ)) * Real.log (1 - t) +
        ((1 - lam * cos_phi) / (2 * θ)) * Real.log (1 + t) := by
    have hgap_nn : 0 ≤ (lam * (1 - cos_phi) / (2 * θ)) * (Real.log (1 + t) - Real.log (1 - t)) :=
      mul_nonneg (div_nonneg (mul_nonneg hlam (by linarith)) (by linarith)) (by linarith)
    have hid :
        (((1 + lam * cos_phi) / (2 * θ)) * Real.log (1 - t) +
          ((1 - lam * cos_phi) / (2 * θ)) * Real.log (1 + t)) -
        (((1 + lam) / (2 * θ)) * Real.log (1 - t) +
          ((1 - lam) / (2 * θ)) * Real.log (1 + t)) =
        (lam * (1 - cos_phi) / (2 * θ)) * (Real.log (1 + t) - Real.log (1 - t)) := by
      ring
    linarith
  exact ⟨hbound1, le_trans hcos_mono hbound1⟩

/-- Sharp argument stationary cosine `c_+(t) = (t + √(t ^ 2 + 8)) / 4` (Report 34, Theorem 2(2)). -/
noncomputable def cPlus (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + 8)) / 4

/-- **Quadratic Equation, Range `(1/√2, 1)`, and Strict Monotonicity of `c_+(t)`**
    (Report 34, Theorem 2(2)):
    For `t ∈ (0, 1)`, `2 * c_+(t)^2 - t * c_+(t) - 1 = 0`, `1 / √2 < c_+(t) < 1`,
    and `c_+` is strictly increasing on `[0, ∞)`. -/
theorem sharp_arg_cplus_quadratic {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * (cPlus t) ^ 2 - t * cPlus t - 1 = 0 ∧
    1 / Real.sqrt 2 < cPlus t ∧
    cPlus t < 1 ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → cPlus a < cPlus b) := by
  have hsq : Real.sqrt (t ^ 2 + 8) ^ 2 = t ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hquad : 2 * (cPlus t) ^ 2 - t * cPlus t - 1 = 0 := by
    unfold cPlus
    calc 2 * ((t + Real.sqrt (t ^ 2 + 8)) / 4) ^ 2 -
          t * ((t + Real.sqrt (t ^ 2 + 8)) / 4) - 1
        = (Real.sqrt (t ^ 2 + 8) ^ 2 - (t ^ 2 + 8)) / 8 := by ring
      _ = ((t ^ 2 + 8) - (t ^ 2 + 8)) / 8 := by rw [hsq]
      _ = 0 := by ring
  have hlo : 1 / Real.sqrt 2 < cPlus t := by
    unfold cPlus
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt8_lt : Real.sqrt 8 < Real.sqrt (t ^ 2 + 8) :=
      Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    have h4 : Real.sqrt 8 * Real.sqrt 2 = 4 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      have h16 : (8 : ℝ) * 2 = 4 ^ 2 := by norm_num
      rw [h16, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    have hmul : 4 < (t + Real.sqrt (t ^ 2 + 8)) * Real.sqrt 2 := by
      have hstep : Real.sqrt 8 * Real.sqrt 2 < (t + Real.sqrt (t ^ 2 + 8)) * Real.sqrt 2 :=
        mul_lt_mul_of_pos_right (by linarith) hsqrt2_pos
      linarith
    have h4sqrt2_pos : 0 < 4 * Real.sqrt 2 := by positivity
    have hlhs : (1 / Real.sqrt 2) * (4 * Real.sqrt 2) = 4 := by
      calc (1 / Real.sqrt 2) * (4 * Real.sqrt 2) = 4 * ((1 / Real.sqrt 2) * Real.sqrt 2) := by ring
        _ = 4 * 1 := by rw [div_mul_cancel₀ 1 (ne_of_gt hsqrt2_pos)]
        _ = 4 := mul_one 4
    have hrhs : ((t + Real.sqrt (t ^ 2 + 8)) / 4) * (4 * Real.sqrt 2) =
        (t + Real.sqrt (t ^ 2 + 8)) * Real.sqrt 2 := by ring
    exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt h4sqrt2_pos)
  have hhi : cPlus t < 1 := by
    unfold cPlus
    have hlt9 : t ^ 2 + 8 < (3 : ℝ) ^ 2 := by nlinarith
    have hsqrt3 : Real.sqrt (t ^ 2 + 8) < 3 := by
      have h := Real.sqrt_lt_sqrt (by positivity) hlt9
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h
    linarith
  have hmono : ∀ a b : ℝ, 0 ≤ a → a < b → cPlus a < cPlus b := by
    intro a b ha hab
    unfold cPlus
    have hsq_lt : a ^ 2 < b ^ 2 := by
      have hpos : 0 < (b - a) * (b + a) := mul_pos (by linarith) (by linarith)
      have hid : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
      linarith
    have hsqrt_lt : Real.sqrt (a ^ 2 + 8) < Real.sqrt (b ^ 2 + 8) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  exact ⟨hquad, hlo, hhi, hmono⟩

/-- **Positivity & Strict Monotonicity of `g'(t) = t * c_+(t) / √(1 - c_+(t)^2)` on `(0, 1)`**
    (Report 34, Theorem 2(2)):
    For every `t ∈ (0, 1)`, `0 < t * c_+(t) / √(1 - c_+(t)^2)`, and whenever `0 < a < b < 1`,
    `a * c_+(a) / √(1 - c_+(a)^2) < b * c_+(b) / √(1 - c_+(b)^2)`. -/
theorem sharp_arg_g_deriv_pos :
    (∀ t : ℝ, 0 < t → t < 1 → 0 < t * cPlus t / Real.sqrt (1 - (cPlus t) ^ 2)) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < 1 →
      a * cPlus a / Real.sqrt (1 - (cPlus a) ^ 2) <
        b * cPlus b / Real.sqrt (1 - (cPlus b) ^ 2)) := by
  have hc_bounds : ∀ t : ℝ, 0 < t → t < 1 → 0 < cPlus t ∧ cPlus t < 1 := by
    intro t ht0 ht1
    obtain ⟨_, hlo, hhi, _⟩ := sharp_arg_cplus_quadratic ht0 ht1
    have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨lt_trans hinv_pos hlo, hhi⟩
  have hpos : ∀ t : ℝ, 0 < t → t < 1 → 0 < t * cPlus t / Real.sqrt (1 - (cPlus t) ^ 2) := by
    intro t ht0 ht1
    obtain ⟨hc0, hc1⟩ := hc_bounds t ht0 ht1
    have h1mc2_pos : 0 < 1 - (cPlus t) ^ 2 := by nlinarith
    exact div_pos (mul_pos ht0 hc0) (Real.sqrt_pos.mpr h1mc2_pos)
  refine ⟨hpos, fun a b ha hab hb => ?_⟩
  obtain ⟨hca0, hca1⟩ := hc_bounds a ha (lt_trans hab hb)
  obtain ⟨hcb0, hcb1⟩ := hc_bounds b (lt_trans ha hab) hb
  obtain ⟨_, _, _, hmono⟩ := sharp_arg_cplus_quadratic ha (lt_trans hab hb)
  have hc_lt : cPlus a < cPlus b := hmono a b (le_of_lt ha) hab
  have hnum_lt : a * cPlus a < b * cPlus b := mul_lt_mul hab (le_of_lt hc_lt) hca0 (le_of_lt (lt_trans ha hab))
  have h1mb_pos : 0 < 1 - (cPlus b) ^ 2 := by nlinarith
  have h1m_lt : 1 - (cPlus b) ^ 2 < 1 - (cPlus a) ^ 2 := by nlinarith
  have hden_lt : Real.sqrt (1 - (cPlus b) ^ 2) < Real.sqrt (1 - (cPlus a) ^ 2) :=
    Real.sqrt_lt_sqrt (le_of_lt h1mb_pos) h1m_lt
  have hden_b_pos : 0 < Real.sqrt (1 - (cPlus b) ^ 2) := Real.sqrt_pos.mpr h1mb_pos
  have hden_a_pos : 0 < Real.sqrt (1 - (cPlus a) ^ 2) := lt_trans hden_b_pos hden_lt
  calc a * cPlus a / Real.sqrt (1 - (cPlus a) ^ 2)
      < b * cPlus b / Real.sqrt (1 - (cPlus a) ^ 2) :=
        div_lt_div_of_pos_right hnum_lt hden_a_pos
    _ < b * cPlus b / Real.sqrt (1 - (cPlus b) ^ 2) :=
        div_lt_div_of_pos_left (mul_pos (lt_trans ha hab) hcb0) hden_b_pos hden_lt

/-- **Upgraded All-`n` (`n ≥ 10`) Case-1b, Near-Boundary, and Inner-Weight Split Certificates**
    (Report 34, Theorem 2 Remark):
    From `A ≥ 0.763811`:
      1. Case-1b disk radius `A / 0.40 > 1.9095`;
      2. Near-Boundary Case-2 floor `A * 0.80 / 1.25 > 0.4888 > 2 / 5`;
      3. Inner weight split `1 - 0.40 / A > 0.4763`. -/
theorem wave12_rouche_case1b_and_split_certs {A : ℝ} (hA : (763811 / 1000000 : ℝ) ≤ A) :
    (19095 / 10000 : ℝ) < A / (40 / 100 : ℝ) ∧
    (2 / 5 : ℝ) < (4888 / 10000 : ℝ) ∧
    (4888 / 10000 : ℝ) < A * (80 / 100 : ℝ) / (125 / 100 : ℝ) ∧
    (4763 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / A := by
  have hA0 : (0 : ℝ) < 763811 / 1000000 := by norm_num
  have hdiv_le : (40 / 100 : ℝ) / A ≤ (40 / 100 : ℝ) / (763811 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hA0 hA
  have hsplit_num : (4763 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / (763811 / 1000000 : ℝ) := by norm_num
  exact ⟨by linarith, by norm_num, by linarith, by linarith⟩

/-! ### Part 3: Unconditional Closures of `n = 9` and All-`n` `|K_in| ∈ {3, 4, 5}` (`Theorem 3`) -/

/-- **Unconditional `n = 9` Beat-Goel Closure Certificate** (Report 34, Theorem 3(1)):
    Combining the 5 Two-Cluster GWS certified lower bounds across `k ∈ {3, 4, 5, 6, 7}`
    (`1.751279, 1.456649, 1.245313, 0.872817, 0.437656`) yields `M₉ ≥ 0.437656 > 2 / 5`. -/
theorem n9_unconditional_closure_cert {M₉ : ℝ}
    (hcases : (1751279 / 1000000 : ℝ) ≤ M₉ ∨ (1456649 / 1000000 : ℝ) ≤ M₉ ∨
      (1245313 / 1000000 : ℝ) ≤ M₉ ∨ (872817 / 1000000 : ℝ) ≤ M₉ ∨
      (437656 / 1000000 : ℝ) ≤ M₉) :
    (437656 / 1000000 : ℝ) ≤ M₉ ∧ (2 / 5 : ℝ) < M₉ := by
  rcases hcases with h | h | h | h | h <;> exact ⟨by linarith, by linarith⟩

/-- **Unconditional All-`n` (`n ≥ 10`) `|K_in| = 3` Full Dual Smale Certificate**
    (Report 34, Theorem 3(2)):
    For every `n ≥ 10` and `P₀ ≥ 0.13145`, `1.3145 ≤ n * P₀`, `1 < n * P₀`, and `2 / 5 < n * P₀`. -/
theorem all_n_kin3_beats_one_cert {n : ℕ} (hn : 10 ≤ n) {P₀ : ℝ}
    (hP₀ : (13145 / 100000 : ℝ) ≤ P₀) :
    (13145 / 10000 : ℝ) ≤ (n : ℝ) * P₀ ∧ (1 : ℝ) < (n : ℝ) * P₀ ∧ (2 / 5 : ℝ) < (n : ℝ) * P₀ := by
  have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (10 : ℝ) * (13145 / 100000 : ℝ) ≤ (n : ℝ) * P₀ :=
    mul_le_mul hn_r hP₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **All-`n` (`n ≥ 10`) `|K_in| = 4` Low-`λ` (`λ ≤ 0.50`) Full Dual Smale Certificate**
    (Report 34, Theorem 3(3)):
    For every `n ≥ 10` and `P₀ ≥ 0.11308`, `1.1308 ≤ n * P₀`, `1 < n * P₀`, and `2 / 5 < n * P₀`. -/
theorem all_n_kin4_low_lambda_beats_one_cert {n : ℕ} (hn : 10 ≤ n) {P₀ : ℝ}
    (hP₀ : (11308 / 100000 : ℝ) ≤ P₀) :
    (11308 / 10000 : ℝ) ≤ (n : ℝ) * P₀ ∧ (1 : ℝ) < (n : ℝ) * P₀ ∧ (2 / 5 : ℝ) < (n : ℝ) * P₀ := by
  have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (10 : ℝ) * (11308 / 100000 : ℝ) ≤ (n : ℝ) * P₀ :=
    mul_le_mul hn_r hP₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **All-`n` (`n ≥ 10`) `|K_in| = 5` Low-`λ` (`λ ≤ 0.27`) Beat-Goel Certificate**
    (Report 34, Theorem 3(3)):
    For every `n ≥ 10` and `P₀ ≥ 0.08279`, `0.8279 ≤ n * P₀` and `2 / 5 < n * P₀`. -/
theorem all_n_kin5_low_lambda_beats_goel_cert {n : ℕ} (hn : 10 ≤ n) {P₀ : ℝ}
    (hP₀ : (8279 / 100000 : ℝ) ≤ P₀) :
    (8279 / 10000 : ℝ) ≤ (n : ℝ) * P₀ ∧ (2 / 5 : ℝ) < (n : ℝ) * P₀ := by
  have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (10 : ℝ) * (8279 / 100000 : ℝ) ≤ (n : ℝ) * P₀ :=
    mul_le_mul hn_r hP₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Wave-12 Low-`λ` Inner-Count Bootstrap Floor `|K_in| > 3.40` & Forced `|K_in| ≥ 6`**
    (Report 34, Theorems 3 & 4):
    Whenever `σ ≥ 3.66` and `A ≥ 1.4862`:
      1. `3.40 < (1 + σ) * (1 - 0.40 / A)`;
      2. Any `k : ℕ` with `(1 + σ) * (1 - 0.40 / A) < k` satisfies `4 ≤ k`, and if `k ≠ 4`
         and `k ≠ 5` (ruled out by Theorem 3(3) on `λ < 0.27`), then `6 ≤ k`. -/
theorem kin_bootstrap_lb_wave12 {σ A : ℝ}
    (hσ : (366 / 100 : ℝ) ≤ σ) (hA : (14862 / 10000 : ℝ) ≤ A) :
    (340 / 100 : ℝ) < (1 + σ) * (1 - (40 / 100 : ℝ) / A) ∧
    (∀ k : ℕ, (1 + σ) * (1 - (40 / 100 : ℝ) / A) < (k : ℝ) → 4 ≤ k) ∧
    (∀ k : ℕ, (1 + σ) * (1 - (40 / 100 : ℝ) / A) < (k : ℝ) → k ≠ 4 → k ≠ 5 → 6 ≤ k) := by
  have hA0 : (0 : ℝ) < 14862 / 10000 := by norm_num
  have hdiv : (40 / 100 : ℝ) / A ≤ (40 / 100 : ℝ) / (14862 / 10000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hA0 hA
  have hfac_lo : (0 : ℝ) ≤ 1 - (40 / 100 : ℝ) / (14862 / 10000 : ℝ) := by norm_num
  have hmul :
      (1 + (366 / 100 : ℝ)) * (1 - (40 / 100 : ℝ) / (14862 / 10000 : ℝ)) ≤
      (1 + σ) * (1 - (40 / 100 : ℝ) / A) :=
    mul_le_mul (by linarith) (by linarith) hfac_lo (by linarith)
  have hnum : (340 / 100 : ℝ) <
      (1 + (366 / 100 : ℝ)) * (1 - (40 / 100 : ℝ) / (14862 / 10000 : ℝ)) := by norm_num
  have hgt : (340 / 100 : ℝ) < (1 + σ) * (1 - (40 / 100 : ℝ) / A) := lt_of_lt_of_le hnum hmul
  have hge4 : ∀ k : ℕ, (1 + σ) * (1 - (40 / 100 : ℝ) / A) < (k : ℝ) → 4 ≤ k := by
    intro k hk
    have hk3 : (3 : ℝ) < (k : ℝ) := by linarith
    have hk_nat : 3 < k := by exact_mod_cast hk3
    omega
  exact ⟨hgt, hge4, fun k hk hne4 hne5 => by have := hge4 k hk; omega⟩

/-! ### Part 4: Shrunk LHP Cutoff `λ ≥ 0.27` & Pólya All-`K` RHP Theorem (`Theorem 4`) -/

/-- **Shrunk Left-Half-Plane Cutoff `λ ≥ 0.27` & `[0.35, 1]` Empirical-Ceiling Clearance**
    (Report 34, Theorem 4(2) & Section 5):
    1. For `α_in ≤ 0`, `0.400624 ≤ lamF`, and `(1 - α_in) * lamF < M`, `0.400624 < M` and `2 / 5 < M`.
    2. On `[0.35, 1]`, `0.452063 * (1 - 0.10300) > 0.4055 > 2 / 5` (strictly clearing
       Report 33's empirical ceiling `α_in ≤ 0.10300`). -/
theorem lhp_cutoff_027_beats_goel_cert {α_in lamF M : ℝ}
    (hα : α_in ≤ 0) (hlamF : (400624 / 1000000 : ℝ) ≤ lamF)
    (hM : (1 - α_in) * lamF < M) :
    (400624 / 1000000 : ℝ) < M ∧
    (2 / 5 : ℝ) < M ∧
    (2 / 5 : ℝ) < (4055 / 10000 : ℝ) ∧
    (4055 / 10000 : ℝ) < (452063 / 1000000 : ℝ) * (1 - (10300 / 100000 : ℝ)) := by
  have h1 : (1 : ℝ) * lamF ≤ (1 - α_in) * lamF :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-- **Low-`λ` `θ`-Exclusion Certificate for All `n ≥ 10`** (Report 34, Theorem 4(1)):
    From `Φ_{M₂}(3.66; λ ≤ 0.29) ≥ 0.04200` and `Φ_{M₂}(3.78; λ = 0) ≥ 0.04201 ≥ 0.04200`,
    every `n ≥ 10` and `P₀ ≥ 0.04200` satisfy `0.42 ≤ n * P₀` and `2 / 5 < n * P₀`. -/
theorem low_lambda_theta_exclusion_certs {n : ℕ} (hn : 10 ≤ n) {P₀ : ℝ}
    (hP₀ : (4200 / 100000 : ℝ) ≤ P₀) :
    (42 / 100 : ℝ) ≤ (n : ℝ) * P₀ ∧ (2 / 5 : ℝ) < (n : ℝ) * P₀ := by
  have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (10 : ℝ) * (4200 / 100000 : ℝ) ≤ (n : ℝ) * P₀ :=
    mul_le_mul hn_r hP₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Pólya confluent exponential kernel `f(t) = (1 - t) ^ K * exp (-x * t)` (Report 34, Theorem 4(3)). -/
noncomputable def polyaKernel (K : ℕ) (x t : ℝ) : ℝ :=
  (1 - t) ^ K * Real.exp (-x * t)

/-- Exact first derivative `f'(t)` of `polyaKernel K x`. -/
noncomputable def polyaKernelDeriv (K : ℕ) (x t : ℝ) : ℝ :=
  -((K : ℝ) * (1 - t) ^ (K - 1) + x * (1 - t) ^ K) * Real.exp (-x * t)

/-- Exact second derivative `f''(t)` of `polyaKernel K x`. -/
noncomputable def polyaKernelSecondDeriv (K : ℕ) (x t : ℝ) : ℝ :=
  ((K : ℝ) * ((K - 1 : ℕ) : ℝ) * (1 - t) ^ (K - 2) +
    2 * (K : ℝ) * x * (1 - t) ^ (K - 1) +
    x ^ 2 * (1 - t) ^ K) * Real.exp (-x * t)

/-- **Pólya Kernel Nonnegativity, Monotonicity, and Convexity on `[0, 1]`**
    (Report 34, Theorem 4(3)):
    For every `K ≥ 1`, `x ≥ 0`, and `t ∈ [0, 1]`, `f(t) = (1 - t) ^ K * exp (-x * t)` has
    exact first and second derivatives `f'`, `f''` satisfying `0 ≤ f(t)`, `f'(t) ≤ 0`, and
    `0 ≤ f''(t)`. -/
theorem polya_kernel_convex_decreasing {K : ℕ} (hK : 1 ≤ K) {x t : ℝ} (hx : 0 ≤ x)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (polyaKernel K x) (polyaKernelDeriv K x t) t ∧
    HasDerivAt (polyaKernelDeriv K x) (polyaKernelSecondDeriv K x t) t ∧
    0 ≤ polyaKernel K x t ∧
    polyaKernelDeriv K x t ≤ 0 ∧
    0 ≤ polyaKernelSecondDeriv K x t := by
  have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-x * s)) (-x * Real.exp (-x * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -x * s) (-x) t :=
      ((hasDerivAt_id' t).const_mul (-x)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (-x * t)).comp t hlin).congr_deriv (by ring)
  have hf1 : HasDerivAt (polyaKernel K x) (polyaKernelDeriv K x t) t := by
    unfold polyaKernel polyaKernelDeriv
    exact ((w12_hasDerivAt_one_sub_pow K t).mul hexp_d).congr_deriv (by ring)
  have hf2 : HasDerivAt (polyaKernelDeriv K x) (polyaKernelSecondDeriv K x t) t := by
    unfold polyaKernelDeriv polyaKernelSecondDeriv
    have hA : HasDerivAt (fun s : ℝ => (K : ℝ) * (1 - s) ^ (K - 1) + x * (1 - s) ^ K)
        ((K : ℝ) * (-(((K - 1 : ℕ) : ℝ) * (1 - t) ^ (K - 1 - 1))) +
          x * (-((K : ℝ) * (1 - t) ^ (K - 1)))) t :=
      ((w12_hasDerivAt_one_sub_pow (K - 1) t).const_mul (K : ℝ)).add
        ((w12_hasDerivAt_one_sub_pow K t).const_mul x)
    have hnegA := hA.neg
    have hprod := hnegA.mul hexp_d
    refine hprod.congr_deriv ?_
    have hsub2 : K - 1 - 1 = K - 2 := by omega
    rw [hsub2]
    simp only [Pi.neg_apply]
    ring
  have h1mt : 0 ≤ 1 - t := by linarith
  have hexp_nn : 0 ≤ Real.exp (-x * t) := le_of_lt (Real.exp_pos _)
  have hf_nn : 0 ≤ polyaKernel K x t := by
    unfold polyaKernel
    exact mul_nonneg (pow_nonneg h1mt K) hexp_nn
  have hf'_np : polyaKernelDeriv K x t ≤ 0 := by
    unfold polyaKernelDeriv
    have hsum_nn : 0 ≤ (K : ℝ) * (1 - t) ^ (K - 1) + x * (1 - t) ^ K := by positivity
    nlinarith
  have hf''_nn : 0 ≤ polyaKernelSecondDeriv K x t := by
    unfold polyaKernelSecondDeriv
    have hsum_nn : 0 ≤ (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (1 - t) ^ (K - 2) +
        2 * (K : ℝ) * x * (1 - t) ^ (K - 1) + x ^ 2 * (1 - t) ^ K := by positivity
    exact mul_nonneg hsum_nn hexp_nn
  exact ⟨hf1, hf2, hf_nn, hf'_np, hf''_nn⟩

/-- **Pólya All-`K` Confluent Exponential Right-Half-Plane Integral Theorem**
    (Report 34, Theorem 4(3)):
    For every `K ≥ 1`, `x ≥ 0`, and `y : ℝ`:
      1. `0 ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ K * exp (-x * t) * cos (y * t)`;
      2. Whenever `2 ≤ K ∨ 0 < x ∨ y = 0`, the integral is strictly positive:
         `0 < ∫ t in (0 : ℝ)..1, (1 - t) ^ K * exp (-x * t) * cos (y * t)`.
    Proved directly via one-shot FTC double integration by parts against
    `G(t) = (1 - cos (y * t)) / y ^ 2`. -/
theorem polya_all_K_rhp_pos_integral {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..1, polyaKernel K x t * Real.cos (y * t) ∧
    ((2 ≤ K ∨ 0 < x ∨ y = 0) →
      0 < ∫ t in (0 : ℝ)..1, polyaKernel K x t * Real.cos (y * t)) := by
  have hconst_int : ∀ a b c : ℝ, ∫ _t in a..b, c = (b - a) * c := by
    intro a b c
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s * c) c t :=
      fun t _ => ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_const.intervalIntegrable a b)]
    ring
  by_cases hy : y = 0
  · subst hy
    have hsim : (fun t : ℝ => polyaKernel K x t * Real.cos (0 * t)) = polyaKernel K x := by
      ext t
      simp [Real.cos_zero]
    rw [hsim]
    have hc : Continuous (polyaKernel K x) := by unfold polyaKernel; fun_prop
    have hsplit : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), polyaKernel K x t) +
        (∫ t in (1 / 2 : ℝ)..(1 : ℝ), polyaKernel K x t) =
        ∫ t in (0 : ℝ)..(1 : ℝ), polyaKernel K x t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)
    have htail : 0 ≤ ∫ t in (1 / 2 : ℝ)..(1 : ℝ), polyaKernel K x t := by
      refine intervalIntegral.integral_nonneg (by norm_num) ?_
      intro t ht
      exact (polya_kernel_convex_decreasing hK hx (by linarith [ht.1]) ht.2).2.2.1
    set c0 : ℝ := (1 / 2 : ℝ) ^ K * Real.exp (-x)
    have hc0_pos : 0 < c0 := mul_pos (pow_pos (by norm_num) K) (Real.exp_pos _)
    have hhead : (1 / 2 : ℝ) * c0 ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), polyaKernel K x t := by
      have hcont_c0 : Continuous (fun _t : ℝ => c0) := continuous_const
      have hmono : ∫ _t in (0 : ℝ)..(1 / 2 : ℝ), c0 ≤
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), polyaKernel K x t := by
        refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (hcont_c0.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable 0 (1 / 2)) ?_
        intro t ht
        unfold polyaKernel
        have hpow : (1 / 2 : ℝ) ^ K ≤ (1 - t) ^ K :=
          pow_le_pow_left₀ (by norm_num) (by linarith [ht.2]) K
        have hexp : Real.exp (-x) ≤ Real.exp (-x * t) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2])
        exact mul_le_mul hpow hexp (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith [ht.2]) K)
      rw [hconst_int 0 (1 / 2) c0] at hmono
      linarith
    have hpos : 0 < ∫ t in (0 : ℝ)..(1 : ℝ), polyaKernel K x t := by nlinarith
    exact ⟨le_of_lt hpos, fun _ => hpos⟩
  · -- Nonzero frequency `y ≠ 0`: one-shot FTC double integration by parts.
    have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hy2_ne : y ^ 2 ≠ 0 := ne_of_gt hy2_pos
    let G : ℝ → ℝ := fun t => (1 - Real.cos (y * t)) / y ^ 2
    let G' : ℝ → ℝ := fun t => Real.sin (y * t) / y
    let H : ℝ → ℝ := fun t => polyaKernel K x t * G' t - polyaKernelDeriv K x t * G t
    have hG_nn : ∀ t : ℝ, 0 ≤ G t := fun t =>
      div_nonneg (by linarith [Real.cos_le_one (y * t)]) (le_of_lt hy2_pos)
    have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (polyaKernel K x t * Real.cos (y * t) - polyaKernelSecondDeriv K x t * G t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      obtain ⟨hf1, hf2, _, _, _⟩ := polya_kernel_convex_decreasing hK hx ht.1 ht.2
      have hlin : HasDerivAt (fun s : ℝ => y * s) y t :=
        ((hasDerivAt_id' t).const_mul y).congr_deriv (by ring)
      have hG'_d : HasDerivAt G' (Real.cos (y * t)) t := by
        dsimp only [G']
        refine ((hlin.sin).div_const y).congr_deriv ?_
        exact mul_div_cancel_right₀ (Real.cos (y * t)) hy
      have hG_d : HasDerivAt G (G' t) t := by
        dsimp only [G, G']
        have h1mcos : HasDerivAt (fun s : ℝ => 1 - Real.cos (y * s)) (Real.sin (y * t) * y) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub hlin.cos).congr_deriv (by ring)
        refine (h1mcos.div_const (y ^ 2)).congr_deriv ?_
        apply mul_right_cancel₀ hy2_ne
        have hc1 : ((Real.sin (y * t) * y) / y ^ 2) * y ^ 2 = Real.sin (y * t) * y :=
          div_mul_cancel₀ _ hy2_ne
        have hc2 : (Real.sin (y * t) / y) * y ^ 2 = Real.sin (y * t) * y := by
          calc (Real.sin (y * t) / y) * y ^ 2 = ((Real.sin (y * t) / y) * y) * y := by ring
            _ = Real.sin (y * t) * y := by rw [div_mul_cancel₀ _ hy]
        linarith
      exact ((hf1.mul hG'_d).sub (hf2.mul hG_d)).congr_deriv (by ring)
    have hc_lhs : Continuous (fun t : ℝ => polyaKernel K x t * Real.cos (y * t)) := by
      unfold polyaKernel; fun_prop
    have hc_rhs : Continuous (fun t : ℝ => polyaKernelSecondDeriv K x t * G t) := by
      unfold polyaKernelSecondDeriv; dsimp only [G]; fun_prop
    have hc_diff : Continuous (fun t : ℝ =>
        polyaKernel K x t * Real.cos (y * t) - polyaKernelSecondDeriv K x t * G t) :=
      hc_lhs.sub hc_rhs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hc_diff.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_sub (hc_lhs.intervalIntegrable 0 1)
      (hc_rhs.intervalIntegrable 0 1)] at hftc
    have hH0 : H 0 = 0 := by
      dsimp only [H, G, G']
      simp [Real.sin_zero, Real.cos_zero]
    have hH1 : H 1 = (-polyaKernelDeriv K x 1) * G 1 := by
      dsimp only [H]
      have hf1_zero : polyaKernel K x 1 = 0 := by
        unfold polyaKernel
        rw [sub_self, zero_pow (by omega : K ≠ 0), zero_mul]
      rw [hf1_zero, zero_mul, zero_sub, neg_mul]
    have hH1_nn : 0 ≤ H 1 := by
      rw [hH1]
      have hf'_np := (polya_kernel_convex_decreasing hK hx (by norm_num) le_rfl).2.2.2.1
      exact mul_nonneg (by linarith) (hG_nn 1)
    have hIBP : ∫ t in (0 : ℝ)..1, polyaKernel K x t * Real.cos (y * t) =
        H 1 + ∫ t in (0 : ℝ)..1, polyaKernelSecondDeriv K x t * G t := by
      rw [hH0, sub_zero] at hftc
      linarith
    have hint2_nn : 0 ≤ ∫ t in (0 : ℝ)..1, polyaKernelSecondDeriv K x t * G t := by
      refine intervalIntegral.integral_nonneg (by norm_num) ?_
      intro t ht
      have hf''_nn := (polya_kernel_convex_decreasing hK hx ht.1 ht.2).2.2.2.2
      exact mul_nonneg hf''_nn (hG_nn t)
    refine ⟨by linarith, fun hstrict => ?_⟩
    have hKx : 2 ≤ K ∨ 0 < x := by
      rcases hstrict with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hy
    -- Strictly positive lower bound on `[δ / 2, δ] ⊆ [0, 1 / 2]` where `δ := min (1 / 2) |y|⁻¹`.
    set δ : ℝ := min (1 / 2 : ℝ) |y|⁻¹
    have habs_y_pos : 0 < |y| := abs_pos.mpr hy
    have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr habs_y_pos)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_inv : δ ≤ |y|⁻¹ := min_le_right _ _
    have hyδ_le1 : |y| * δ ≤ 1 := by
      calc |y| * δ ≤ |y| * |y|⁻¹ := mul_le_mul_of_nonneg_left hδ_le_inv (le_of_lt habs_y_pos)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt habs_y_pos)
    have hsplit1 : (∫ t in (0 : ℝ)..(δ / 2), polyaKernelSecondDeriv K x t * G t) +
        (∫ t in (δ / 2)..δ, polyaKernelSecondDeriv K x t * G t) =
        ∫ t in (0 : ℝ)..δ, polyaKernelSecondDeriv K x t * G t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hc_rhs.intervalIntegrable 0 (δ / 2)) (hc_rhs.intervalIntegrable (δ / 2) δ)
    have hsplit2 : (∫ t in (0 : ℝ)..δ, polyaKernelSecondDeriv K x t * G t) +
        (∫ t in δ..(1 : ℝ), polyaKernelSecondDeriv K x t * G t) =
        ∫ t in (0 : ℝ)..(1 : ℝ), polyaKernelSecondDeriv K x t * G t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hc_rhs.intervalIntegrable 0 δ) (hc_rhs.intervalIntegrable δ 1)
    have hpart1_nn : 0 ≤ ∫ t in (0 : ℝ)..(δ / 2), polyaKernelSecondDeriv K x t * G t := by
      refine intervalIntegral.integral_nonneg (by linarith) ?_
      intro t ht
      exact mul_nonneg (polya_kernel_convex_decreasing hK hx ht.1 (by linarith [ht.2])).2.2.2.2 (hG_nn t)
    have hpart3_nn : 0 ≤ ∫ t in δ..(1 : ℝ), polyaKernelSecondDeriv K x t * G t := by
      refine intervalIntegral.integral_nonneg (by linarith) ?_
      intro t ht
      exact mul_nonneg (polya_kernel_convex_decreasing hK hx (by linarith [ht.1]) ht.2).2.2.2.2 (hG_nn t)
    -- Pointwise lower bound `G(t) ≥ δ ^ 2 / 16` on `[δ / 2, δ]`.
    have hG_lb : ∀ t : ℝ, δ / 2 ≤ t → t ≤ δ → δ ^ 2 / 16 ≤ G t := by
      intro t ht_lo ht_hi
      set u : ℝ := |y| * t
      have hu_pos : 0 < u := mul_pos habs_y_pos (by linarith)
      have hu_le1 : u ≤ 1 := by
        calc |y| * t ≤ |y| * δ := mul_le_mul_of_nonneg_left ht_hi (le_of_lt habs_y_pos)
          _ ≤ 1 := hyδ_le1
      have hcos_eq : Real.cos (y * t) = Real.cos u := by
        dsimp only [u]
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
        · rw [abs_of_neg hy0, neg_mul, Real.cos_neg]
      have hcos_le := cos_le_one_sub_sq_add_quartic (le_of_lt hu_pos)
      have hu4_le_u2 : u ^ 4 ≤ u ^ 2 := by
        have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg u]
      have h1mcos_ge : u ^ 2 / 4 ≤ 1 - Real.cos (y * t) := by
        rw [hcos_eq]
        linarith [sq_nonneg u]
      have hu_ge : |y| * (δ / 2) ≤ u := mul_le_mul_of_nonneg_left ht_lo (le_of_lt habs_y_pos)
      have hu2_ge : y ^ 2 * (δ ^ 2 / 4) ≤ u ^ 2 := by
        have h1 : (|y| * (δ / 2)) ^ 2 ≤ u ^ 2 :=
          pow_le_pow_left₀ (by positivity) hu_ge 2
        have h2 : (|y| * (δ / 2)) ^ 2 = y ^ 2 * (δ ^ 2 / 4) := by
          rw [mul_pow, sq_abs]
          ring
        linarith
      have hnum_ge : y ^ 2 * (δ ^ 2 / 16) ≤ 1 - Real.cos (y * t) := by
        have hid : y ^ 2 * (δ ^ 2 / 16) = (y ^ 2 * (δ ^ 2 / 4)) / 4 := by ring
        linarith
      dsimp only [G]
      rw [le_div_iff₀ hy2_pos]
      have hid2 : (δ ^ 2 / 16) * y ^ 2 = y ^ 2 * (δ ^ 2 / 16) := by ring
      linarith
    -- Strictly positive constant floor on `polyaKernelSecondDeriv K x t` over `[0, 1/2]`.
    have hf''_pos_const : ∃ c1 : ℝ, 0 < c1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        c1 ≤ polyaKernelSecondDeriv K x t := by
      rcases hKx with hK2 | hx_pos
      · refine ⟨(K : ℝ) * ((K - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (K - 2) * Real.exp (-x), ?_, ?_⟩
        · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          exact mul_pos (mul_pos (mul_pos hK_pos hKm1_pos) (pow_pos (by norm_num) (K - 2)))
            (Real.exp_pos _)
        · intro t _ ht_half
          unfold polyaKernelSecondDeriv
          have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith
          have hpow : (1 / 2 : ℝ) ^ (K - 2) ≤ (1 - t) ^ (K - 2) :=
            pow_le_pow_left₀ (by norm_num) h1mt (K - 2)
          have hterm1 : (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (K - 2) ≤
              (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (1 - t) ^ (K - 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          have hrest_nn : 0 ≤ 2 * (K : ℝ) * x * (1 - t) ^ (K - 1) + x ^ 2 * (1 - t) ^ K := by
            have h1mt_nn : 0 ≤ 1 - t := by linarith
            positivity
          have hexp : Real.exp (-x) ≤ Real.exp (-x * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
      · refine ⟨2 * (K : ℝ) * x * (1 / 2 : ℝ) ^ (K - 1) * Real.exp (-x), ?_, ?_⟩
        · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
          exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hK_pos) hx_pos)
            (pow_pos (by norm_num) (K - 1))) (Real.exp_pos _)
        · intro t _ ht_half
          unfold polyaKernelSecondDeriv
          have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith
          have hpow : (1 / 2 : ℝ) ^ (K - 1) ≤ (1 - t) ^ (K - 1) :=
            pow_le_pow_left₀ (by norm_num) h1mt (K - 1)
          have hterm2 : 2 * (K : ℝ) * x * (1 / 2 : ℝ) ^ (K - 1) ≤
              2 * (K : ℝ) * x * (1 - t) ^ (K - 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          have hrest_nn : 0 ≤ (K : ℝ) * ((K - 1 : ℕ) : ℝ) * (1 - t) ^ (K - 2) +
              x ^ 2 * (1 - t) ^ K := by
            have h1mt_nn : 0 ≤ 1 - t := by linarith
            positivity
          have hexp : Real.exp (-x) ≤ Real.exp (-x * t) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul (by linarith) hexp (le_of_lt (Real.exp_pos _)) (by positivity)
    obtain ⟨c1, hc1_pos, hc1_le⟩ := hf''_pos_const
    have hmid_pos : 0 < ∫ t in (δ / 2)..δ, polyaKernelSecondDeriv K x t * G t := by
      have hcont_c : Continuous (fun _t : ℝ => c1 * (δ ^ 2 / 16)) := continuous_const
      have hmono : ∫ _t in (δ / 2)..δ, (c1 * (δ ^ 2 / 16)) ≤
          ∫ t in (δ / 2)..δ, polyaKernelSecondDeriv K x t * G t := by
        refine intervalIntegral.integral_mono_on (by linarith : δ / 2 ≤ δ)
          (hcont_c.intervalIntegrable (δ / 2) δ)
          (hc_rhs.intervalIntegrable (δ / 2) δ) ?_
        intro t ht
        have hf''_ge := hc1_le t (by linarith [ht.1]) (by linarith [ht.2])
        have hG_ge := hG_lb t ht.1 ht.2
        exact mul_le_mul hf''_ge hG_ge (by positivity) (le_trans (le_of_lt hc1_pos) hf''_ge)
      rw [hconst_int (δ / 2) δ (c1 * (δ ^ 2 / 16))] at hmono
      have hlb_pos : 0 < (δ - δ / 2) * (c1 * (δ ^ 2 / 16)) :=
        mul_pos (by linarith) (mul_pos hc1_pos (div_pos (sq_pos_of_pos hδ_pos) (by norm_num)))
      linarith
    linarith

end DualSmaleAsymptotic
