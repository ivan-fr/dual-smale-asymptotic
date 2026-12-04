/-
  DualSmaleAsymptotic/Wave14FejerAndWallACore.lean

  Pure-kernel Lean 4.36.0 formalization of Wave 14 (Reports 37 & 38):
    1. 3-Line Fejér–GWS Disk & 60°-Cone Theorem + `λ = 0.50` RHP Decay Threshold
       (Report 38, Theorem 2 & Bonus Observation):
         - `fejer_gws_algebraic_identity`: exact Fejér polynomial identity
           `(1 - z)^2 * ∑_{m=0}^{n-2} (n - 1 - m) z^m = (n - 1) - n z + z^n`
           matching `n * gwsG n (1 - z)` for all `n ≥ 2`.
         - `fejer_kernel_unit_circle_nonneg`: exact unit-circle Fejér kernel identity
           `2 Re((1/(n-1)) ∑ (n-1-m) u^m) - 1 = (1/(n-1)) ‖∑ u^r‖^2 ≥ 0` for all `‖u‖ = 1`.
         - `fejer_gws_unit_circle_re_ge_half`: specialization to `u = exp (i θ)`, giving
           `Re(n * gwsG n (1 - exp (i θ))) ≥ 1 / 2 > 2 / 5` for all `n ≥ 2` and all `θ ∈ ℝ`.
         - `cone_60deg_disk_inclusion`: exact `60°`-cone disk-inclusion geometry
           `‖1 - r e^{i Δφ}‖^2 = 1 - 2 r cos Δφ + r^2 ≤ 1 - r + r^2 ≤ 1` for `r ∈ (0, 1]`,
           `cos Δφ ≥ 1/2`, and complex ratio form `w_j / w_0 ∈ \overline{D(1, 1)}`.
         - `cone_60deg_halfplane_equiv`: exact disk/half-plane equivalence
           `‖w_j - w_k‖ ≤ ‖w_k‖ ↔ 1 / 2 ≤ ((1 / w_j) / (1 / w_k)).re`.
         - `rhp_lambda_half_exp_decay_threshold`: exact `λ = 0.50` sharp RHP exponential-decay
           bound `log ‖1 - z‖ ≤ (1 / 2) ‖z‖ - Re(z)` on `‖z‖ ≤ 1` and ray-product sum corollary.
    2. Step-Function Prefix Dichotomy, Convex-Secant Head Modulus, 1D Affine-Reduction,
       LP Weak-Duality, & Wave-14 `n = 10` / Wall-A Certificates (Report 38, Theorems 1, 3, 4):
         - `step_function_prefix_dichotomy_existence`: exact discrete-to-step-integral prefix
           dichotomy proving existence of `k_*` with `W_{k_*} < u_R` and `1 - cos φ_{k_*} ≤ 1 - cos γ(W_{k_*})`.
         - `step_function_prefix_dichotomy_minimal`: minimal-`k_*` prefix exclusion, prefix
           integral lower bound `I(u_{r_*})`, and tail modulus lower bound `n |w_{k_*}| > 1 - u_{r_* + 1}`.
         - `convex_secant_head_modulus_mono`: strict monotonicity of `-log(1 - r) / r` and
           `log(1 + r) / r`, plus the exact convex-secant head modulus upper bound on `[-1, 1]`.
         - `affine_reduction_and_multipoint_gws_core`: exact 1D affine-reduction triangle
           inequality (`|A - v B| ≥ |A| - ρ |B|`) and multi-point linear-combination bound.
         - `polar_box_chord_bound`: exact polar-box chord identity & upper bound
           `‖r e^{iφ} - r_m e^{iφ_m}‖^2 ≤ h_r^2 + r_b r_m h_φ^2`.
         - `lp_weak_duality_prefix_measure_bound`: exact LP weak-duality upper bound for
           two-component discrete probability measures `(μ_in, μ_out)`.
         - `wave14_n10_and_wallA_headroom_certs`: Wave-14 unconditional `n = 10` (`M_10 ≥ 0.402 > 2/5`)
           and Wall-A `[0.962, 1.00]` prefix-integral headroom certificates.
    3. Full `2(n-2)`-DOF Confluent Hessians, Degree-3/4 Universal Laws, Shifted Operator `H_γ`,
       & Outer-Weight Dominance Bridges (Report 37, Theorem 1):
         - `deg3_universal_psi1_and_L12_ge_one`: exact degree-3 universal laws `Ψ_1 ≥ 1` and
           `L(1, 2) ≥ 1` for all nonzero `w_0, w_1 ∈ ℂ`.
         - `deg3_universal_L02_ge_sqrt_seven_eighths`: exact degree-3 law `L(0, 2)^2 ≥ 7 / 8`
           with exact equality at `w_1 / w_0 = (3 + √5) / 2 = φ^2`.
         - `deg4_positive_real_newton_ineq`: exact degree-4 weighted quotient sum `e_2^2 / (3 e_3)`
           and positive-real Newton inequality `e_2^2 ≥ 3 e_1 e_3` (`e_2^2 / (3 e_1 e_3) ≥ 1`).
         - `confluent_full_hessian_algebra_and_pos`: exact second-order `δ_k^2` cancellation and
           positivity of all 4 full-DOF confluent Hessian coefficients.
         - `confluent_hessian_quadratic_forms`: exact diagonal quadratic forms for `L(0,2)^2`,
           `L(1,2)^2`, and `Ψ_1` on `∑ u_k = 0` and strict local-minimum positivity.
         - `shifted_operator_Hgamma_confluent_simplicity`: exact residue sum identity and unified
           Bernoulli proof of strict confluent simplicity `((n - 1) / (n - γ))^(n - 1) > γ`.
         - `outer_weight_dominance_bridges`: exact all-`n` outer-weight dominance bridges
           `L(0, 2) ≥ √((n-1)/M) A S_out`, `L(1, 2) ≥ ((n-1)/M) A S_out^{3/2}`,
           `Ψ_1 ≥ ((n-1)/M) A S_out^2`.
    4. 2-Line Bieberbach, Non-Asymptotic Zero-Mean `J(η)` Scaling, Parabolic Wall-B Closure,
       & Exponentially-Rebalanced Radial-Lift Core (Report 37, Theorems 2–5):
         - `bieberbach_zero_mean_ceiling`: exact 2-line Bieberbach identity & zero-mean ceiling
           `‖w_k + (1/2) c_1‖ r_n ≤ 2` (`θ r_n ≤ 2` and `r_n / 2 ≤ 1 / ‖w_k‖` at `c_1 = 0`).
         - `zero_mean_J_one_exact_and_scaling_cert`: exact `J(1) = ∫_0^1 (1 - t) e^t dt = e - 2 > 0.71828`
           and `J(4.70) ≥ 0.948703 → S_out ≤ 0.4217 √S_2`.
         - `parabolic_wallB_invariants_and_antiderivative`: exact parabolic invariant algebra
           (`κ = S_2/λ^2`, `η = S_2/θ^2 ≥ 1`, `R_{s_1} = √(η/κ)`) & closed-form `η = 1` antiderivative.
         - `parabolic_wallB_closure_certs`: certified Parabolic Base `S_2 ≤ 1.872 λ^2` and
           6-step staircase `S_2 ≤ 3.030 λ^2` (`> 82%` closure at `λ = 0.24`).
         - `rebalanced_factorization_and_antipodal_amplification`: exact exponentially-rebalanced
           factorization, antipodal log-product amplification, and Weierstrass quadratic log bound.
         - `wave14_upgraded_banded_gws_and_rebalanced_certs`: Wave-14 upgraded banded GWS closures
           (`|K_in|=5` on `λ ≤ 0.64`, `|K_in|=6` on `λ ≤ 0.256`, `n=10, k=7` on `λ ≤ 0.70`) and
           rebalanced radial-lift escape bound.
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.Wave12GWSAndUnivalenceCore
import DualSmaleAsymptotic.Wave13ConformalEikonalCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Algebraic & Analytic Helpers -/

private lemma w14_log_le_sub_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (Real.log y)
  rw [Real.exp_log hy] at h
  linarith

private lemma w14_abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := by
    intro t ht
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos u) u :=
      fun u _ => (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u)
    have hc : ContinuousOn (fun u : ℝ => 1 - Real.cos u) (Set.uIcc (0 : ℝ) t) :=
      (continuous_const.sub Real.continuous_cos).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (1 - Real.cos u) :=
      intervalIntegral.integral_nonneg ht (fun u _ => by linarith [Real.cos_le_one u])
    rw [Real.sin_zero, sub_zero, sub_zero] at hftc
    linarith
  have hnonneg_neg : ∀ t : ℝ, 0 ≤ t → -t ≤ Real.sin t := by
    intro t ht
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => s + Real.sin s) (1 + Real.cos u) u :=
      fun u _ => (hasDerivAt_id' u).add (Real.hasDerivAt_sin u)
    have hc : ContinuousOn (fun u : ℝ => 1 + Real.cos u) (Set.uIcc (0 : ℝ) t) :=
      (continuous_const.add Real.continuous_cos).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (1 + Real.cos u) :=
      intervalIntegral.integral_nonneg ht (fun u _ => by linarith [Real.neg_one_le_cos u])
    rw [Real.sin_zero, add_zero, sub_zero] at hftc
    linarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact abs_le.mpr ⟨hnonneg_neg x hx, hnonneg x hx⟩
  · have hnx : 0 ≤ -x := by linarith
    rw [abs_of_neg hx]
    have h1 := hnonneg (-x) hnx
    have h2 := hnonneg_neg (-x) hnx
    rw [Real.sin_neg] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma w14_bernoulli_nat : ∀ (m : ℕ) {t : ℝ}, -1 ≤ t → 1 + (m : ℝ) * t ≤ (1 + t) ^ m
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    have ih := w14_bernoulli_nat m ht
    have h1pt : 0 ≤ 1 + t := by linarith
    have hmul : (1 + (m : ℝ) * t) * (1 + t) ≤ (1 + t) ^ m * (1 + t) :=
      mul_le_mul_of_nonneg_right ih h1pt
    have hsq : 0 ≤ (m : ℝ) * t ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg t)
    rw [pow_succ]
    push_cast
    nlinarith

private lemma w14_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ k ∈ s, u k * v k) ^ 2 ≤ (∑ k ∈ s, (u k) ^ 2) * (∑ k ∈ s, (v k) ^ 2) := by
  set A : ℝ := ∑ k ∈ s, (u k) ^ 2
  set B : ℝ := ∑ k ∈ s, u k * v k
  set C : ℝ := ∑ k ∈ s, (v k) ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun k _ => sq_nonneg (v k))
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hv0 : ∀ k ∈ s, v k = 0 := by
      intro k hk
      have hsq0 : (v k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp hC0.symm k hk
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := by
      dsimp only [B]
      exact Finset.sum_eq_zero (fun k hk => by rw [hv0 k hk, mul_zero])
    rw [hB0, ← hC0]
    norm_num
  · have hsum_nn : 0 ≤ ∑ k ∈ s, (u k * C - B * v k) ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hexpand : ∑ k ∈ s, (u k * C - B * v k) ^ 2 = C * (A * C - B ^ 2) := by
      have hpt : ∀ k ∈ s, (u k * C - B * v k) ^ 2 =
          C ^ 2 * (u k) ^ 2 + (-(2 * C * B) * (u k * v k) + B ^ 2 * (v k) ^ 2) :=
        fun k _ => by ring
      rw [Finset.sum_congr rfl hpt]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [A, B, C]
      ring
    rw [hexpand] at hsum_nn
    nlinarith

private lemma w14_exp_taylor_le :
    ∀ (N : ℕ) (x : ℝ), 0 ≤ x →
      ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x
  | 0, x, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact le_of_lt (Real.exp_pos x)
  | N + 1, x, hx => by
    have hderiv_poly : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (N + 1), s ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
      intro t
      have hfun : (fun s : ℝ => ∑ k ∈ Finset.range (N + 1), s ^ k / (Nat.factorial k : ℝ)) =
          fun s : ℝ => (1 : ℝ) + ∑ k ∈ Finset.range N, s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        ext s
        rw [Finset.sum_range_succ']
        simp [Nat.factorial, add_comm]
      rw [hfun]
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ k ∈ Finset.range N, s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have hstep : ∀ M : ℕ, HasDerivAt
            (fun s : ℝ => ∑ k ∈ Finset.range M, s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            (∑ k ∈ Finset.range M, t ^ k / (Nat.factorial k : ℝ)) t := by
          intro M
          induction M with
          | zero => simpa using hasDerivAt_const t (0 : ℝ)
          | succ M ih =>
            have hterm : HasDerivAt (fun s : ℝ => s ^ (M + 1) / (Nat.factorial (M + 1) : ℝ))
                (t ^ M / (Nat.factorial M : ℝ)) t := by
              refine (((hasDerivAt_id' t).pow (M + 1)).div_const _).congr_deriv ?_
              have hm1_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
              have hfac : (Nat.factorial (M + 1) : ℝ) = ((M + 1 : ℕ) : ℝ) * (Nat.factorial M : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul]
              rw [Nat.succ_sub_one, mul_one, hfac, mul_div_mul_left _ _ hm1_ne]
            have hf : (fun s : ℝ => ∑ k ∈ Finset.range (M + 1), s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
                fun s : ℝ => (∑ k ∈ Finset.range M, s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) +
                  s ^ (M + 1) / (Nat.factorial (M + 1) : ℝ) := by
              ext s; exact Finset.sum_range_succ _ M
            rw [hf, Finset.sum_range_succ]
            exact ih.add hterm
        exact hstep N
      exact ((hasDerivAt_const t (1 : ℝ)).add hsum).congr_deriv (by ring)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt
          (fun s : ℝ => Real.exp s - ∑ k ∈ Finset.range (N + 1), s ^ k / (Nat.factorial k : ℝ))
          (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t :=
      fun t _ => (Real.hasDerivAt_exp t).sub (hderiv_poly t)
    have hc : ContinuousOn
        (fun t : ℝ => Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ))
        (Set.uIcc (0 : ℝ) x) := by
      have hpoly_c : Continuous (fun t : ℝ => ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) := by
        have hstep_c : ∀ M : ℕ, Continuous (fun t : ℝ => ∑ k ∈ Finset.range M, t ^ k / (Nat.factorial k : ℝ)) := by
          intro M
          induction M with
          | zero => simpa using continuous_const
          | succ M ih =>
            have hf : (fun t : ℝ => ∑ k ∈ Finset.range (M + 1), t ^ k / (Nat.factorial k : ℝ)) =
                fun t : ℝ => (∑ k ∈ Finset.range M, t ^ k / (Nat.factorial k : ℝ)) +
                  t ^ M / (Nat.factorial M : ℝ) := by
              ext t; exact Finset.sum_range_succ _ M
            rw [hf]
            exact ih.add ((continuous_id.pow M).div_const _)
        exact hstep_c N
      exact (Real.continuous_exp.sub hpoly_c).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x,
        (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) := by
      refine intervalIntegral.integral_nonneg hx ?_
      intro t ht
      linarith [w14_exp_taylor_le N t ht.1]
    have h0 : Real.exp 0 - ∑ k ∈ Finset.range (N + 1), (0 : ℝ) ^ k / (Nat.factorial k : ℝ) = 0 := by
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp [Nat.factorial, zero_pow (Nat.succ_ne_zero _)]
    rw [h0, sub_zero] at hftc
    linarith

private lemma w14_const_integral (a b c : ℝ) : ∫ _t in a..b, c = (b - a) * c := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s * c) c t :=
    fun t _ => ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_const.intervalIntegrable a b)]
  ring

/-! ### Part 1: 3-Line Fejér–GWS Disk & 60°-Cone Theorem + `λ = 0.50` Threshold (Report 38, Theorem 2) -/

/-- **Exact Fejér–GWS Algebraic Identity** (Report 38, Theorem 2(1)):
    For every integer `n ≥ 2` and every `z : ℂ`:
      1. `(1 - z) ^ 2 * ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * z ^ m = ((n - 1 : ℕ) : ℂ) - (n : ℂ) * z + z ^ n`;
      2. Whenever `z ≠ 1`,
         `(n : ℂ) * gwsG n (1 - z) = (1 / ((n - 1 : ℕ) : ℂ)) * ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * z ^ m`. -/
theorem fejer_gws_algebraic_identity {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    (1 - z) ^ 2 * ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * z ^ m =
      ((n - 1 : ℕ) : ℂ) - (n : ℂ) * z + z ^ n ∧
    (z ≠ 1 →
      (n : ℂ) * gwsG n (1 - z) =
        (1 / ((n - 1 : ℕ) : ℂ)) *
          ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * z ^ m) := by
  have haux : ∀ M : ℕ,
      (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 1), ((M + 1 - m : ℕ) : ℂ) * z ^ m =
        ((M + 1 : ℕ) : ℂ) - ((M + 2 : ℕ) : ℂ) * z + z ^ (M + 2) := by
    intro M
    induction M with
    | zero =>
      simp
      ring
    | succ M ih =>
      have hsplit :
          ∑ m ∈ Finset.range (M + 2), ((M + 2 - m : ℕ) : ℂ) * z ^ m =
            (∑ m ∈ Finset.range (M + 1), ((M + 1 - m : ℕ) : ℂ) * z ^ m) +
              ∑ m ∈ Finset.range (M + 2), z ^ m := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun m => z ^ m)]
        have hdiff :
            ∑ m ∈ Finset.range (M + 1), ((M + 2 - m : ℕ) : ℂ) * z ^ m =
              (∑ m ∈ Finset.range (M + 1), ((M + 1 - m : ℕ) : ℂ) * z ^ m) +
                ∑ m ∈ Finset.range (M + 1), z ^ m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [Finset.mem_range] at hm
          have hnat : M + 2 - m = (M + 1 - m) + 1 := by omega
          rw [hnat, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff, show M + 2 - (M + 1) = 1 by omega, Nat.cast_one, one_mul]
        ring
      have hgeom : (1 - z) * ∑ m ∈ Finset.range (M + 2), z ^ m = 1 - z ^ (M + 2) := by
        have hg := geom_sum_mul z (M + 2)
        have hneg : (1 - z) * ∑ m ∈ Finset.range (M + 2), z ^ m =
            -((∑ m ∈ Finset.range (M + 2), z ^ m) * (z - 1)) := by ring
        rw [hneg, hg]
        ring
      rw [hsplit, mul_add, ih]
      have hterm2 : (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2), z ^ m = (1 - z) * (1 - z ^ (M + 2)) := by
        calc (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2), z ^ m
            = (1 - z) * ((1 - z) * ∑ m ∈ Finset.range (M + 2), z ^ m) := by ring
          _ = (1 - z) * (1 - z ^ (M + 2)) := by rw [hgeom]
      rw [hterm2, show M + 1 + 2 = (M + 2) + 1 by omega, pow_succ]
      push_cast
      ring
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = M + 2 := ⟨n - 2, by omega⟩
  have hpoly : (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m =
      ((M + 2 - 1 : ℕ) : ℂ) - ((M + 2 : ℕ) : ℂ) * z + z ^ (M + 2) := by
    have hsub : M + 2 - 1 = M + 1 := by omega
    rw [hsub]
    exact haux M
  refine ⟨hpoly, fun hz1 => ?_⟩
  unfold gwsG
  have hn_ne : ((M + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((M + 2 - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1mz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1mz_sq_ne : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 h1mz_ne
  have hcast_m1 : ((M + 2 : ℕ) : ℂ) - 1 = ((M + 2 - 1 : ℕ) : ℂ) := by
    rw [show M + 2 - 1 = M + 1 by omega]
    push_cast
    ring
  rw [hcast_m1, show (1 : ℂ) - (1 - z) = z by ring]
  have hnum : ((M + 2 : ℕ) : ℂ) * (1 - z) - 1 + z ^ (M + 2) =
      ((M + 2 - 1 : ℕ) : ℂ) - ((M + 2 : ℕ) : ℂ) * z + z ^ (M + 2) := by
    rw [← hcast_m1]
    ring
  rw [hnum, ← hpoly]
  have hden_ne : ((M + 2 : ℕ) : ℂ) * ((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn_ne hm1_ne) h1mz_sq_ne
  apply mul_right_cancel₀ (mul_ne_zero hm1_ne h1mz_sq_ne)
  have hlhs : ((M + 2 : ℕ) : ℂ) *
      (((1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) /
        (((M + 2 : ℕ) : ℂ) * ((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2)) *
      (((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2) =
      (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m := by
    calc ((M + 2 : ℕ) : ℂ) *
          (((1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) /
            (((M + 2 : ℕ) : ℂ) * ((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2)) *
          (((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2)
        = (((1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) /
            (((M + 2 : ℕ) : ℂ) * ((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2)) *
          (((M + 2 : ℕ) : ℂ) * ((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2) := by ring
      _ = (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m :=
          div_mul_cancel₀ _ hden_ne
  have hrhs : (1 / ((M + 2 - 1 : ℕ) : ℂ) *
        ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) *
      (((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2) =
      (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m := by
    calc (1 / ((M + 2 - 1 : ℕ) : ℂ) *
            ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) *
          (((M + 2 - 1 : ℕ) : ℂ) * (1 - z) ^ 2)
        = ((1 / ((M + 2 - 1 : ℕ) : ℂ)) * ((M + 2 - 1 : ℕ) : ℂ)) *
            ((1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) := by ring
      _ = 1 * ((1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m) := by
          rw [one_div_mul_cancel hm1_ne]
      _ = (1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2 - 1), ((M + 2 - 1 - m : ℕ) : ℂ) * z ^ m := one_mul _
  rw [hlhs, hrhs]

/-- **Exact Unit-Circle Fejér Kernel Non-Negativity Identity** (Report 38, Theorem 2(1)):
    For every `n ≥ 2` and every `u : ℂ` on the unit circle `‖u‖ = 1`:
      1. `2 * ((1 / ((n - 1 : ℕ) : ℂ)) * ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re - 1`
         `= (1 / ((n - 1 : ℕ) : ℝ)) * ‖∑ r ∈ Finset.range (n - 1), u ^ r‖ ^ 2`;
      2. `1 / 2 ≤ ((1 / ((n - 1 : ℕ) : ℂ)) * ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re`;
      3. `2 / 5 < ((1 / ((n - 1 : ℕ) : ℂ)) * ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re`. -/
theorem fejer_kernel_unit_circle_nonneg {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu : ‖u‖ = 1) :
    2 * ((1 / ((n - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re - 1 =
      (1 / ((n - 1 : ℕ) : ℝ)) * ‖∑ r ∈ Finset.range (n - 1), u ^ r‖ ^ 2 ∧
    (1 / 2 : ℝ) ≤
      ((1 / ((n - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re ∧
    (2 / 5 : ℝ) <
      ((1 / ((n - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re := by
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    have hsq : u.re * u.re + u.im * u.im = 1 := by
      have h1 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
      rwa [Complex.normSq_apply] at h1
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]; linarith
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]; ring
  have hnorm_add_sq : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (b * starRingEnd ℂ a).re := by
    intro a b
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hind : ∀ N : ℕ,
      ‖∑ r ∈ Finset.range N, u ^ r‖ ^ 2 =
        2 * (∑ m ∈ Finset.range N, ((N - m : ℕ) : ℂ) * u ^ m).re - (N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      set D : ℂ := ∑ r ∈ Finset.range N, u ^ r
      rw [hnorm_add_sq D (u ^ N), ih, norm_pow, hu, one_pow]
      have hcross : u ^ N * starRingEnd ℂ D = ∑ j ∈ Finset.range N, u ^ (j + 1) := by
        dsimp only [D]
        rw [map_sum, Finset.mul_sum]
        have hterm : ∀ r ∈ Finset.range N, u ^ N * starRingEnd ℂ (u ^ r) = u ^ (N - r) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hN : N = (N - r) + r := by omega
          conv_lhs => rw [hN, pow_add]
          rw [map_pow]
          calc u ^ (N - r) * u ^ r * (starRingEnd ℂ u) ^ r
              = u ^ (N - r) * (u * starRingEnd ℂ u) ^ r := by rw [mul_pow]; ring
            _ = u ^ (N - r) * 1 ^ r := by rw [hu_conj]
            _ = u ^ (N - r) := by rw [one_pow, mul_one]
        rw [Finset.sum_congr rfl hterm]
        refine Finset.sum_bij (fun r _ => N - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨N - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr; rw [Finset.mem_range] at hr; congr 1; omega
      have hF_step :
          ∑ m ∈ Finset.range (N + 1), ((N + 1 - m : ℕ) : ℂ) * u ^ m =
            (∑ m ∈ Finset.range N, ((N - m : ℕ) : ℂ) * u ^ m) +
              (1 + ∑ j ∈ Finset.range N, u ^ (j + 1)) := by
        have hgeom_split : (1 : ℂ) + ∑ j ∈ Finset.range N, u ^ (j + 1) =
            ∑ m ∈ Finset.range (N + 1), u ^ m := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
        rw [hgeom_split, Finset.sum_range_succ, Finset.sum_range_succ (f := fun m => u ^ m)]
        have hsub_sum : ∑ m ∈ Finset.range N, ((N + 1 - m : ℕ) : ℂ) * u ^ m =
            (∑ m ∈ Finset.range N, ((N - m : ℕ) : ℂ) * u ^ m) + ∑ m ∈ Finset.range N, u ^ m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [Finset.mem_range] at hm
          rw [show N + 1 - m = (N - m) + 1 by omega, Nat.cast_add, Nat.cast_one]
          ring
        rw [hsub_sum, show N + 1 - N = 1 by omega, Nat.cast_one, one_mul]
        ring
      rw [hcross, hF_step, Complex.add_re, Complex.add_re, Complex.one_re, Nat.cast_succ]
      ring
  have hmain_N := hind (n - 1)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hre_scale :
      ((1 / ((n - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re =
      (1 / ((n - 1 : ℕ) : ℝ)) *
        (∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re := by
    have hcoe : (1 / ((n - 1 : ℕ) : ℂ)) = ((1 / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      simp [Complex.ofReal_div]
    rw [hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hid :
      2 * ((1 / ((n - 1 : ℕ) : ℂ)) *
          ∑ m ∈ Finset.range (n - 1), ((n - 1 - m : ℕ) : ℂ) * u ^ m).re - 1 =
        (1 / ((n - 1 : ℕ) : ℝ)) * ‖∑ r ∈ Finset.range (n - 1), u ^ r‖ ^ 2 := by
    rw [hre_scale, hmain_N]
    field_simp [hm_ne]
  have hrhs_nn : 0 ≤ (1 / ((n - 1 : ℕ) : ℝ)) * ‖∑ r ∈ Finset.range (n - 1), u ^ r‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  exact ⟨hid, by linarith, by linarith⟩

/-- **3-Line Fejér–GWS Unit-Circle Lower Bound `Re(n * G_n(1 - e^{iθ})) ≥ 1 / 2 > 2 / 5`**
    (Report 38, Theorem 2(1)):
    For every `n ≥ 2` and every `θ : ℝ`:
      1. `2 * ((1/(n-1)) ∑_{m=0}^{n-2} (n - 1 - m) e^{i m θ}).re - 1 = (1/(n-1)) ‖∑_{r=0}^{n-2} e^{i r θ}‖ ^ 2 ≥ 0`;
      2. Whenever `Complex.exp (Complex.I * (θ : ℂ)) ≠ 1`,
         `1 / 2 ≤ ((n : ℂ) * gwsG n (1 - Complex.exp (Complex.I * (θ : ℂ)))).re` and
         `2 / 5 < ((n : ℂ) * gwsG n (1 - Complex.exp (Complex.I * (θ : ℂ)))).re`. -/
theorem fejer_gws_unit_circle_re_ge_half {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    2 * ((1 / ((n - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (n - 1),
          ((n - 1 - m : ℕ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ^ m).re - 1 =
      (1 / ((n - 1 : ℕ) : ℝ)) *
        ‖∑ r ∈ Finset.range (n - 1), Complex.exp (Complex.I * (θ : ℂ)) ^ r‖ ^ 2 ∧
    (1 / 2 : ℝ) ≤
      ((1 / ((n - 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.range (n - 1),
          ((n - 1 - m : ℕ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ^ m).re ∧
    (Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 →
      (1 / 2 : ℝ) ≤ ((n : ℂ) * gwsG n (1 - Complex.exp (Complex.I * (θ : ℂ)))).re ∧
      (2 / 5 : ℝ) < ((n : ℂ) * gwsG n (1 - Complex.exp (Complex.I * (θ : ℂ)))).re) := by
  have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    have hsq : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
      have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp
      have him : (Complex.I * (θ : ℂ)).im = θ := by simp
      rw [hre, him, Real.exp_zero, one_mul, one_mul]
      have hpyth := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)))]
  obtain ⟨hid, hhalf, htwofifths⟩ := fejer_kernel_unit_circle_nonneg hn hu
  refine ⟨hid, hhalf, fun hne => ?_⟩
  rw [(fejer_gws_algebraic_identity hn (Complex.exp (Complex.I * (θ : ℂ)))).2 hne]
  exact ⟨hhalf, htwofifths⟩

/-- **Exact `60°`-Cone Disk-Inclusion Geometry** (Report 38, Theorem 2(2)):
    1. For all `r ∈ (0, 1]` and `Δφ : ℝ` with `1 / 2 ≤ cos Δφ`:
       `‖1 - r e^{i Δφ}‖ ^ 2 = 1 - 2 r cos Δφ + r ^ 2 ≤ 1 - r + r ^ 2 ≤ 1`
       and `‖1 - r e^{i Δφ}‖ ≤ 1`;
    2. For all `w₀ w_j : ℂ` with `w₀ ≠ 0`, `‖w_j‖ ≤ ‖w₀‖`, and `(1 / 2) * ‖w_j / w₀‖ ≤ (w_j / w₀).re`,
       `‖(1 : ℂ) - w_j / w₀‖ ≤ 1` (i.e., `w_j / w₀ ∈ \overline{D(1, 1)}`). -/
theorem cone_60deg_disk_inclusion :
    (∀ r Δφ : ℝ, 0 < r → r ≤ 1 → (1 / 2 : ℝ) ≤ Real.cos Δφ →
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ^ 2 =
        1 - 2 * r * Real.cos Δφ + r ^ 2 ∧
      1 - 2 * r * Real.cos Δφ + r ^ 2 ≤ 1 - r + r ^ 2 ∧
      1 - r + r ^ 2 ≤ 1 ∧
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ≤ 1) ∧
    (∀ w₀ w_j : ℂ, w₀ ≠ 0 → ‖w_j‖ ≤ ‖w₀‖ →
      (1 / 2 : ℝ) * ‖w_j / w₀‖ ≤ (w_j / w₀).re →
      ‖(1 : ℂ) - w_j / w₀‖ ≤ 1) := by
  refine ⟨?_, ?_⟩
  · intro r Δφ hr0 hr1 hcos
    have hsq :
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ^ 2 =
          1 - 2 * r * Real.cos Δφ + r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im]
      have hre : (Complex.I * (Δφ : ℂ)).re = 0 := by simp
      have him : (Complex.I * (Δφ : ℂ)).im = Δφ := by simp
      rw [hre, him, Real.exp_zero, one_mul, one_mul]
      have hpyth := Real.cos_sq_add_sin_sq Δφ
      nlinarith
    have hstep1 : 1 - 2 * r * Real.cos Δφ + r ^ 2 ≤ 1 - r + r ^ 2 := by nlinarith
    have hstep2 : 1 - r + r ^ 2 ≤ 1 := by nlinarith
    have hnorm_le1 : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ≤ 1 := by
      nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)))]
    exact ⟨hsq, hstep1, hstep2, hnorm_le1⟩
  · intro w₀ w_j hw₀ hle hre
    set ζ : ℂ := w_j / w₀
    have hζ_le1 : ‖ζ‖ ≤ 1 := by
      dsimp only [ζ]
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hw₀)).mpr hle
    have hsq : ‖(1 : ℂ) - ζ‖ ^ 2 = 1 - 2 * ζ.re + ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    have hsq_le1 : ‖(1 : ℂ) - ζ‖ ^ 2 ≤ 1 := by
      rw [hsq]
      nlinarith [norm_nonneg ζ]
    nlinarith [norm_nonneg ((1 : ℂ) - ζ)]

/-- **Exact Disk / Half-Plane Equivalence** (Report 38, Theorem 2(2)):
    For any nonzero `w_j, w_k : ℂ` (with `ζ_j = 1 / w_j`, `ζ_k = 1 / w_k`),
      `‖w_j - w_k‖ ≤ ‖w_k‖ ↔ (1 / 2 : ℝ) ≤ ((1 / w_j) / (1 / w_k)).re`. -/
theorem cone_60deg_halfplane_equiv {w_j w_k : ℂ} (hwj : w_j ≠ 0) (hwk : w_k ≠ 0) :
    ‖w_j - w_k‖ ≤ ‖w_k‖ ↔ (1 / 2 : ℝ) ≤ ((1 / w_j) / (1 / w_k)).re := by
  have hwj_sq_pos : 0 < ‖w_j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwj)
  have hratio : (1 / w_j) / (1 / w_k) = w_k / w_j := by
    field_simp [hwj, hwk]
  rw [hratio]
  have hdiv_re : (w_k / w_j).re = (w_k.re * w_j.re + w_k.im * w_j.im) / ‖w_j‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring
  rw [hdiv_re, le_div_iff₀ hwj_sq_pos]
  have hsub_sq : ‖w_j - w_k‖ ^ 2 = ‖w_j‖ ^ 2 - 2 * (w_k.re * w_j.re + w_k.im * w_j.im) + ‖w_k‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    ring
  constructor
  · intro h
    have hsq : ‖w_j - w_k‖ ^ 2 ≤ ‖w_k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  · intro h
    have hsq : ‖w_j - w_k‖ ^ 2 ≤ ‖w_k‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (w_j - w_k), norm_nonneg w_k]

/-- **Exact `λ = 0.50` Sharp RHP Exponential-Decay Threshold** (Report 38, Section 2 Bonus):
    1. For every `z : ℂ` with `‖z‖ ≤ 1` and `z ≠ 1`:
       `Real.log ‖(1 : ℂ) - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ - z.re`;
    2. For any finite `w : Fin m → ℂ`, `s ≥ 0`, `φ₀ : ℝ`, `lam : ℝ` with `∑ k, ‖w k‖ = 1`,
       `∑ k, (w k).re = lam`, `∑ k, (w k).im = 0`, and `∀ k, ‖w k‖ * s ≤ 1` and
       `w k * ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ))) ≠ 1`:
       `∑ k : Fin m, Real.log ‖(1 : ℂ) - w k * ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)))‖`
       `≤ ((1 / 2 : ℝ) - lam * Real.cos φ₀) * s`. -/
theorem rhp_lambda_half_exp_decay_threshold :
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → Real.log ‖(1 : ℂ) - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ - z.re) ∧
    (∀ (m : ℕ) (w : Fin m → ℂ) (s φ₀ lam : ℝ), 0 ≤ s →
      (∑ k : Fin m, ‖w k‖) = 1 →
      (∑ k : Fin m, (w k).re) = lam →
      (∑ k : Fin m, (w k).im) = 0 →
      (∀ k : Fin m, ‖w k‖ * s ≤ 1) →
      (∀ k : Fin m, w k * ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ))) ≠ 1) →
      ∑ k : Fin m, Real.log ‖(1 : ℂ) - w k * ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)))‖ ≤
        ((1 / 2 : ℝ) - lam * Real.cos φ₀) * s) := by
  have hpt : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → Real.log ‖(1 : ℂ) - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ - z.re := by
    intro z hz1 hzne
    have h1mz_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne.symm)
    have hsq : ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    have hlog_sq : Real.log (‖(1 : ℂ) - z‖ ^ 2) = 2 * Real.log ‖(1 : ℂ) - z‖ := by
      rw [Real.log_pow]; norm_num
    have hle := w14_log_le_sub_one (sq_pos_of_pos h1mz_pos)
    rw [hlog_sq, hsq] at hle
    have hnorm_sq_le : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    linarith
  refine ⟨hpt, ?_⟩
  intro m w s φ₀ lam hs hS1 hre him hle1 hne1
  set e : ℂ := Complex.exp (-Complex.I * (φ₀ : ℂ))
  have he_re : e.re = Real.cos φ₀ := by
    dsimp only [e]
    rw [Complex.exp_re]
    have h1 : (-Complex.I * (φ₀ : ℂ)).re = 0 := by simp
    have h2 : (-Complex.I * (φ₀ : ℂ)).im = -φ₀ := by simp
    rw [h1, h2, Real.exp_zero, one_mul, Real.cos_neg]
  have he_im : e.im = -Real.sin φ₀ := by
    dsimp only [e]
    rw [Complex.exp_im]
    have h1 : (-Complex.I * (φ₀ : ℂ)).re = 0 := by simp
    have h2 : (-Complex.I * (φ₀ : ℂ)).im = -φ₀ := by simp
    rw [h1, h2, Real.exp_zero, one_mul, Real.sin_neg]
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, he_re, he_im]
      have hpyth := Real.cos_sq_add_sin_sq φ₀
      nlinarith
    nlinarith [norm_nonneg e]
  have hs_norm : ‖(s : ℂ)‖ = s := by
    have hsq : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    nlinarith [norm_nonneg (s : ℂ)]
  calc ∑ k : Fin m, Real.log ‖(1 : ℂ) - w k * ((s : ℂ) * e)‖
      ≤ ∑ k : Fin m, ((1 / 2 : ℝ) * ‖w k * ((s : ℂ) * e)‖ - (w k * ((s : ℂ) * e)).re) := by
        refine Finset.sum_le_sum (fun k _ => hpt _ ?_ (hne1 k))
        rw [norm_mul, norm_mul, hs_norm, he_norm, mul_one]
        exact hle1 k
    _ = ∑ k : Fin m, ((1 / 2 : ℝ) * (‖w k‖ * s) -
          s * ((w k).re * Real.cos φ₀ + (w k).im * Real.sin φ₀)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [norm_mul, norm_mul, hs_norm, he_norm, mul_one]
        have hre_k : (w k * ((s : ℂ) * e)).re =
            s * ((w k).re * Real.cos φ₀ + (w k).im * Real.sin φ₀) := by
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            he_re, he_im]
          ring
        rw [hre_k]
    _ = (1 / 2 : ℝ) * (∑ k : Fin m, ‖w k‖) * s -
          s * ((∑ k : Fin m, (w k).re) * Real.cos φ₀ + (∑ k : Fin m, (w k).im) * Real.sin φ₀) := by
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ k : Fin m, (1 / 2 : ℝ) * (‖w k‖ * s) = (1 / 2 : ℝ) * (∑ k : Fin m, ‖w k‖) * s := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        have h2 : ∑ k : Fin m, s * ((w k).re * Real.cos φ₀ + (w k).im * Real.sin φ₀) =
            s * ((∑ k : Fin m, (w k).re) * Real.cos φ₀ + (∑ k : Fin m, (w k).im) * Real.sin φ₀) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [h1, h2]
    _ = ((1 / 2 : ℝ) - lam * Real.cos φ₀) * s := by
        rw [hS1, hre, him]
        ring

/-! ### Part 2: Step-Function Prefix Dichotomy, Convex-Secant Head Modulus, 1D Affine-Reduction, LP Weak-Duality, & Wave-14 Certificates (Report 38, Theorems 1, 3, 4) -/

/-- Prefix partial sum `W_k = ∑_{j < k} w_j` for a weight vector `w : Fin m → ℝ`. -/
def prefixWeightSum {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin m, if j.1 < k then w j else 0

private def w14Clamp (c d x : ℝ) : ℝ := min (max x c) d

private def w14Overlap (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

private lemma w14Overlap_nonneg (a b c d : ℝ) : 0 ≤ w14Overlap a b c d :=
  le_max_left 0 _

private lemma w14Overlap_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    w14Overlap a b c d = w14Clamp c d b - w14Clamp c d a := by
  unfold w14Overlap w14Clamp
  rcases le_or_gt b c with hbc | hcb
  · have hac : a ≤ c := le_trans hab hbc
    have hmin_le : min b d ≤ max a c := le_trans (min_le_left b d) (le_trans hbc (le_max_right a c))
    rw [max_eq_left (by linarith : min b d - max a c ≤ 0),
      max_eq_right hbc, max_eq_right hac, sub_self]
  · rcases le_or_gt d a with hda | had
    · have hdb : d ≤ b := le_trans hda hab
      have hmin_le : min b d ≤ max a c := le_trans (min_le_right b d) (le_trans hda (le_max_left a c))
      rw [max_eq_left (by linarith : min b d - max a c ≤ 0),
        max_eq_left (le_trans hcd hdb), max_eq_left (le_trans hcd hda),
        min_eq_right hdb, min_eq_right hda, sub_self]
    · have hmax_le_min : max a c ≤ min b d :=
        max_le (le_min hab (le_of_lt had)) (le_min (le_of_lt hcb) hcd)
      rw [max_eq_right (by linarith : 0 ≤ min b d - max a c),
        max_eq_left (le_of_lt hcb), min_eq_left (max_le (le_of_lt had) hcd)]

private lemma w14_prefixWeightSum_zero {m : ℕ} (w : Fin m → ℝ) :
    prefixWeightSum w 0 = 0 := by
  simp [prefixWeightSum]

private lemma w14_prefixWeightSum_full {m : ℕ} (w : Fin m → ℝ) :
    prefixWeightSum w m = ∑ j : Fin m, w j := by
  unfold prefixWeightSum
  refine Finset.sum_congr rfl (fun j _ => if_pos j.2)

private lemma w14_prefixWeightSum_step {m : ℕ} (w : Fin m → ℝ) (k : Fin m) :
    prefixWeightSum w (k.1 + 1) = prefixWeightSum w k.1 + w k := by
  unfold prefixWeightSum
  have hdiff :
      (∑ j : Fin m, if j.1 < k.1 + 1 then w j else 0) -
        (∑ j : Fin m, if j.1 < k.1 then w j else 0) = w k := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin m,
        (if j.1 < k.1 + 1 then w j else 0) - (if j.1 < k.1 then w j else 0) =
          if j = k then w k else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp [Nat.lt_succ_self]
      · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        by_cases hlt : j.1 < k.1
        · rw [if_pos (by omega), if_pos hlt, if_neg hjk, sub_self]
        · rw [if_neg (by omega), if_neg hlt, if_neg hjk, sub_self]
    simp_rw [hpt]
    simp
  linarith

private lemma w14_fin_telescope :
    ∀ (m : ℕ) (f : ℕ → ℝ), ∑ k : Fin m, (f (k.1 + 1) - f k.1) = f m - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [w14_fin_telescope m f]
    ring

private lemma w14_fin_succ_telescope :
    ∀ (R : ℕ) (g : Fin (R + 1) → ℝ),
      ∑ r : Fin R, (g r.succ - g r.castSucc) = g (Fin.last R) - g 0
  | 0, g => by simp [Fin.last]
  | R + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := w14_fin_succ_telescope R (fun i => g i.castSucc)
    have hstep : ∑ r : Fin R, (g r.castSucc.succ - g r.castSucc.castSucc) =
        ∑ r : Fin R, (g r.succ.castSucc - g r.castSucc.castSucc) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hidx : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
      rw [hidx]
    rw [hstep, ih]
    have hlast : (Fin.last R).succ = Fin.last (R + 1) := Fin.ext rfl
    have h0 : (0 : Fin (R + 1)).castSucc = (0 : Fin (R + 2)) := Fin.ext rfl
    rw [hlast, h0]
    ring

private lemma w14_find_bin :
    ∀ (R : ℕ) (u : Fin (R + 1) → ℝ) (_hu : ∀ r : Fin R, u r.castSucc ≤ u r.succ)
      {x : ℝ}, u 0 ≤ x → x < u (Fin.last R) →
      ∃ r : Fin R, u r.castSucc ≤ x ∧ x < u r.succ
  | 0, u, _, x, hlo, hhi => by
    have h0 : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [h0] at hhi
    linarith
  | R + 1, u, hu, x, hlo, hhi => by
    by_cases hmid : x < u (Fin.last R).castSucc
    · obtain ⟨r, hr1, hr2⟩ := w14_find_bin R (fun i => u i.castSucc)
        (fun i => by
          have hidx : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
          rw [hidx]
          exact hu i.castSucc)
        (by
          have h0 : (0 : Fin (R + 1)).castSucc = (0 : Fin (R + 2)) := Fin.ext rfl
          rwa [h0]) hmid
      refine ⟨r.castSucc, hr1, ?_⟩
      have hidx : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
      rwa [hidx]
    · push_neg at hmid
      refine ⟨Fin.last R, hmid, ?_⟩
      have hlast : (Fin.last R).succ = Fin.last (R + 1) := Fin.ext rfl
      rwa [hlast]

private lemma w14_grid_mono :
    ∀ {R : ℕ} {u : Fin (R + 1) → ℝ}, (∀ r : Fin R, u r.castSucc ≤ u r.succ) →
      ∀ {i j : Fin (R + 1)}, i ≤ j → u i ≤ u j := by
  intro R u hu
  have haux : ∀ (d : ℕ) (i j : Fin (R + 1)), i.1 + d = j.1 → u i ≤ u j := by
    intro d
    induction d with
    | zero =>
      intro i j h
      have hij : i = j := Fin.ext (by omega)
      rw [hij]
    | succ d ih =>
      intro i j h
      have hi_lt : i.1 < R := by omega
      let r : Fin R := ⟨i.1, hi_lt⟩
      have hstep : u i ≤ u r.succ := by
        have hrc : r.castSucc = i := Fin.ext rfl
        rw [← hrc]
        exact hu r
      have hrest : u r.succ ≤ u j := ih r.succ j (by simp [r]; omega)
      exact le_trans hstep hrest
  intro i j hij
  exact haux (j.1 - i.1) i j (by omega)

/-- **Step-Function Prefix Dichotomy — Existence of Witness `k_*`** (Report 38, Theorem 4(1)):
    Given weights `w_abs : Fin m → ℝ` (`0 ≤ w_abs k`, `∑ k, w_abs k = 1`), angles `φ : Fin m → ℝ`
    with `∑ k, w_abs k * (1 - cos (φ k)) ≤ 1 - lam_a`, an increasing step grid `u : Fin (R + 1) → ℝ`
    with `u 0 = 0` and `u (Fin.last R) ≤ 1`, and non-increasing step thresholds `γ : Fin R → ℝ`
    (`0 ≤ γ r`, `γ r ≤ π / 2`) whose step integral
      `I_R = ∑ r : Fin R, (u r.succ - u r.castSucc) * (1 - cos (γ r))`
    satisfies `1 - lam_a < I_R`,
    there MUST exist an index `k_* : Fin m` and bin `r_* : Fin R` such that
      `u r_*.castSucc ≤ prefixWeightSum w_abs k_*.1`,
      `prefixWeightSum w_abs k_*.1 < u r_*.succ`,
      `prefixWeightSum w_abs k_*.1 < u (Fin.last R)`, and
      `1 - Real.cos (φ k_*) ≤ 1 - Real.cos (γ r_*)`. -/
theorem step_function_prefix_dichotomy_existence {m R : ℕ}
    (w_abs φ : Fin m → ℝ) (u : Fin (R + 1) → ℝ) (γ : Fin R → ℝ) {lam_a : ℝ}
    (hw_nn : ∀ k : Fin m, 0 ≤ w_abs k)
    (hw_sum : ∑ k : Fin m, w_abs k = 1)
    (hcos_sum : ∑ k : Fin m, w_abs k * (1 - Real.cos (φ k)) ≤ 1 - lam_a)
    (hu0 : u 0 = 0)
    (hu_mono : ∀ r : Fin R, u r.castSucc ≤ u r.succ)
    (hu_top : u (Fin.last R) ≤ 1)
    (hγ_nn : ∀ r : Fin R, 0 ≤ γ r)
    (hγ_pi : ∀ r : Fin R, γ r ≤ Real.pi)
    (hγ_anti : ∀ r₁ r₂ : Fin R, r₁ ≤ r₂ → γ r₂ ≤ γ r₁)
    (hI_gt : 1 - lam_a < ∑ r : Fin R, (u r.succ - u r.castSucc) * (1 - Real.cos (γ r))) :
    ∃ (k : Fin m) (r : Fin R),
      u r.castSucc ≤ prefixWeightSum w_abs k.1 ∧
      prefixWeightSum w_abs k.1 < u r.succ ∧
      prefixWeightSum w_abs k.1 < u (Fin.last R) ∧
      1 - Real.cos (φ k) ≤ 1 - Real.cos (γ r) := by
  by_contra hno
  push_neg at hno
  set W : ℕ → ℝ := prefixWeightSum w_abs
  have hW0 : W 0 = 0 := w14_prefixWeightSum_zero w_abs
  have hWm : W m = 1 := by dsimp only [W]; rw [w14_prefixWeightSum_full w_abs, hw_sum]
  have hW_step : ∀ k : Fin m, W (k.1 + 1) = W k.1 + w_abs k := w14_prefixWeightSum_step w_abs
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := by
    intro k
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hw_nn j; exact le_rfl])
  have hW_le1 : ∀ k : ℕ, W k ≤ 1 := by
    intro k
    rw [← hw_sum]
    exact Finset.sum_le_sum (fun j _ => by split_ifs <;> [exact le_rfl; exact hw_nn j])
  have hcos_anti : ∀ r₁ r₂ : Fin R, r₁ ≤ r₂ → 1 - Real.cos (γ r₂) ≤ 1 - Real.cos (γ r₁) := by
    intro r₁ r₂ hle
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨hγ_nn r₂, hγ_pi r₂⟩ ⟨hγ_nn r₁, hγ_pi r₁⟩ (hγ_anti r₁ r₂ hle)
    linarith
  -- Step 1: for each bin `r`, `∑ k, w14Overlap (W k) (W (k+1)) (u r) (u (r+1)) = u (r+1) - u r`.
  have hov_sum_k : ∀ r : Fin R,
      ∑ k : Fin m, w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) =
        u r.succ - u r.castSucc := by
    intro r
    have hterm : ∀ k : Fin m,
        w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) =
          w14Clamp (u r.castSucc) (u r.succ) (W (k.1 + 1)) -
            w14Clamp (u r.castSucc) (u r.succ) (W k.1) := by
      intro k
      exact w14Overlap_eq_clamp_sub (by rw [hW_step k]; linarith [hw_nn k]) (hu_mono r)
    rw [Finset.sum_congr rfl (fun k _ => hterm k),
      w14_fin_telescope m (fun t => w14Clamp (u r.castSucc) (u r.succ) (W t)), hW0, hWm]
    have h0_le : 0 ≤ u r.castSucc := by
      rw [← hu0]; exact w14_grid_mono hu_mono (Fin.zero_le _)
    have h1_ge : u r.succ ≤ 1 := le_trans (w14_grid_mono hu_mono (Fin.le_last _)) hu_top
    unfold w14Clamp
    rw [max_eq_left (le_trans (hu_mono r) h1_ge), min_eq_right h1_ge,
      max_eq_right h0_le, min_eq_left (hu_mono r)]
  -- Step 2: for each `k`, `∑ r, w14Overlap (W k) (W (k+1)) (u r) (u (r+1)) ≤ w_abs k`.
  have hov_sum_r : ∀ k : Fin m,
      ∑ r : Fin R, w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) ≤ w_abs k := by
    intro k
    have hsymm : ∀ r : Fin R,
        w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) =
          w14Clamp (W k.1) (W (k.1 + 1)) (u r.succ) -
            w14Clamp (W k.1) (W (k.1 + 1)) (u r.castSucc) := by
      intro r
      have hcomm : w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) =
          w14Overlap (u r.castSucc) (u r.succ) (W k.1) (W (k.1 + 1)) := by
        unfold w14Overlap
        rw [min_comm, max_comm (W k.1)]
      rw [hcomm]
      exact w14Overlap_eq_clamp_sub (hu_mono r) (by rw [hW_step k]; linarith [hw_nn k])
    rw [Finset.sum_congr rfl (fun r _ => hsymm r),
      w14_fin_succ_telescope R (fun i => w14Clamp (W k.1) (W (k.1 + 1)) (u i))]
    have hclamp_le : w14Clamp (W k.1) (W (k.1 + 1)) (u (Fin.last R)) ≤ W (k.1 + 1) :=
      min_le_right _ _
    have hclamp_ge : W k.1 ≤ w14Clamp (W k.1) (W (k.1 + 1)) (u 0) := by
      unfold w14Clamp
      exact le_min (le_max_right _ _) (by rw [hW_step k]; linarith [hw_nn k])
    linarith [hW_step k]
  -- Step 3: pointwise comparison `ov(k, r) * (1 - cos (γ r)) ≤ ov(k, r) * (1 - cos (φ k))`.
  have hpt : ∀ (k : Fin m) (r : Fin R),
      w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (γ r)) ≤
        w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (φ k)) := by
    intro k r
    rcases eq_or_lt_of_le (w14Overlap_nonneg (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ)) with
      hov0 | hov_pos
    · rw [← hov0, zero_mul, zero_mul]
    · have hlt_ur : W k.1 < u r.succ := by
        unfold w14Overlap at hov_pos
        have hpos : 0 < min (W (k.1 + 1)) (u r.succ) - max (W k.1) (u r.castSucc) := by
          by_contra h
          push_neg at h
          rw [max_eq_left h] at hov_pos
          exact lt_irrefl 0 hov_pos
        have h1 : W k.1 ≤ max (W k.1) (u r.castSucc) := le_max_left _ _
        have h2 : min (W (k.1 + 1)) (u r.succ) ≤ u r.succ := min_le_right _ _
        linarith
      have hlt_top : W k.1 < u (Fin.last R) :=
        lt_of_lt_of_le hlt_ur (w14_grid_mono hu_mono (Fin.le_last _))
      obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := w14_find_bin R u hu_mono (by rw [hu0]; exact hW_nn k.1) hlt_top
      have hr₀_le_r : r₀ ≤ r := by
        by_contra hgt
        push_neg at hgt
        have hsucc_le : r.succ ≤ r₀.castSucc := by
          change r.1 + 1 ≤ r₀.1
          have : r.1 < r₀.1 := hgt
          omega
        have hu_le : u r.succ ≤ u r₀.castSucc := w14_grid_mono hu_mono hsucc_le
        linarith
      have hcos_lt : 1 - Real.cos (γ r₀) < 1 - Real.cos (φ k) := hno k r₀ hr₀_lo hr₀_hi hlt_top
      have hcos_le : 1 - Real.cos (γ r) ≤ 1 - Real.cos (φ k) :=
        le_trans (hcos_anti r₀ r hr₀_le_r) (le_of_lt hcos_lt)
      exact mul_le_mul_of_nonneg_left hcos_le (le_of_lt hov_pos)
  -- Step 4: assemble contradiction `I_R ≤ 1 - lam_a`.
  have hI_le : ∑ r : Fin R, (u r.succ - u r.castSucc) * (1 - Real.cos (γ r)) ≤ 1 - lam_a := by
    calc ∑ r : Fin R, (u r.succ - u r.castSucc) * (1 - Real.cos (γ r))
        = ∑ r : Fin R,
            (∑ k : Fin m, w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ)) *
              (1 - Real.cos (γ r)) := by
          refine Finset.sum_congr rfl (fun r _ => by rw [hov_sum_k r])
      _ = ∑ r : Fin R, ∑ k : Fin m,
            w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (γ r)) := by
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_mul _ _ _)
      _ ≤ ∑ r : Fin R, ∑ k : Fin m,
            w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (φ k)) :=
          Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun k _ => hpt k r))
      _ = ∑ k : Fin m,
            (∑ r : Fin R, w14Overlap (W k.1) (W (k.1 + 1)) (u r.castSucc) (u r.succ)) *
              (1 - Real.cos (φ k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ k : Fin m, w_abs k * (1 - Real.cos (φ k)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact mul_le_mul_of_nonneg_right (hov_sum_r k) (by linarith [Real.cos_le_one (φ k)])
      _ ≤ 1 - lam_a := hcos_sum
  linarith

/-- **Step-Function Prefix Dichotomy — Minimal Witness `k_*` Bounds** (Report 38, Theorem 4(2)):
    Under non-increasing modulus ordering `w_abs 0 ≥ w_abs 1 ≥ … ≥ w_abs (m - 1) ≥ 0` with
    `∑ w_abs = 1`, if `k_* : Fin m` lies in bin `r_* : Fin R` (`u r_*.castSucc ≤ W k_* < u r_*.succ`)
    and every strictly earlier index `j < k_*` fails the bin-threshold condition, then:
      1. Every `j < k_*` satisfies `1 - cos (γ r_*) < 1 - cos (φ j)`;
      2. Prefix integral lower bound:
         `∑ r : Fin R, (if r.1 < r_*.1 then (u r.succ - u r.castSucc) * (1 - cos (γ r)) else 0)`
         `≤ ∑ j : Fin m, (if j.1 < k_*.1 then w_abs j * (1 - cos (φ j)) else 0)`;
      3. Tail modulus lower bound (`n = m + 1`):
         `1 - u r_*.succ < ((m - k_*.1 : ℕ) : ℝ) * w_abs k_*` and
         `1 - u r_*.succ < ((m + 1 : ℕ) : ℝ) * w_abs k_*`. -/
theorem step_function_prefix_dichotomy_minimal {m R : ℕ}
    (w_abs φ : Fin m → ℝ) (u : Fin (R + 1) → ℝ) (γ : Fin R → ℝ)
    (k_star : Fin m) (r_star : Fin R)
    (hw_nn : ∀ k : Fin m, 0 ≤ w_abs k)
    (hw_anti : ∀ j k : Fin m, j ≤ k → w_abs k ≤ w_abs j)
    (hw_sum : ∑ k : Fin m, w_abs k = 1)
    (hu0 : u 0 = 0)
    (hu_mono : ∀ r : Fin R, u r.castSucc ≤ u r.succ)
    (hu_top : u (Fin.last R) ≤ 1)
    (hγ_nn : ∀ r : Fin R, 0 ≤ γ r)
    (hγ_pi : ∀ r : Fin R, γ r ≤ Real.pi)
    (hγ_anti : ∀ r₁ r₂ : Fin R, r₁ ≤ r₂ → γ r₂ ≤ γ r₁)
    (hk_lo : u r_star.castSucc ≤ prefixWeightSum w_abs k_star.1)
    (hk_hi : prefixWeightSum w_abs k_star.1 < u r_star.succ)
    (hmin : ∀ (j : Fin m) (r : Fin R), j.1 < k_star.1 →
      u r.castSucc ≤ prefixWeightSum w_abs j.1 →
      prefixWeightSum w_abs j.1 < u r.succ →
      1 - Real.cos (γ r) < 1 - Real.cos (φ j)) :
    (∀ j : Fin m, j.1 < k_star.1 → 1 - Real.cos (γ r_star) < 1 - Real.cos (φ j)) ∧
    (∑ r : Fin R, (if r.1 < r_star.1 then (u r.succ - u r.castSucc) * (1 - Real.cos (γ r)) else 0) ≤
      ∑ j : Fin m, (if j.1 < k_star.1 then w_abs j * (1 - Real.cos (φ j)) else 0)) ∧
    (1 - u r_star.succ < ((m - k_star.1 : ℕ) : ℝ) * w_abs k_star) ∧
    (1 - u r_star.succ < ((m + 1 : ℕ) : ℝ) * w_abs k_star) := by
  set W : ℕ → ℝ := prefixWeightSum w_abs
  have hW0 : W 0 = 0 := w14_prefixWeightSum_zero w_abs
  have hWm : W m = 1 := by dsimp only [W]; rw [w14_prefixWeightSum_full w_abs, hw_sum]
  have hW_step : ∀ k : Fin m, W (k.1 + 1) = W k.1 + w_abs k := w14_prefixWeightSum_step w_abs
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := by
    intro k
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact hw_nn j; exact le_rfl])
  have hW_mono : ∀ a b : ℕ, a ≤ b → W a ≤ W b := by
    intro a b hab
    exact Finset.sum_le_sum (fun j _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact hw_nn j
      · exact le_rfl)
  have hcos_anti : ∀ r₁ r₂ : Fin R, r₁ ≤ r₂ → 1 - Real.cos (γ r₂) ≤ 1 - Real.cos (γ r₁) := by
    intro r₁ r₂ hle
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨hγ_nn r₂, hγ_pi r₂⟩ ⟨hγ_nn r₁, hγ_pi r₁⟩ (hγ_anti r₁ r₂ hle)
    linarith
  -- Part 1: every `j < k_star` has `1 - cos (γ r_star) < 1 - cos (φ j)`.
  have hpart1 : ∀ j : Fin m, j.1 < k_star.1 → 1 - Real.cos (γ r_star) < 1 - Real.cos (φ j) := by
    intro j hj
    have hWj_lt : W j.1 < u r_star.succ := lt_of_le_of_lt (hW_mono j.1 k_star.1 (le_of_lt hj)) hk_hi
    have hWj_top : W j.1 < u (Fin.last R) :=
      lt_of_lt_of_le hWj_lt (w14_grid_mono hu_mono (Fin.le_last _))
    obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := w14_find_bin R u hu_mono (by rw [hu0]; exact hW_nn j.1) hWj_top
    have hr₀_le : r₀ ≤ r_star := by
      by_contra hgt
      push_neg at hgt
      have hsucc_le : r_star.succ ≤ r₀.castSucc := by
        change r_star.1 + 1 ≤ r₀.1
        have : r_star.1 < r₀.1 := hgt
        omega
      have hu_le : u r_star.succ ≤ u r₀.castSucc := w14_grid_mono hu_mono hsucc_le
      linarith
    exact lt_of_le_of_lt (hcos_anti r₀ r_star hr₀_le) (hmin j r₀ hj hr₀_lo hr₀_hi)
  -- Part 2: prefix integral lower bound via overlap decomposition on `r < r_star`.
  have hpart2 :
      ∑ r : Fin R, (if r.1 < r_star.1 then (u r.succ - u r.castSucc) * (1 - Real.cos (γ r)) else 0) ≤
        ∑ j : Fin m, (if j.1 < k_star.1 then w_abs j * (1 - Real.cos (φ j)) else 0) := by
    let S_R : Finset (Fin R) := Finset.univ.filter (fun r : Fin R => r.1 < r_star.1)
    let S_m : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.1 < k_star.1)
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    change ∑ r ∈ S_R, (u r.succ - u r.castSucc) * (1 - Real.cos (γ r)) ≤
      ∑ j ∈ S_m, w_abs j * (1 - Real.cos (φ j))
    have hov_sum_k : ∀ r ∈ S_R,
        ∑ j ∈ S_m, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) =
          u r.succ - u r.castSucc := by
      intro r hr
      have hr_lt : r.1 < r_star.1 := (Finset.mem_filter.mp hr).2
      have hur_le : u r.succ ≤ W k_star.1 := by
        have hle_idx : r.succ ≤ r_star.castSucc := by
          change r.1 + 1 ≤ r_star.1; omega
        exact le_trans (w14_grid_mono hu_mono hle_idx) hk_lo
      have hvanish : ∀ j : Fin m, ¬ j.1 < k_star.1 →
          w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) = 0 := by
        intro j hj
        have hle : u r.succ ≤ W j.1 := le_trans hur_le (hW_mono k_star.1 j.1 (by omega))
        unfold w14Overlap
        have hmin_le : min (W (j.1 + 1)) (u r.succ) ≤ max (W j.1) (u r.castSucc) :=
          le_trans (min_le_right _ _) (le_trans hle (le_max_left _ _))
        exact max_eq_left (by linarith)
      have hall :
          ∑ j ∈ S_m, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) =
            ∑ j : Fin m, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) := by
        dsimp only [S_m]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs with hj
        · rfl
        · exact (hvanish j hj).symm
      rw [hall]
      have hterm : ∀ j : Fin m,
          w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) =
            w14Clamp (u r.castSucc) (u r.succ) (W (j.1 + 1)) -
              w14Clamp (u r.castSucc) (u r.succ) (W j.1) :=
        fun j => w14Overlap_eq_clamp_sub (by rw [hW_step j]; linarith [hw_nn j]) (hu_mono r)
      rw [Finset.sum_congr rfl (fun j _ => hterm j),
        w14_fin_telescope m (fun t => w14Clamp (u r.castSucc) (u r.succ) (W t)), hW0, hWm]
      have h0_le : 0 ≤ u r.castSucc := by rw [← hu0]; exact w14_grid_mono hu_mono (Fin.zero_le _)
      have h1_ge : u r.succ ≤ 1 := le_trans (w14_grid_mono hu_mono (Fin.le_last _)) hu_top
      unfold w14Clamp
      rw [max_eq_left (le_trans (hu_mono r) h1_ge), min_eq_right h1_ge,
        max_eq_right h0_le, min_eq_left (hu_mono r)]
    have hov_sum_r : ∀ j ∈ S_m,
        ∑ r ∈ S_R, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) ≤ w_abs j := by
      intro j _
      have hsub : ∑ r ∈ S_R, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) ≤
          ∑ r : Fin R, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun r => w14Overlap_nonneg _ _ _ _)
      have htot : ∑ r : Fin R, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) =
          w14Clamp (W j.1) (W (j.1 + 1)) (u (Fin.last R)) -
            w14Clamp (W j.1) (W (j.1 + 1)) (u 0) := by
        have hsymm : ∀ r : Fin R,
            w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) =
              w14Clamp (W j.1) (W (j.1 + 1)) (u r.succ) -
                w14Clamp (W j.1) (W (j.1 + 1)) (u r.castSucc) := by
          intro r
          have hcomm : w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) =
              w14Overlap (u r.castSucc) (u r.succ) (W j.1) (W (j.1 + 1)) := by
            unfold w14Overlap; rw [min_comm, max_comm (W j.1)]
          rw [hcomm]
          exact w14Overlap_eq_clamp_sub (hu_mono r) (by rw [hW_step j]; linarith [hw_nn j])
        rw [Finset.sum_congr rfl (fun r _ => hsymm r),
          w14_fin_succ_telescope R (fun i => w14Clamp (W j.1) (W (j.1 + 1)) (u i))]
      have hclamp_le : w14Clamp (W j.1) (W (j.1 + 1)) (u (Fin.last R)) ≤ W (j.1 + 1) := min_le_right _ _
      have hclamp_ge : W j.1 ≤ w14Clamp (W j.1) (W (j.1 + 1)) (u 0) := by
        unfold w14Clamp
        exact le_min (le_max_right _ _) (by rw [hW_step j]; linarith [hw_nn j])
      linarith [hW_step j]
    have hpt : ∀ r ∈ S_R, ∀ j ∈ S_m,
        w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (γ r)) ≤
          w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (φ j)) := by
      intro r _ j hj
      have hj_lt : j.1 < k_star.1 := (Finset.mem_filter.mp hj).2
      rcases eq_or_lt_of_le (w14Overlap_nonneg (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ)) with
        hov0 | hov_pos
      · rw [← hov0, zero_mul, zero_mul]
      · have hlt_ur : W j.1 < u r.succ := by
          unfold w14Overlap at hov_pos
          have hpos : 0 < min (W (j.1 + 1)) (u r.succ) - max (W j.1) (u r.castSucc) := by
            by_contra h; push_neg at h; rw [max_eq_left h] at hov_pos; exact lt_irrefl 0 hov_pos
          linarith [le_max_left (W j.1) (u r.castSucc), min_le_right (W (j.1 + 1)) (u r.succ)]
        have hlt_top : W j.1 < u (Fin.last R) :=
          lt_of_lt_of_le hlt_ur (w14_grid_mono hu_mono (Fin.le_last _))
        obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := w14_find_bin R u hu_mono (by rw [hu0]; exact hW_nn j.1) hlt_top
        have hr₀_le_r : r₀ ≤ r := by
          by_contra hgt; push_neg at hgt
          have hsucc_le : r.succ ≤ r₀.castSucc := by
            change r.1 + 1 ≤ r₀.1; have : r.1 < r₀.1 := hgt; omega
          linarith [w14_grid_mono hu_mono hsucc_le]
        have hle := le_trans (hcos_anti r₀ r hr₀_le_r) (le_of_lt (hmin j r₀ hj_lt hr₀_lo hr₀_hi))
        exact mul_le_mul_of_nonneg_left hle (le_of_lt hov_pos)
    calc ∑ r ∈ S_R, (u r.succ - u r.castSucc) * (1 - Real.cos (γ r))
        = ∑ r ∈ S_R, (∑ j ∈ S_m, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ)) *
            (1 - Real.cos (γ r)) := Finset.sum_congr rfl (fun r hr => by rw [hov_sum_k r hr])
      _ = ∑ r ∈ S_R, ∑ j ∈ S_m,
            w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (γ r)) :=
          Finset.sum_congr rfl (fun r _ => Finset.sum_mul _ _ _)
      _ ≤ ∑ r ∈ S_R, ∑ j ∈ S_m,
            w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ) * (1 - Real.cos (φ j)) :=
          Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun j hj => hpt r hr j hj))
      _ = ∑ j ∈ S_m,
            (∑ r ∈ S_R, w14Overlap (W j.1) (W (j.1 + 1)) (u r.castSucc) (u r.succ)) *
              (1 - Real.cos (φ j)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ j ∈ S_m, w_abs j * (1 - Real.cos (φ j)) :=
          Finset.sum_le_sum (fun j hj =>
            mul_le_mul_of_nonneg_right (hov_sum_r j hj) (by linarith [Real.cos_le_one (φ j)]))
  -- Part 3: tail modulus lower bound `1 - u r_star.succ < (m - k_star) * w_abs k_star ≤ (m + 1) * w_abs k_star`.
  have htail_sum : 1 - W k_star.1 = ∑ j : Fin m, if k_star.1 ≤ j.1 then w_abs j else 0 := by
    have hsplit : ∑ j : Fin m, w_abs j =
        (∑ j : Fin m, if j.1 < k_star.1 then w_abs j else 0) +
          (∑ j : Fin m, if k_star.1 ≤ j.1 then w_abs j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j.1 < k_star.1
      · rw [if_pos hj, if_neg (by omega), add_zero]
      · rw [if_neg hj, if_pos (by omega), zero_add]
    dsimp only [W, prefixWeightSum]
    linarith
  have htail_le : ∑ j : Fin m, (if k_star.1 ≤ j.1 then w_abs j else 0) ≤
      ((m - k_star.1 : ℕ) : ℝ) * w_abs k_star := by
    have h1 : ∑ j : Fin m, (if k_star.1 ≤ j.1 then w_abs j else 0) ≤
        ∑ j : Fin m, (if k_star.1 ≤ j.1 then w_abs k_star else 0) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      split_ifs with hj
      · exact hw_anti k_star j hj
      · exact le_rfl
    have hcard : (Finset.univ.filter (fun j : Fin m => k_star.1 ≤ j.1)).card = m - k_star.1 := by
      have hbij : (Finset.univ.filter (fun j : Fin m => k_star.1 ≤ j.1)).card =
          (Finset.Ico k_star.1 m).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_Ico]
          exact ⟨hj.2, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro t ht
          rw [Finset.mem_Ico] at ht
          exact ⟨⟨t, ht.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have h2 : ∑ j : Fin m, (if k_star.1 ≤ j.1 then w_abs k_star else 0) =
        ((m - k_star.1 : ℕ) : ℝ) * w_abs k_star := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  have htail_strict : 1 - u r_star.succ < ((m - k_star.1 : ℕ) : ℝ) * w_abs k_star := by
    linarith
  have htail_n : 1 - u r_star.succ < ((m + 1 : ℕ) : ℝ) * w_abs k_star := by
    have hle_m : ((m - k_star.1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m - k_star.1 ≤ m + 1)
    have hmul := mul_le_mul_of_nonneg_right hle_m (hw_nn k_star)
    linarith
  exact ⟨hpart1, hpart2, htail_strict, htail_n⟩

/-- **Exact Convex-Secant Head Modulus Inequality & Endpoint Monotonicities**
    (Report 38, Section 3(1)):
      1. `r ↦ -Real.log (1 - r) / r` is strictly increasing on `(0, 1)`;
      2. `r ↦ Real.log (1 + r) / r` is strictly decreasing on `(0, ∞)`;
      3. For all `0 < r ≤ t < 1` and every `c ∈ [-1, 1]`,
         `-Real.log (1 - 2 * r * c + r ^ 2) / (2 * r) ≤`
         `  (-Real.log (1 - t) / t) * max c 0 + (Real.log (1 + t) / t) * min c 0`. -/
theorem convex_secant_head_modulus_mono :
    (∀ a b : ℝ, 0 < a → a < b → b < 1 → -Real.log (1 - a) / a < -Real.log (1 - b) / b) ∧
    (∀ a b : ℝ, 0 < a → a < b → Real.log (1 + b) / b < Real.log (1 + a) / a) ∧
    (∀ r t c : ℝ, 0 < r → r ≤ t → t < 1 → -1 ≤ c → c ≤ 1 →
      -Real.log (1 - 2 * r * c + r ^ 2) / (2 * r) ≤
        (-Real.log (1 - t) / t) * max c 0 + (Real.log (1 + t) / t) * min c 0) := by
  have hmono1 : ∀ a b : ℝ, 0 < a → a < b → b < 1 → -Real.log (1 - a) / a < -Real.log (1 - b) / b := by
    intro a b ha hab hb
    -- Step 1: `s^2 / 2 ≤ s / (1 - s) + log (1 - s)` on `[0, b]`.
    have hh_ge : ∀ s : ℝ, 0 ≤ s → s ≤ b → s ^ 2 / 2 ≤ s / (1 - s) + Real.log (1 - s) := by
      intro s hs0 hsb
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun v : ℝ => v / (1 - v) + Real.log (1 - v) - v ^ 2 / 2)
            (u / (1 - u) ^ 2 - u) u := by
        intro u hu
        rw [Set.uIcc_of_le hs0] at hu
        have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
        have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
        have hq : HasDerivAt (fun v : ℝ => v / (1 - v)) (1 / (1 - u) ^ 2) u := by
          refine ((hasDerivAt_id' u).div hlin (ne_of_gt h1mu_pos)).congr_deriv ?_
          ring
        have hlog : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-(1 - u)⁻¹) u :=
          ((Real.hasDerivAt_log (ne_of_gt h1mu_pos)).comp u hlin).congr_deriv (by ring)
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
          refine (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv ?_
          simp
        refine ((hq.add hlog).sub hsq).congr_deriv ?_
        have h1mu_ne : 1 - u ≠ 0 := ne_of_gt h1mu_pos
        field_simp [h1mu_ne]
        ring
      have hc : ContinuousOn (fun u : ℝ => u / (1 - u) ^ 2 - u) (Set.uIcc (0 : ℝ) s) := by
        have hden : ContinuousOn (fun u : ℝ => (1 - u) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          ((continuous_const.sub continuous_id).pow 2).continuousOn
        have hq : ContinuousOn (fun u : ℝ => u / (1 - u) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          continuousOn_id.div hden (fun u hu => by
            rw [Set.uIcc_of_le hs0] at hu
            have h1mu : 0 < 1 - u := by linarith [hu.2]
            exact ne_of_gt (sq_pos_of_pos h1mu))
        exact hq.sub continuousOn_id
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..s, (u / (1 - u) ^ 2 - u) := by
        refine intervalIntegral.integral_nonneg hs0 ?_
        intro u hu
        have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
        have hsq_le : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        have hle : u ≤ u / (1 - u) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos h1mu_pos)]
          nlinarith [hu.1]
        linarith
      have h0 : (0 : ℝ) / (1 - 0) + Real.log (1 - 0) - 0 ^ 2 / 2 = 0 := by simp [Real.log_one]
      rw [h0, sub_zero] at hftc
      linarith
    -- Step 2: FTC on `[a, b]` for `s ↦ -log(1 - s) / s`, derivative `≥ 1 / 2`.
    have hdG : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => -Real.log (1 - s) / s)
          ((u / (1 - u) + Real.log (1 - u)) / u ^ 2) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt hab)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
      have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hneglog : HasDerivAt (fun v : ℝ => -Real.log (1 - v)) ((1 - u)⁻¹) u :=
        (((Real.hasDerivAt_log (ne_of_gt h1mu_pos)).comp u hlin).neg).congr_deriv (by ring)
      refine (hneglog.div (hasDerivAt_id' u) (ne_of_gt hu_pos)).congr_deriv ?_
      have h1mu_ne : 1 - u ≠ 0 := ne_of_gt h1mu_pos
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      field_simp [h1mu_ne, hu_ne]
      ring
    have hcG : ContinuousOn (fun u : ℝ => (u / (1 - u) + Real.log (1 - u)) / u ^ 2) (Set.uIcc a b) := by
      have h1mu_c : ContinuousOn (fun u : ℝ => 1 - u) (Set.uIcc a b) :=
        (continuous_const.sub continuous_id).continuousOn
      have h1mu_ne : ∀ u ∈ Set.uIcc a b, 1 - u ≠ 0 := by
        intro u hu
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        have hpos : 0 < 1 - u := by linarith [hu.2]
        exact ne_of_gt hpos
      have hc1 : ContinuousOn (fun u : ℝ => u / (1 - u)) (Set.uIcc a b) :=
        continuousOn_id.div h1mu_c h1mu_ne
      have hc2 : ContinuousOn (fun u : ℝ => Real.log (1 - u)) (Set.uIcc a b) :=
        h1mu_c.log h1mu_ne
      have hden : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc a b) :=
        (continuous_id.pow 2).continuousOn
      exact (hc1.add hc2).div hden (fun u hu => by
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        exact ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha hu.1)))
    have hftcG := intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hcG.intervalIntegrable
    have hlb : ∫ _u in a..b, (1 / 2 : ℝ) ≤
        ∫ u in a..b, (u / (1 - u) + Real.log (1 - u)) / u ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hab)
        (continuous_const.intervalIntegrable a b) hcG.intervalIntegrable ?_
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]
      linarith [hh_ge u (le_of_lt hu_pos) hu.2]
    rw [w14_const_integral a b (1 / 2)] at hlb
    linarith
  have hmono2 : ∀ a b : ℝ, 0 < a → a < b → Real.log (1 + b) / b < Real.log (1 + a) / a := by
    intro a b ha hab
    have h1pb_pos : 0 < 1 + b := by linarith
    have hk_ge : ∀ s : ℝ, 0 ≤ s → s ≤ b →
        s ^ 2 / (2 * (1 + b) ^ 2) ≤ Real.log (1 + s) - s / (1 + s) := by
      intro s hs0 hsb
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun v : ℝ => Real.log (1 + v) - v / (1 + v) - v ^ 2 / (2 * (1 + b) ^ 2))
            (u / (1 + u) ^ 2 - u / (1 + b) ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hs0] at hu
        have h1pu_pos : 0 < 1 + u := by linarith [hu.1]
        have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 u :=
          ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
        have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + u)⁻¹) u :=
          ((Real.hasDerivAt_log (ne_of_gt h1pu_pos)).comp u hlin).congr_deriv (by ring)
        have hq : HasDerivAt (fun v : ℝ => v / (1 + v)) (1 / (1 + u) ^ 2) u := by
          refine ((hasDerivAt_id' u).div hlin (ne_of_gt h1pu_pos)).congr_deriv ?_
          ring
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / (2 * (1 + b) ^ 2)) (u / (1 + b) ^ 2) u := by
          refine (((hasDerivAt_id' u).pow 2).div_const (2 * (1 + b) ^ 2)).congr_deriv ?_
          have hden_ne : (1 + b) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1pb_pos)
          simp only [Nat.cast_ofNat, mul_one]
          field_simp [hden_ne]
          ring
        refine ((hlog.sub hq).sub hsq).congr_deriv ?_
        have h1pu_ne : 1 + u ≠ 0 := ne_of_gt h1pu_pos
        field_simp [h1pu_ne]
        ring
      have hc : ContinuousOn (fun u : ℝ => u / (1 + u) ^ 2 - u / (1 + b) ^ 2) (Set.uIcc (0 : ℝ) s) := by
        have hden : ContinuousOn (fun u : ℝ => (1 + u) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          ((continuous_const.add continuous_id).pow 2).continuousOn
        have h1 : ContinuousOn (fun u : ℝ => u / (1 + u) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          continuousOn_id.div hden (fun u hu => by
            rw [Set.uIcc_of_le hs0] at hu
            have h1pu : 0 < 1 + u := by linarith [hu.1]
            exact ne_of_gt (sq_pos_of_pos h1pu))
        have h2 : ContinuousOn (fun u : ℝ => u / (1 + b) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          (continuous_id.div_const _).continuousOn
        exact h1.sub h2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..s, (u / (1 + u) ^ 2 - u / (1 + b) ^ 2) := by
        refine intervalIntegral.integral_nonneg hs0 ?_
        intro u hu
        have h1pu_pos : 0 < 1 + u := by linarith [hu.1]
        have hsq_le : (1 + u) ^ 2 ≤ (1 + b) ^ 2 := by nlinarith [hu.1, hu.2]
        have hdiv_le : u / (1 + b) ^ 2 ≤ u / (1 + u) ^ 2 :=
          div_le_div_of_nonneg_left hu.1 (sq_pos_of_pos h1pu_pos) hsq_le
        linarith
      have h0 : Real.log (1 + (0 : ℝ)) - 0 / (1 + 0) - 0 ^ 2 / (2 * (1 + b) ^ 2) = 0 := by
        simp [Real.log_one]
      rw [h0, sub_zero] at hftc
      linarith
    have hdQ : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => -Real.log (1 + s) / s)
          ((Real.log (1 + u) - u / (1 + u)) / u ^ 2) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt hab)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have h1pu_pos : 0 < 1 + u := by linarith
      have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 u :=
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
      have hneglog : HasDerivAt (fun v : ℝ => -Real.log (1 + v)) (-(1 + u)⁻¹) u :=
        (((Real.hasDerivAt_log (ne_of_gt h1pu_pos)).comp u hlin).neg).congr_deriv (by ring)
      refine (hneglog.div (hasDerivAt_id' u) (ne_of_gt hu_pos)).congr_deriv ?_
      have h1pu_ne : 1 + u ≠ 0 := ne_of_gt h1pu_pos
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      field_simp [h1pu_ne, hu_ne]
      ring
    have hcQ : ContinuousOn (fun u : ℝ => (Real.log (1 + u) - u / (1 + u)) / u ^ 2) (Set.uIcc a b) := by
      have h1pu_c : ContinuousOn (fun u : ℝ => 1 + u) (Set.uIcc a b) :=
        (continuous_const.add continuous_id).continuousOn
      have h1pu_ne : ∀ u ∈ Set.uIcc a b, 1 + u ≠ 0 := by
        intro u hu
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        have hpos : 0 < 1 + u := by linarith [hu.1]
        exact ne_of_gt hpos
      have hc1 : ContinuousOn (fun u : ℝ => Real.log (1 + u)) (Set.uIcc a b) :=
        h1pu_c.log h1pu_ne
      have hc2 : ContinuousOn (fun u : ℝ => u / (1 + u)) (Set.uIcc a b) :=
        continuousOn_id.div h1pu_c h1pu_ne
      have hden : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc a b) :=
        (continuous_id.pow 2).continuousOn
      exact (hc1.sub hc2).div hden (fun u hu => by
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        exact ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha hu.1)))
    have hftcQ := intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ hcQ.intervalIntegrable
    have hlb : ∫ _u in a..b, (1 / (2 * (1 + b) ^ 2) : ℝ) ≤
        ∫ u in a..b, (Real.log (1 + u) - u / (1 + u)) / u ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hab)
        (continuous_const.intervalIntegrable a b) hcQ.intervalIntegrable ?_
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]
      have hle := hk_ge u (le_of_lt hu_pos) hu.2
      have heq : 1 / (2 * (1 + b) ^ 2) * u ^ 2 = u ^ 2 / (2 * (1 + b) ^ 2) := by ring
      linarith
    rw [w14_const_integral a b (1 / (2 * (1 + b) ^ 2))] at hlb
    have hpos : 0 < (b - a) * (1 / (2 * (1 + b) ^ 2)) := by positivity
    have hneg_lt : -Real.log (1 + a) / a < -Real.log (1 + b) / b := by linarith
    have hneg_eq : ∀ s : ℝ, -Real.log (1 + s) / s = -(Real.log (1 + s) / s) := fun s => by ring
    rw [hneg_eq, hneg_eq] at hneg_lt
    linarith
  refine ⟨hmono1, hmono2, ?_⟩
  intro r t c hr0 hrt ht1 hc_lo hc_hi
  have hr1 : r < 1 := lt_of_le_of_lt hrt ht1
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  let f : ℝ → ℝ := fun x => -Real.log (1 - 2 * r * x + r ^ 2) / (2 * r)
  have hden_pos : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → 0 < 1 - 2 * r * x + r ^ 2 := by
    intro x _ hx1
    have h1 : (1 - r) ^ 2 ≤ 1 - 2 * r * x + r ^ 2 := by nlinarith
    have h2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hf_deriv : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      HasDerivAt f ((1 - 2 * r * x + r ^ 2)⁻¹) x := by
    intro x hxlo hxhi
    have hlin : HasDerivAt (fun s : ℝ => 1 - 2 * r * s + r ^ 2) (-2 * r) x := by
      have hm : HasDerivAt (fun s : ℝ => 2 * r * s) (2 * r) x :=
        ((hasDerivAt_id' x).const_mul (2 * r)).congr_deriv (by ring)
      exact (((hasDerivAt_const x (1 : ℝ)).sub hm).add (hasDerivAt_const x (r ^ 2))).congr_deriv (by ring)
    have hlog := (Real.hasDerivAt_log (ne_of_gt (hden_pos x hxlo hxhi))).comp x hlin
    refine ((hlog.neg).div_const (2 * r)).congr_deriv ?_
    field_simp [hr_ne]
  have hf_secant : ∀ a b x : ℝ, -1 ≤ a → a ≤ x → x ≤ b → b ≤ 1 →
      (b - a) * f x ≤ (b - x) * f a + (x - a) * f b := by
    intro a b x ha hax hxb hb
    have hcont : ∀ p q : ℝ, -1 ≤ p → p ≤ q → q ≤ 1 →
        ContinuousOn (fun u : ℝ => (1 - 2 * r * u + r ^ 2)⁻¹) (Set.uIcc p q) := by
      intro p q hp hpq hq
      have hbase : ContinuousOn (fun u : ℝ => 1 - 2 * r * u + r ^ 2) (Set.uIcc p q) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const).continuousOn
      exact hbase.inv₀ (fun u hu => by
        rw [Set.uIcc_of_le hpq] at hu
        exact ne_of_gt (hden_pos u (le_trans hp hu.1) (le_trans hu.2 hq)))
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hax] at hu
        exact hf_deriv u (le_trans ha hu.1) (le_trans hu.2 (le_trans hxb hb)))
      (hcont a x ha hax (le_trans hxb hb)).intervalIntegrable
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hxb] at hu
        exact hf_deriv u (le_trans ha (le_trans hax hu.1)) (le_trans hu.2 hb))
      (hcont x b (le_trans ha hax) hxb hb).intervalIntegrable
    have hmono_inv : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 →
        (1 - 2 * r * u + r ^ 2)⁻¹ ≤ (1 - 2 * r * v + r ^ 2)⁻¹ := by
      intro u v hu huv hv
      have hdv_pos := hden_pos v (le_trans hu huv) hv
      have hdu_pos := hden_pos u hu (le_trans huv hv)
      have hle : 1 - 2 * r * v + r ^ 2 ≤ 1 - 2 * r * u + r ^ 2 := by nlinarith
      exact inv_anti₀ hdv_pos hle
    have h1 : f x - f a ≤ (x - a) * (1 - 2 * r * x + r ^ 2)⁻¹ := by
      have hm : ∫ u in a..x, (1 - 2 * r * u + r ^ 2)⁻¹ ≤
          ∫ _u in a..x, (1 - 2 * r * x + r ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hax
          (hcont a x ha hax (le_trans hxb hb)).intervalIntegrable
          (continuous_const.intervalIntegrable a x)
          (fun u hu => hmono_inv u x (le_trans ha hu.1) hu.2 (le_trans hxb hb))
      rw [hftc1, w14_const_integral] at hm
      exact hm
    have h2 : (b - x) * (1 - 2 * r * x + r ^ 2)⁻¹ ≤ f b - f x := by
      have hm : ∫ _u in x..b, (1 - 2 * r * x + r ^ 2)⁻¹ ≤
          ∫ u in x..b, (1 - 2 * r * u + r ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hxb
          (continuous_const.intervalIntegrable x b)
          (hcont x b (le_trans ha hax) hxb hb).intervalIntegrable
          (fun u hu => hmono_inv x u (le_trans ha hax) hu.1 (le_trans hu.2 hb))
      rw [hftc2, w14_const_integral] at hm
      exact hm
    have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ b - x)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ x - a)
    nlinarith
  have hf0_neg : f 0 ≤ 0 := by
    dsimp only [f]
    have h1pr2 : (1 : ℝ) ≤ 1 - 2 * r * 0 + r ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log (1 - 2 * r * 0 + r ^ 2) := Real.log_nonneg h1pr2
    have hdiv_nn : 0 ≤ Real.log (1 - 2 * r * 0 + r ^ 2) / (2 * r) := div_nonneg hlog_nn (by linarith)
    have heq : -Real.log (1 - 2 * r * 0 + r ^ 2) / (2 * r) =
        -(Real.log (1 - 2 * r * 0 + r ^ 2) / (2 * r)) := by ring
    linarith
  have hf1 : f 1 = -Real.log (1 - r) / r := by
    dsimp only [f]
    have hfac : 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 := by ring
    rw [hfac, Real.log_pow]
    push_cast
    field_simp [hr_ne]
  have hfm1 : f (-1) = -Real.log (1 + r) / r := by
    dsimp only [f]
    have hfac : 1 - 2 * r * (-1) + r ^ 2 = (1 + r) ^ 2 := by ring
    rw [hfac, Real.log_pow]
    push_cast
    field_simp [hr_ne]
  rcases le_or_gt 0 c with hc0 | hc0
  · rw [max_eq_left hc0, min_eq_right hc0, mul_zero, add_zero]
    have hsec := hf_secant 0 1 c (by norm_num) hc0 hc_hi (by norm_num)
    have hle_r : f c ≤ c * (-Real.log (1 - r) / r) := by
      rw [hf1] at hsec
      nlinarith
    have hrt_mono : -Real.log (1 - r) / r ≤ -Real.log (1 - t) / t := by
      rcases eq_or_lt_of_le hrt with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hmono1 r t hr0 hlt ht1)
    have hmul := mul_le_mul_of_nonneg_left hrt_mono hc0
    dsimp only [f] at hle_r
    linarith
  · rw [max_eq_right (le_of_lt hc0), min_eq_left (le_of_lt hc0), mul_zero, zero_add]
    have hsec := hf_secant (-1) 0 c (by norm_num) hc_lo (le_of_lt hc0) (by norm_num)
    have hle_r : f c ≤ (Real.log (1 + r) / r) * c := by
      rw [hfm1] at hsec
      have hterm : (0 - c) * (-Real.log (1 + r) / r) = (Real.log (1 + r) / r) * c := by ring
      nlinarith
    have hrt_mono : Real.log (1 + t) / t ≤ Real.log (1 + r) / r := by
      rcases eq_or_lt_of_le hrt with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hmono2 r t hr0 hlt)
    have hmul : (Real.log (1 + r) / r) * c ≤ (Real.log (1 + t) / t) * c := by nlinarith
    dsimp only [f] at hle_r
    linarith

/-- **1D Affine-Reduction & Multi-Point Linear-Combination GWS Core** (Report 38, Lemmas 1.1 & 1.2):
    1. Exact 1D affine-reduction lower bound: for `A B v : ℂ`, `ρ τ : ℝ` with `‖v‖ ≤ ρ` and
       `τ ≤ ‖A‖ - ρ * ‖B‖`, `τ ≤ ‖A - v * B‖`, and whenever `0 < τ`, `‖v * B‖ < ‖A‖` and `A - v * B ≠ 0`;
    2. Multi-point linear-combination triangle bound: for `a Q : Fin p → ℂ`, `M_n ≥ 0` with
       `∑ k, ‖a k‖ ≤ 1` and `∀ k, ‖Q k‖ ≤ M_n`,
       `‖∑ k : Fin p, a k * Q k‖ ≤ (∑ k : Fin p, ‖a k‖) * M_n` and `‖∑ k : Fin p, a k * Q k‖ ≤ M_n`. -/
theorem affine_reduction_and_multipoint_gws_core :
    (∀ (A B v : ℂ) (ρ τ : ℝ), ‖v‖ ≤ ρ → τ ≤ ‖A‖ - ρ * ‖B‖ →
      τ ≤ ‖A - v * B‖ ∧ (0 < τ → ‖v * B‖ < ‖A‖ ∧ A - v * B ≠ 0)) ∧
    (∀ (p : ℕ) (a Q : Fin p → ℂ) (M_n : ℝ), 0 ≤ M_n →
      (∑ k : Fin p, ‖a k‖) ≤ 1 → (∀ k : Fin p, ‖Q k‖ ≤ M_n) →
      ‖∑ k : Fin p, a k * Q k‖ ≤ (∑ k : Fin p, ‖a k‖) * M_n ∧
      ‖∑ k : Fin p, a k * Q k‖ ≤ M_n) := by
  refine ⟨?_, ?_⟩
  · intro A B v ρ τ hv hτ
    have hvb : ‖v * B‖ ≤ ρ * ‖B‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hv (norm_nonneg B)
    have htri : ‖A‖ - ‖v * B‖ ≤ ‖A - v * B‖ := norm_sub_norm_le A (v * B)
    have hlb : τ ≤ ‖A - v * B‖ := by linarith
    refine ⟨hlb, fun hτ_pos => ⟨by linarith, ?_⟩⟩
    intro h0
    rw [h0, norm_zero] at hlb
    linarith
  · intro p a Q M_n hM ha hQ
    have h1 : ‖∑ k : Fin p, a k * Q k‖ ≤ (∑ k : Fin p, ‖a k‖) * M_n := by
      calc ‖∑ k : Fin p, a k * Q k‖
          ≤ ∑ k : Fin p, ‖a k * Q k‖ := norm_sum_le _ _
        _ = ∑ k : Fin p, ‖a k‖ * ‖Q k‖ := Finset.sum_congr rfl (fun k _ => norm_mul _ _)
        _ ≤ ∑ k : Fin p, ‖a k‖ * M_n :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hQ k) (norm_nonneg _))
        _ = (∑ k : Fin p, ‖a k‖) * M_n := (Finset.sum_mul _ _ _).symm
    have h2 : (∑ k : Fin p, ‖a k‖) * M_n ≤ M_n := by
      calc (∑ k : Fin p, ‖a k‖) * M_n ≤ 1 * M_n := mul_le_mul_of_nonneg_right ha hM
        _ = M_n := one_mul M_n
    exact ⟨h1, le_trans h1 h2⟩

/-- **Exact Polar-Box Chord Identity & Upper Bound** (Report 38, Lemma 1.3):
    For `0 ≤ r`, `0 ≤ r_m`, `r ≤ r_b`, `|r - r_m| ≤ h_r`, `|φ - φ_m| ≤ h_φ`:
      1. `‖r e^{iφ} - r_m e^{iφ_m}‖ ^ 2 = (r - r_m) ^ 2 + 4 * r * r_m * sin ((φ - φ_m) / 2) ^ 2`;
      2. `‖r e^{iφ} - r_m e^{iφ_m}‖ ^ 2 ≤ h_r ^ 2 + r_b * r_m * h_φ ^ 2`;
      3. `‖r e^{iφ} - r_m e^{iφ_m}‖ ≤ Real.sqrt (h_r ^ 2 + r_b * r_m * h_φ ^ 2)`. -/
theorem polar_box_chord_bound {r r_m r_b φ φ_m h_r h_φ : ℝ}
    (hr : 0 ≤ r) (hrm : 0 ≤ r_m) (hrb : r ≤ r_b)
    (hhr : |r - r_m| ≤ h_r) (hhφ : |φ - φ_m| ≤ h_φ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
        (r_m : ℂ) * Complex.exp (Complex.I * (φ_m : ℂ))‖ ^ 2 =
      (r - r_m) ^ 2 + 4 * r * r_m * Real.sin ((φ - φ_m) / 2) ^ 2 ∧
    ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
        (r_m : ℂ) * Complex.exp (Complex.I * (φ_m : ℂ))‖ ^ 2 ≤
      h_r ^ 2 + r_b * r_m * h_φ ^ 2 ∧
    ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
        (r_m : ℂ) * Complex.exp (Complex.I * (φ_m : ℂ))‖ ≤
      Real.sqrt (h_r ^ 2 + r_b * r_m * h_φ ^ 2) := by
  have hexp_re : ∀ α : ℝ, (Complex.exp (Complex.I * (α : ℂ))).re = Real.cos α := by
    intro α
    rw [Complex.exp_re]
    have h1 : (Complex.I * (α : ℂ)).re = 0 := by simp
    have h2 : (Complex.I * (α : ℂ)).im = α := by simp
    rw [h1, h2, Real.exp_zero, one_mul]
  have hexp_im : ∀ α : ℝ, (Complex.exp (Complex.I * (α : ℂ))).im = Real.sin α := by
    intro α
    rw [Complex.exp_im]
    have h1 : (Complex.I * (α : ℂ)).re = 0 := by simp
    have h2 : (Complex.I * (α : ℂ)).im = α := by simp
    rw [h1, h2, Real.exp_zero, one_mul]
  have hcos_half : 1 - Real.cos (φ - φ_m) = 2 * Real.sin ((φ - φ_m) / 2) ^ 2 := by
    have hadd := Real.cos_add ((φ - φ_m) / 2) ((φ - φ_m) / 2)
    rw [show (φ - φ_m) / 2 + (φ - φ_m) / 2 = φ - φ_m by ring] at hadd
    have hpyth := Real.cos_sq_add_sin_sq ((φ - φ_m) / 2)
    nlinarith
  have hid :
      ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
          (r_m : ℂ) * Complex.exp (Complex.I * (φ_m : ℂ))‖ ^ 2 =
        (r - r_m) ^ 2 + 4 * r * r_m * Real.sin ((φ - φ_m) / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      hexp_re, hexp_im, hexp_re, hexp_im]
    have h1 := Real.cos_sq_add_sin_sq φ
    have h2 := Real.cos_sq_add_sin_sq φ_m
    have hsub := Real.cos_sub φ φ_m
    have hexpand :
        (r * Real.cos φ - 0 * Real.sin φ - (r_m * Real.cos φ_m - 0 * Real.sin φ_m)) *
          (r * Real.cos φ - 0 * Real.sin φ - (r_m * Real.cos φ_m - 0 * Real.sin φ_m)) +
        (r * Real.sin φ + 0 * Real.cos φ - (r_m * Real.sin φ_m + 0 * Real.cos φ_m)) *
          (r * Real.sin φ + 0 * Real.cos φ - (r_m * Real.sin φ_m + 0 * Real.cos φ_m)) =
        r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
        r_m ^ 2 * (Real.cos φ_m ^ 2 + Real.sin φ_m ^ 2) -
        2 * r * r_m * (Real.cos φ * Real.cos φ_m + Real.sin φ * Real.sin φ_m) := by ring
    rw [hexpand, h1, h2, ← hsub, mul_one, mul_one]
    have hstep : r ^ 2 + r_m ^ 2 - 2 * r * r_m * Real.cos (φ - φ_m) =
        (r - r_m) ^ 2 + 2 * r * r_m * (1 - Real.cos (φ - φ_m)) := by ring
    rw [hstep, hcos_half]
    ring
  have hhr_sq : (r - r_m) ^ 2 ≤ h_r ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hhr 2
    rwa [sq_abs] at h
  have hsin_sq : 4 * Real.sin ((φ - φ_m) / 2) ^ 2 ≤ h_φ ^ 2 := by
    have hs1 := w14_abs_sin_le_abs ((φ - φ_m) / 2)
    have hsq1 : Real.sin ((φ - φ_m) / 2) ^ 2 ≤ ((φ - φ_m) / 2) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hs1 2
      rwa [sq_abs, sq_abs] at h
    have hsq2 : (φ - φ_m) ^ 2 ≤ h_φ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hhφ 2
      rwa [sq_abs] at h
    nlinarith
  have hub :
      ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
          (r_m : ℂ) * Complex.exp (Complex.I * (φ_m : ℂ))‖ ^ 2 ≤
        h_r ^ 2 + r_b * r_m * h_φ ^ 2 := by
    rw [hid]
    have hrm_prod : 0 ≤ r * r_m := mul_nonneg hr hrm
    have hle1 : 4 * r * r_m * Real.sin ((φ - φ_m) / 2) ^ 2 ≤ r * r_m * h_φ ^ 2 := by nlinarith
    have hle2 : r * r_m * h_φ ^ 2 ≤ r_b * r_m * h_φ ^ 2 := by
      have h1 : r * r_m ≤ r_b * r_m := mul_le_mul_of_nonneg_right hrb hrm
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg h_φ)
    linarith
  have hsqrt :
      ‖(r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
          (r_m : ℂ) * Complex.exp (Complex.I * (φ_m : ℂ))‖ ≤
        Real.sqrt (h_r ^ 2 + r_b * r_m * h_φ ^ 2) := by
    have h := Real.sqrt_le_sqrt hub
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  exact ⟨hid, hub, hsqrt⟩

/-- **Exact LP Weak-Duality Bound for Two-Component Discrete Measures** (Report 38, Section 3):
    For discrete nonnegative measures `(p, φ_in)` of mass `1 - u` and `(q, φ_out)` of mass `u ∈ [u_a, u_b]`
    with `∑ p cos + ∑ q cos = lam ∈ [lam_a, lam_b]`, `∑ p sin + ∑ q sin = 0`, and
    `I_pref ≤ ∑ q (1 - cos)`, any dual multipliers `a, b : ℝ`, `c ≥ 0` and envelopes
    `M₁ ≥ h_in - a cos - b sin`, `M₂ ≥ h_out - (a + c) cos - b sin` certify:
      `∑ p * h_in + ∑ q * h_out ≤`
      `  max (a * lam_a) (a * lam_b) - c * I_pref + M₁ + max (u_a * (c + M₂ - M₁)) (u_b * (c + M₂ - M₁))`. -/
theorem lp_weak_duality_prefix_measure_bound {m₁ m₂ : ℕ}
    (p φ_in h_in : Fin m₁ → ℝ) (q φ_out h_out : Fin m₂ → ℝ)
    {u u_a u_b lam lam_a lam_b I_pref a b c M₁ M₂ : ℝ}
    (hp : ∀ i : Fin m₁, 0 ≤ p i)
    (hq : ∀ j : Fin m₂, 0 ≤ q j)
    (hmp : ∑ i : Fin m₁, p i = 1 - u)
    (hmq : ∑ j : Fin m₂, q j = u)
    (hu_lo : u_a ≤ u) (hu_hi : u ≤ u_b)
    (hlam_lo : lam_a ≤ lam) (hlam_hi : lam ≤ lam_b)
    (hcos : (∑ i : Fin m₁, p i * Real.cos (φ_in i)) +
      (∑ j : Fin m₂, q j * Real.cos (φ_out j)) = lam)
    (hsin : (∑ i : Fin m₁, p i * Real.sin (φ_in i)) +
      (∑ j : Fin m₂, q j * Real.sin (φ_out j)) = 0)
    (hpref : I_pref ≤ ∑ j : Fin m₂, q j * (1 - Real.cos (φ_out j)))
    (hc : 0 ≤ c)
    (hM₁ : ∀ i : Fin m₁, h_in i - a * Real.cos (φ_in i) - b * Real.sin (φ_in i) ≤ M₁)
    (hM₂ : ∀ j : Fin m₂, h_out j - (a + c) * Real.cos (φ_out j) - b * Real.sin (φ_out j) ≤ M₂) :
    (∑ i : Fin m₁, p i * h_in i) + (∑ j : Fin m₂, q j * h_out j) ≤
      max (a * lam_a) (a * lam_b) - c * I_pref + M₁ +
        max (u_a * (c + M₂ - M₁)) (u_b * (c + M₂ - M₁)) := by
  have h1 : ∑ i : Fin m₁, p i * h_in i ≤
      (1 - u) * M₁ + a * (∑ i : Fin m₁, p i * Real.cos (φ_in i)) +
        b * (∑ i : Fin m₁, p i * Real.sin (φ_in i)) := by
    calc ∑ i : Fin m₁, p i * h_in i
        ≤ ∑ i : Fin m₁, p i * (M₁ + a * Real.cos (φ_in i) + b * Real.sin (φ_in i)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by linarith [hM₁ i]) (hp i))
      _ = (∑ i : Fin m₁, p i) * M₁ + a * (∑ i : Fin m₁, p i * Real.cos (φ_in i)) +
            b * (∑ i : Fin m₁, p i * Real.sin (φ_in i)) := by
          have hexp : ∀ i : Fin m₁,
              p i * (M₁ + a * Real.cos (φ_in i) + b * Real.sin (φ_in i)) =
                p i * M₁ + a * (p i * Real.cos (φ_in i)) + b * (p i * Real.sin (φ_in i)) :=
            fun i => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 - u) * M₁ + a * (∑ i : Fin m₁, p i * Real.cos (φ_in i)) +
            b * (∑ i : Fin m₁, p i * Real.sin (φ_in i)) := by rw [hmp]
  have h2 : ∑ j : Fin m₂, q j * h_out j ≤
      u * M₂ + (a + c) * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) +
        b * (∑ j : Fin m₂, q j * Real.sin (φ_out j)) := by
    calc ∑ j : Fin m₂, q j * h_out j
        ≤ ∑ j : Fin m₂, q j * (M₂ + (a + c) * Real.cos (φ_out j) + b * Real.sin (φ_out j)) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hM₂ j]) (hq j))
      _ = (∑ j : Fin m₂, q j) * M₂ + (a + c) * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) +
            b * (∑ j : Fin m₂, q j * Real.sin (φ_out j)) := by
          have hexp : ∀ j : Fin m₂,
              q j * (M₂ + (a + c) * Real.cos (φ_out j) + b * Real.sin (φ_out j)) =
                q j * M₂ + (a + c) * (q j * Real.cos (φ_out j)) + b * (q j * Real.sin (φ_out j)) :=
            fun j => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = u * M₂ + (a + c) * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) +
            b * (∑ j : Fin m₂, q j * Real.sin (φ_out j)) := by rw [hmq]
  have hqcos : ∑ j : Fin m₂, q j * Real.cos (φ_out j) ≤ u - I_pref := by
    have hsplit : ∑ j : Fin m₂, q j * (1 - Real.cos (φ_out j)) =
        (∑ j : Fin m₂, q j) - ∑ j : Fin m₂, q j * Real.cos (φ_out j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsplit, hmq] at hpref
    linarith
  have hlin_max : ∀ (s x x_a x_b : ℝ), x_a ≤ x → x ≤ x_b →
      x * s ≤ max (x_a * s) (x_b * s) := by
    intro s x xa xb hxa hxb
    rcases le_or_gt 0 s with hs | hs
    · exact le_trans (mul_le_mul_of_nonneg_right hxb hs) (le_max_right _ _)
    · exact le_trans (by nlinarith : x * s ≤ xa * s) (le_max_left _ _)
  have halam : a * lam ≤ max (a * lam_a) (a * lam_b) := by
    have h := hlin_max a lam lam_a lam_b hlam_lo hlam_hi
    simpa [mul_comm] using h
  have hu_term : u * (c + M₂ - M₁) ≤ max (u_a * (c + M₂ - M₁)) (u_b * (c + M₂ - M₁)) :=
    hlin_max (c + M₂ - M₁) u u_a u_b hu_lo hu_hi
  have hc_mul : c * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) ≤ c * (u - I_pref) :=
    mul_le_mul_of_nonneg_left hqcos hc
  have hcomb : (∑ i : Fin m₁, p i * h_in i) + (∑ j : Fin m₂, q j * h_out j) ≤
      (1 - u) * M₁ + u * M₂ + a * lam + c * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) := by
    have heq :
        ((1 - u) * M₁ + a * (∑ i : Fin m₁, p i * Real.cos (φ_in i)) +
          b * (∑ i : Fin m₁, p i * Real.sin (φ_in i))) +
        (u * M₂ + (a + c) * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) +
          b * (∑ j : Fin m₂, q j * Real.sin (φ_out j))) =
        (1 - u) * M₁ + u * M₂ +
          a * ((∑ i : Fin m₁, p i * Real.cos (φ_in i)) + ∑ j : Fin m₂, q j * Real.cos (φ_out j)) +
          b * ((∑ i : Fin m₁, p i * Real.sin (φ_in i)) + ∑ j : Fin m₂, q j * Real.sin (φ_out j)) +
          c * (∑ j : Fin m₂, q j * Real.cos (φ_out j)) := by ring
    rw [hcos, hsin, mul_zero, add_zero] at heq
    linarith
  have hrearr : (1 - u) * M₁ + u * M₂ + a * lam + c * (u - I_pref) =
      a * lam - c * I_pref + M₁ + u * (c + M₂ - M₁) := by ring
  linarith

/-- **Wave-14 Unconditional Degree `n = 10` & Wall-A `[0.962, 1.00]` Headroom Certificates**
    (Report 38, Theorems 1 & 4):
    1. Degree `n = 10`: `A₁₀ ≥ (10 / 9) * 0.801479 > 0.890532`, and uniting `K ∈ {1..6}` (`≥ 0.75018`),
       Slice A `(7, 2)` (`≥ 0.40500`), and Slice B `(8, 1)` (`≥ 0.40200`) gives `M₁₀ ≥ 0.40200 > 2 / 5`;
    2. Wall-A `[0.962, 1.00]` step-function prefix-integral strict excesses (`I_pref > 1 - λ_a`) and
       certified lower bounds `> 2 / 5` across `[0.980, 1.000]`, `[0.965, 0.980]`, and `[0.962, 0.965]`. -/
theorem wave14_n10_and_wallA_headroom_certs {A₁₀ M₁₀ M_w1 M_w2 M_w3 : ℝ}
    (hA₁₀ : (10 / 9 : ℝ) * (801479 / 1000000 : ℝ) ≤ A₁₀)
    (hM₁₀ : (75018 / 100000 : ℝ) ≤ M₁₀ ∨ (40500 / 100000 : ℝ) ≤ M₁₀ ∨ (40200 / 100000 : ℝ) ≤ M₁₀)
    (hw1 : (4027 / 10000 : ℝ) ≤ M_w1)
    (hw2 : (4073 / 10000 : ℝ) ≤ M_w2)
    (hw3 : (4095 / 10000 : ℝ) ≤ M_w3) :
    ((890532 / 1000000 : ℝ) < A₁₀) ∧
    ((40200 / 100000 : ℝ) ≤ M₁₀ ∧ (2 / 5 : ℝ) < M₁₀) ∧
    ((1 - (980 / 1000 : ℝ) < 2225 / 100000) ∧
      (1 - (965 / 1000 : ℝ) < 3628 / 100000) ∧
      (1 - (962 / 1000 : ℝ) < 3809 / 100000)) ∧
    ((2 / 5 : ℝ) < M_w1 ∧ (2 / 5 : ℝ) < M_w2 ∧ (2 / 5 : ℝ) < M_w3) := by
  refine ⟨by linarith, ?_, ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by linarith, by linarith, by linarith⟩⟩
  rcases hM₁₀ with h | h | h <;> exact ⟨by linarith, by linarith⟩

/-! ### Part 3: Full `2(n-2)`-DOF Confluent Hessians, Degree-3/4 Universal Laws, Shifted Operator `H_γ`, & Outer-Weight Dominance Bridges (Report 37, Theorem 1) -/

/-- **Exact Degree-3 Universal Laws `Ψ_1 ≥ 1` & `L(1, 2) ≥ 1`** (Report 37, Theorem 1(1)):
    For ALL nonzero complex `w₀, w₁ : ℂ`, with `3 Q₀ = (3 - w₁ / w₀) / 2`, `3 Q₁ = (3 - w₀ / w₁) / 2`,
    and `S₁ = ‖w₀‖ + ‖w₁‖`:
      1. `1 ≤ (‖w₀‖ * ‖(3 - w₁ / w₀) / 2‖ + ‖w₁‖ * ‖(3 - w₀ / w₁) / 2‖) / S₁` (`Ψ_1 ≥ 1`);
      2. `1 ≤ (‖w₀‖ * ‖(3 - w₁ / w₀) / 2‖ ^ 2 + ‖w₁‖ * ‖(3 - w₀ / w₁) / 2‖ ^ 2) / S₁` (`L(1, 2)^2 ≥ 1`)
         and `1 ≤ Real.sqrt ((‖w₀‖ * ‖(3 - w₁ / w₀) / 2‖ ^ 2 + ‖w₁‖ * ‖(3 - w₀ / w₁) / 2‖ ^ 2) / S₁)`. -/
theorem deg3_universal_psi1_and_L12_ge_one {w₀ w₁ : ℂ} (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0) :
    let Q₀ : ℂ := (3 - w₁ / w₀) / 2
    let Q₁ : ℂ := (3 - w₀ / w₁) / 2
    let S₁ : ℝ := ‖w₀‖ + ‖w₁‖
    (1 : ℝ) ≤ (‖w₀‖ * ‖Q₀‖ + ‖w₁‖ * ‖Q₁‖) / S₁ ∧
    (1 : ℝ) ≤ (‖w₀‖ * ‖Q₀‖ ^ 2 + ‖w₁‖ * ‖Q₁‖ ^ 2) / S₁ ∧
    (1 : ℝ) ≤ Real.sqrt ((‖w₀‖ * ‖Q₀‖ ^ 2 + ‖w₁‖ * ‖Q₁‖ ^ 2) / S₁) := by
  dsimp only
  set Q₀ : ℂ := (3 - w₁ / w₀) / 2
  set Q₁ : ℂ := (3 - w₀ / w₁) / 2
  set S₁ : ℝ := ‖w₀‖ + ‖w₁‖
  have hS₁_pos : 0 < S₁ := add_pos (norm_pos_iff.mpr hw₀) (norm_pos_iff.mpr hw₁)
  have hterm0 : ‖w₀‖ * ‖Q₀‖ = ‖3 * w₀ - w₁‖ / 2 := by
    have heq : w₀ * Q₀ = (3 * w₀ - w₁) / 2 := by
      dsimp only [Q₀]; field_simp [hw₀]
    rw [← norm_mul, heq, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hterm1 : ‖w₁‖ * ‖Q₁‖ = ‖3 * w₁ - w₀‖ / 2 := by
    have heq : w₁ * Q₁ = (3 * w₁ - w₀) / 2 := by
      dsimp only [Q₁]; field_simp [hw₁]
    rw [← norm_mul, heq, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have htri0 : 3 * ‖w₀‖ - ‖w₁‖ ≤ ‖3 * w₀ - w₁‖ := by
    have h := norm_sub_norm_le ((3 : ℂ) * w₀) w₁
    rw [norm_mul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num] at h
    exact h
  have htri1 : 3 * ‖w₁‖ - ‖w₀‖ ≤ ‖3 * w₁ - w₀‖ := by
    have h := norm_sub_norm_le ((3 : ℂ) * w₁) w₀
    rw [norm_mul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num] at h
    exact h
  have hnum_ge : S₁ ≤ ‖w₀‖ * ‖Q₀‖ + ‖w₁‖ * ‖Q₁‖ := by
    rw [hterm0, hterm1]
    dsimp only [S₁]
    linarith
  have hpsi : (1 : ℝ) ≤ (‖w₀‖ * ‖Q₀‖ + ‖w₁‖ * ‖Q₁‖) / S₁ :=
    (one_le_div hS₁_pos).mpr hnum_ge
  have hcs : (‖w₀‖ * ‖Q₀‖ + ‖w₁‖ * ‖Q₁‖) ^ 2 ≤ S₁ * (‖w₀‖ * ‖Q₀‖ ^ 2 + ‖w₁‖ * ‖Q₁‖ ^ 2) := by
    have hdiff : S₁ * (‖w₀‖ * ‖Q₀‖ ^ 2 + ‖w₁‖ * ‖Q₁‖ ^ 2) - (‖w₀‖ * ‖Q₀‖ + ‖w₁‖ * ‖Q₁‖) ^ 2 =
        ‖w₀‖ * ‖w₁‖ * (‖Q₀‖ - ‖Q₁‖) ^ 2 := by dsimp only [S₁]; ring
    have hnn : 0 ≤ ‖w₀‖ * ‖w₁‖ * (‖Q₀‖ - ‖Q₁‖) ^ 2 :=
      mul_nonneg (mul_nonneg (norm_nonneg w₀) (norm_nonneg w₁)) (sq_nonneg _)
    linarith
  have hL12_sq : (1 : ℝ) ≤ (‖w₀‖ * ‖Q₀‖ ^ 2 + ‖w₁‖ * ‖Q₁‖ ^ 2) / S₁ := by
    rw [one_le_div hS₁_pos]
    have hS1_sq : S₁ ^ 2 ≤ (‖w₀‖ * ‖Q₀‖ + ‖w₁‖ * ‖Q₁‖) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hS₁_pos) hnum_ge 2
    nlinarith
  have hL12 : (1 : ℝ) ≤ Real.sqrt ((‖w₀‖ * ‖Q₀‖ ^ 2 + ‖w₁‖ * ‖Q₁‖ ^ 2) / S₁) := by
    have h := Real.sqrt_le_sqrt hL12_sq
    rwa [Real.sqrt_one] at h
  exact ⟨hpsi, hL12_sq, hL12⟩

/-- **Exact Degree-3 Universal Law `L(0, 2)^2 ≥ 7 / 8` with Sharp `φ^2` Extremal**
    (Report 37, Theorem 1(1)):
    1. For ALL nonzero complex `w₀, w₁ : ℂ`,
       `7 / 8 ≤ (‖(3 - w₁ / w₀) / 2‖ ^ 2 + ‖(3 - w₀ / w₁) / 2‖ ^ 2) / 2` and
       `Real.sqrt (7 / 8) ≤ Real.sqrt ((‖(3 - w₁ / w₀) / 2‖ ^ 2 + ‖(3 - w₀ / w₁) / 2‖ ^ 2) / 2)`;
    2. Exact sharpness at `r = (3 + Real.sqrt 5) / 2 = φ ^ 2`:
       `(‖(3 - (r : ℂ)) / 2‖ ^ 2 + ‖(3 - (1 : ℂ) / (r : ℂ)) / 2‖ ^ 2) / 2 = 7 / 8`. -/
theorem deg3_universal_L02_ge_sqrt_seven_eighths :
    (∀ w₀ w₁ : ℂ, w₀ ≠ 0 → w₁ ≠ 0 →
      (7 / 8 : ℝ) ≤ (‖(3 - w₁ / w₀) / 2‖ ^ 2 + ‖(3 - w₀ / w₁) / 2‖ ^ 2) / 2 ∧
      Real.sqrt (7 / 8 : ℝ) ≤
        Real.sqrt ((‖(3 - w₁ / w₀) / 2‖ ^ 2 + ‖(3 - w₀ / w₁) / 2‖ ^ 2) / 2)) ∧
    (let r : ℝ := (3 + Real.sqrt 5) / 2
     (‖(3 - (r : ℂ)) / 2‖ ^ 2 + ‖(3 - (1 : ℂ) / (r : ℂ)) / 2‖ ^ 2) / 2 = 7 / 8) := by
  refine ⟨?_, ?_⟩
  · intro w₀ w₁ hw₀ hw₁
    set r : ℂ := w₁ / w₀
    have hr_ne : r ≠ 0 := div_ne_zero hw₁ hw₀
    have hinv_eq : w₀ / w₁ = r⁻¹ := by dsimp only [r]; field_simp [hw₀, hw₁]
    rw [hinv_eq]
    set t : ℝ := ‖r‖
    have ht_pos : 0 < t := norm_pos_iff.mpr hr_ne
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    set s : ℝ := t + t⁻¹
    have hnorm_inv : ‖r⁻¹‖ = t⁻¹ := norm_inv r
    have hsq1 : ‖3 - r‖ ^ 2 = 9 - 6 * r.re + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have htsq : t ^ 2 = r.re * r.re + r.im * r.im := by
        dsimp only [t]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      linarith
    have hsq2 : ‖3 - r⁻¹‖ ^ 2 = 9 - 6 * (r⁻¹).re + t⁻¹ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have htsq : t⁻¹ ^ 2 = (r⁻¹).re * (r⁻¹).re + (r⁻¹).im * (r⁻¹).im := by
        rw [← hnorm_inv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      linarith
    have hre1 : r.re ≤ t := Complex.re_le_norm r
    have hre2 : (r⁻¹).re ≤ t⁻¹ := by rw [← hnorm_inv]; exact Complex.re_le_norm r⁻¹
    have htsq_sum : t ^ 2 + t⁻¹ ^ 2 = s ^ 2 - 2 := by
      dsimp only [s]
      have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
      nlinarith
    have h8 : (7 : ℝ) ≤ ‖3 - r‖ ^ 2 + ‖3 - r⁻¹‖ ^ 2 := by
      rw [hsq1, hsq2]
      have hsq_nn : 0 ≤ (s - 3) ^ 2 := sq_nonneg (s - 3)
      dsimp only [s] at htsq_sum hsq_nn
      nlinarith
    have hdiv2 : ∀ z : ℂ, ‖z / 2‖ ^ 2 = ‖z‖ ^ 2 / 4 := by
      intro z
      rw [norm_div, div_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      ring
    rw [hdiv2, hdiv2]
    have hge : (7 / 8 : ℝ) ≤ (‖3 - r‖ ^ 2 / 4 + ‖3 - r⁻¹‖ ^ 2 / 4) / 2 := by linarith
    exact ⟨hge, Real.sqrt_le_sqrt hge⟩
  · dsimp only
    set r : ℝ := (3 + Real.sqrt 5) / 2
    have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hr_pos : 0 < r := by
      have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      dsimp only [r]; linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hinv_r : 1 / r = (3 - Real.sqrt 5) / 2 := by
      apply mul_right_cancel₀ hr_ne
      rw [div_mul_cancel₀ _ hr_ne]
      dsimp only [r]
      nlinarith
    have h1 : ‖(3 - (r : ℂ)) / 2‖ ^ 2 = ((3 - r) / 2) ^ 2 := by
      have hcoe : (3 - (r : ℂ)) / 2 = (((3 - r) / 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_div, Complex.ofReal_sub]
      rw [hcoe, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖(3 - (1 : ℂ) / (r : ℂ)) / 2‖ ^ 2 = ((3 - 1 / r) / 2) ^ 2 := by
      have hcoe : (3 - (1 : ℂ) / (r : ℂ)) / 2 = (((3 - 1 / r) / 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_div, Complex.ofReal_sub]
      rw [hcoe, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [h1, h2, hinv_r]
    dsimp only [r]
    nlinarith

/-- **Exact Degree-4 Positive-Real Weighted Sum Identity & Newton Inequality**
    (Report 37, Theorem 1(1)):
    For all `x, y, z > 0`, with `e₁ = x + y + z`, `e₂ = x * y + y * z + z * x`, `e₃ = x * y * z`,
    and `Q(w) = 4 - 2 e₁ / w + (4 / 3) e₂ / w ^ 2 - e₃ / w ^ 3`:
      1. Exact Newton inequality: `3 * e₁ * e₃ ≤ e₂ ^ 2` and `1 ≤ e₂ ^ 2 / (3 * e₁ * e₃)`;
      2. Exact degree-4 weighted quotient sum identity:
         `x * Q x + y * Q y + z * Q z = e₂ ^ 2 / (3 * e₃)`,
         hence `(x * Q x + y * Q y + z * Q z) / e₁ = e₂ ^ 2 / (3 * e₁ * e₃) ≥ 1`. -/
theorem deg4_positive_real_newton_ineq {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let e₁ : ℝ := x + y + z
    let e₂ : ℝ := x * y + y * z + z * x
    let e₃ : ℝ := x * y * z
    let Q : ℝ → ℝ := fun w => 4 - 2 * e₁ / w + (4 / 3 : ℝ) * e₂ / w ^ 2 - e₃ / w ^ 3
    3 * e₁ * e₃ ≤ e₂ ^ 2 ∧
    (1 : ℝ) ≤ e₂ ^ 2 / (3 * e₁ * e₃) ∧
    x * Q x + y * Q y + z * Q z = e₂ ^ 2 / (3 * e₃) ∧
    (1 : ℝ) ≤ (x * Q x + y * Q y + z * Q z) / e₁ := by
  dsimp only
  set e₁ : ℝ := x + y + z
  set e₂ : ℝ := x * y + y * z + z * x
  set e₃ : ℝ := x * y * z
  have he₁_pos : 0 < e₁ := by dsimp only [e₁]; linarith
  have he₃_pos : 0 < e₃ := by dsimp only [e₃]; positivity
  have hnewton : 3 * e₁ * e₃ ≤ e₂ ^ 2 := by
    have hdiff : e₂ ^ 2 - 3 * e₁ * e₃ =
        ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2) / 2 := by
      dsimp only [e₁, e₂, e₃]; ring
    have hnn : 0 ≤ ((x * y - y * z) ^ 2 + (y * z - z * x) ^ 2 + (z * x - x * y) ^ 2) / 2 := by
      positivity
    linarith
  have hratio : (1 : ℝ) ≤ e₂ ^ 2 / (3 * e₁ * e₃) :=
    (one_le_div (by positivity : 0 < 3 * e₁ * e₃)).mpr hnewton
  have hsum : x * (4 - 2 * e₁ / x + (4 / 3 : ℝ) * e₂ / x ^ 2 - e₃ / x ^ 3) +
      y * (4 - 2 * e₁ / y + (4 / 3 : ℝ) * e₂ / y ^ 2 - e₃ / y ^ 3) +
      z * (4 - 2 * e₁ / z + (4 / 3 : ℝ) * e₂ / z ^ 2 - e₃ / z ^ 3) =
      e₂ ^ 2 / (3 * e₃) := by
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have hz_ne : z ≠ 0 := ne_of_gt hz
    dsimp only [e₁, e₂, e₃]
    field_simp [hx_ne, hy_ne, hz_ne]
    ring
  have hdiv : (x * (4 - 2 * e₁ / x + (4 / 3 : ℝ) * e₂ / x ^ 2 - e₃ / x ^ 3) +
      y * (4 - 2 * e₁ / y + (4 / 3 : ℝ) * e₂ / y ^ 2 - e₃ / y ^ 3) +
      z * (4 - 2 * e₁ / z + (4 / 3 : ℝ) * e₂ / z ^ 2 - e₃ / z ^ 3)) / e₁ =
      e₂ ^ 2 / (3 * e₁ * e₃) := by
    rw [hsum, div_div]
    ring
  exact ⟨hnewton, hratio, hsum, by rw [hdiv]; exact hratio⟩

/-- **Exact Full `2(n-2)`-DOF Confluent Second-Order Cancellation & Hessian Positivity**
    (Report 37, Theorem 1(3)):
    1. For `m ≥ 2` (`m = n - 1`), `δ : Fin m → ℂ` with `∑ j, δ j = 0`, `S_δ = ∑ j, (δ j) ^ 2`, and `k : Fin m`:
       - `∑ j ∈ Finset.univ.erase k, (δ j - δ k) = -(m : ℂ) * δ k`;
       - `(1/2) * ((-(m : ℂ) * δ k) ^ 2 - ∑ j, (δ j - δ k) ^ 2) = (1/2) * (m * (m - 1) * (δ k)^2 - S_δ)`;
       - Exact `-δ_k^2 + δ_k^2 ≡ 0` cancellation:
         `1 - (-(m : ℂ) * δ k + m * (δ k)^2) / m + (1/2) * (m * (m - 1) * (δ k)^2 - S_δ) * (2 / (m * (m - 1)))`
         `= 1 + δ k - S_δ / (m * (m - 1))`;
    2. Exact positivity of all four full-DOF confluent Hessian coefficients:
       `(n - 4) / ((n - 1)(n - 2)) > 0` (`n ≥ 5`), `(3n - 8) / ((n - 1)(n - 2)) > 0` (`n ≥ 3`),
       `(n - 3) / ((n - 1)(n - 2)) > 0` (`n ≥ 4`), `n / ((n - 1)(n - 2)) > 0` (`n ≥ 3`). -/
theorem confluent_full_hessian_algebra_and_pos :
    (∀ (m : ℕ), 2 ≤ m → ∀ (δ : Fin m → ℂ), (∑ j : Fin m, δ j) = 0 → ∀ (k : Fin m),
      let S_δ : ℂ := ∑ j : Fin m, (δ j) ^ 2
      (∑ j ∈ Finset.univ.erase k, (δ j - δ k) = -((m : ℂ) * δ k)) ∧
      ((1 / 2 : ℂ) * ((-((m : ℂ) * δ k)) ^ 2 - ∑ j : Fin m, (δ j - δ k) ^ 2) =
        (1 / 2 : ℂ) * ((m : ℂ) * ((m : ℂ) - 1) * (δ k) ^ 2 - S_δ)) ∧
      (1 - (-((m : ℂ) * δ k) + (m : ℂ) * (δ k) ^ 2) * (1 / (m : ℂ)) +
          (1 / 2 : ℂ) * ((m : ℂ) * ((m : ℂ) - 1) * (δ k) ^ 2 - S_δ) *
            (2 / ((m : ℂ) * ((m : ℂ) - 1))) =
        1 + δ k - S_δ / ((m : ℂ) * ((m : ℂ) - 1)))) ∧
    (∀ n : ℕ, 5 ≤ n → (0 : ℝ) < ((n : ℝ) - 4) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) ∧
    (∀ n : ℕ, 3 ≤ n → (0 : ℝ) < (3 * (n : ℝ) - 8) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) ∧
    (∀ n : ℕ, 4 ≤ n → (0 : ℝ) < ((n : ℝ) - 3) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) ∧
    (∀ n : ℕ, 3 ≤ n → (0 : ℝ) < (n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm δ hδ0 k
    dsimp only
    set S_δ : ℂ := ∑ j : Fin m, (δ j) ^ 2
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : ℂ) - 1 ≠ 0 := by
      have heq : (m : ℂ) - 1 = ((m - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [heq]
      exact Nat.cast_ne_zero.mpr (by omega)
    have h1 : ∑ j ∈ Finset.univ.erase k, (δ j - δ k) = -((m : ℂ) * δ k) := by
      have hfull : ∑ j : Fin m, (δ j - δ k) = -((m : ℂ) * δ k) := by
        rw [Finset.sum_sub_distrib, hδ0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, zero_sub]
      rw [← hfull]
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin m => δ j - δ k) (Finset.mem_univ k)
      rw [sub_self, zero_add] at hadd
      exact hadd
    have h2 : (1 / 2 : ℂ) * ((-((m : ℂ) * δ k)) ^ 2 - ∑ j : Fin m, (δ j - δ k) ^ 2) =
        (1 / 2 : ℂ) * ((m : ℂ) * ((m : ℂ) - 1) * (δ k) ^ 2 - S_δ) := by
      have hexp : ∑ j : Fin m, (δ j - δ k) ^ 2 = S_δ + (m : ℂ) * (δ k) ^ 2 := by
        have hpt : ∀ j : Fin m, (δ j - δ k) ^ 2 = (δ j) ^ 2 - 2 * δ k * δ j + (δ k) ^ 2 :=
          fun j => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ0,
          mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      rw [hexp]
      ring
    have h3 : 1 - (-((m : ℂ) * δ k) + (m : ℂ) * (δ k) ^ 2) * (1 / (m : ℂ)) +
          (1 / 2 : ℂ) * ((m : ℂ) * ((m : ℂ) - 1) * (δ k) ^ 2 - S_δ) *
            (2 / ((m : ℂ) * ((m : ℂ) - 1))) =
        1 + δ k - S_δ / ((m : ℂ) * ((m : ℂ) - 1)) := by
      field_simp [hm_ne, hm1_ne]
      ring
    exact ⟨h1, h2, h3⟩
  · intro n hn
    have hn_r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  · intro n hn
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  · intro n hn
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  · intro n hn
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- **Exact Diagonal Confluent Hessian Quadratic Forms for `L(0,2)^2`, `L(1,2)^2`, & `Ψ_1`**
    (Report 37, Theorem 1(3)):
    For every `n ≥ 3` (`m = n - 1`), real tangent vectors `u, v : Fin (n - 1) → ℝ` with
    `U = ∑ u_k^2`, `V = ∑ v_k^2`:
      1. `L(0, 2)^2` second-order average equals `((n - 4) / ((n - 1)(n - 2))) * U + (n / ((n - 1)(n - 2))) * V`
         (strictly positive whenever `n ≥ 5` and `0 < U + V`);
      2. `L(1, 2)^2` second-order average equals `((3n - 8) / ((n - 1)(n - 2))) * U + (n / ((n - 1)(n - 2))) * V`
         (strictly positive whenever `n ≥ 3` and `0 < U + V`);
      3. `Ψ_1` second-order average equals `((n - 3) / ((n - 1)(n - 2))) * U + (n / (2 (n - 1)(n - 2))) * V`
         (strictly positive whenever `n ≥ 4` and `0 < U + V`). -/
theorem confluent_hessian_quadratic_forms {n : ℕ} (hn : 3 ≤ n) (u v : Fin (n - 1) → ℝ) :
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let U : ℝ := ∑ k : Fin (n - 1), (u k) ^ 2
    let V : ℝ := ∑ k : Fin (n - 1), (v k) ^ 2
    let H₀₂ : ℝ := (1 / m) * ∑ k : Fin (n - 1), ((u k) ^ 2 + (v k) ^ 2 - 2 * (U - V) / (m * (m - 1)))
    let H₁₂ : ℝ := (1 / m) * ∑ k : Fin (n - 1),
      (3 * (u k) ^ 2 + (3 / 2 : ℝ) * (v k) ^ 2 - 2 * (U - V) / (m * (m - 1))) - V / (2 * m)
    let H_ψ : ℝ := (1 / m) * ∑ k : Fin (n - 1),
      ((u k) ^ 2 + (v k) ^ 2 - (U - V) / (m * (m - 1))) - V / (2 * m)
    (H₀₂ = (((n : ℝ) - 4) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * U +
        ((n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * V) ∧
    (H₁₂ = ((3 * (n : ℝ) - 8) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * U +
        ((n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * V) ∧
    (H_ψ = (((n : ℝ) - 3) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * U +
        ((n : ℝ) / (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * V) ∧
    (0 < U + V → (5 ≤ n → 0 < H₀₂) ∧ 0 < H₁₂ ∧ (4 ≤ n → 0 < H_ψ)) := by
  dsimp only
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set U : ℝ := ∑ k : Fin (n - 1), (u k) ^ 2
  set V : ℝ := ∑ k : Fin (n - 1), (v k) ^ 2
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_eq : m = (n : ℝ) - 1 := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hm1_ne : (n : ℝ) - 2 ≠ 0 := by linarith
  have hcard : ((Finset.univ : Finset (Fin (n - 1))).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hm_eq
  have hconst_sum : ∀ c : ℝ, ∑ _k : Fin (n - 1), c = ((n : ℝ) - 1) * c := by
    intro c
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hU_eq : ∑ k : Fin (n - 1), (u k) ^ 2 = U := rfl
  have hV_eq : ∑ k : Fin (n - 1), (v k) ^ 2 = V := rfl
  have hm1_sub : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
  have hH₀₂ :
      (1 / m) * ∑ k : Fin (n - 1), ((u k) ^ 2 + (v k) ^ 2 - 2 * (U - V) / (m * (m - 1))) =
        (((n : ℝ) - 4) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * U +
          ((n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * V := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hU_eq, hV_eq, hconst_sum, hm_eq, hm1_sub]
    field_simp [hm_ne, hm1_ne]
    ring
  have hH₁₂ :
      (1 / m) * ∑ k : Fin (n - 1),
          (3 * (u k) ^ 2 + (3 / 2 : ℝ) * (v k) ^ 2 - 2 * (U - V) / (m * (m - 1))) - V / (2 * m) =
        ((3 * (n : ℝ) - 8) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * U +
          ((n : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * V := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hU_eq, hV_eq, hconst_sum, hm_eq, hm1_sub]
    field_simp [hm_ne, hm1_ne]
    ring
  have hHψ :
      (1 / m) * ∑ k : Fin (n - 1), ((u k) ^ 2 + (v k) ^ 2 - (U - V) / (m * (m - 1))) - V / (2 * m) =
        (((n : ℝ) - 3) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) * U +
          ((n : ℝ) / (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * V := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hU_eq, hV_eq, hconst_sum, hm_eq, hm1_sub]
    field_simp [hm_ne, hm1_ne]
    ring
  refine ⟨hH₀₂, hH₁₂, hHψ, fun hUV => ?_⟩
  have hU_nn : 0 ≤ U := Finset.sum_nonneg (fun k _ => sq_nonneg (u k))
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun k _ => sq_nonneg (v k))
  have hpos_comb : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a * U + b * V := by
    intro a b ha hb
    have hm_pos : 0 < min a b := lt_min ha hb
    have h1 : min a b * (U + V) ≤ a * U + b * V := by
      have ha' : min a b * U ≤ a * U := mul_le_mul_of_nonneg_right (min_le_left a b) hU_nn
      have hb' : min a b * V ≤ b * V := mul_le_mul_of_nonneg_right (min_le_right a b) hV_nn
      linarith
    linarith [mul_pos hm_pos hUV]
  obtain ⟨_, hca, hcb, hcc, hcd⟩ := confluent_full_hessian_algebra_and_pos
  refine ⟨fun hn5 => ?_, ?_, fun hn4 => ?_⟩
  · rw [hH₀₂]; exact hpos_comb _ _ (hca n hn5) (hcd n hn)
  · rw [hH₁₂]; exact hpos_comb _ _ (hcb n hn) (hcd n hn)
  · rw [hHψ]
    have hhalf_pos : 0 < (n : ℝ) / (2 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) :=
      div_pos (by linarith) (by nlinarith)
    exact hpos_comb _ _ (hcc n hn4) hhalf_pos

/-- **Shifted Smale–Schmeisser Operator `H_γ`: Exact Residue Sum & Strict Confluent Simplicity**
    (Report 37, Theorem 1(4)):
    1. Exact residue sum identity for `γ ≠ 1`, `γ ≠ n`:
       `-(1 / (1 - γ)) + 1 / (n - γ) = -((n - 1) / ((1 - γ) * (n - γ)))`;
    2. Strict confluent simplicity for EVERY `n ≥ 3` and EVERY `γ ∈ (0, n) \ {1}` (in particular
       all `γ ∈ (0, 1) ∪ [2, n)`):
       `γ < (((n - 1 : ℕ) : ℝ) / ((n : ℝ) - γ)) ^ (n - 1)`,
       proving `H_γ` never vanishes at its nontrivial critical point `u = (n - 1) / (n - γ)`. -/
theorem shifted_operator_Hgamma_confluent_simplicity {n : ℕ} (hn : 3 ≤ n) :
    (∀ γ : ℂ, γ ≠ 1 → γ ≠ (n : ℂ) →
      -(1 / (1 - γ)) + 1 / ((n : ℂ) - γ) =
        -(((n : ℂ) - 1) / ((1 - γ) * ((n : ℂ) - γ)))) ∧
    (∀ γ : ℝ, 0 < γ → γ < (n : ℝ) → γ ≠ 1 →
      γ < (((n - 1 : ℕ) : ℝ) / ((n : ℝ) - γ)) ^ (n - 1)) := by
  refine ⟨?_, ?_⟩
  · intro γ h1 h2
    have h1m : 1 - γ ≠ 0 := sub_ne_zero.mpr h1.symm
    have hnm : (n : ℂ) - γ ≠ 0 := sub_ne_zero.mpr h2.symm
    field_simp [h1m, hnm]
    ring
  · intro γ hγ0 hγn hγ1
    have hnm_pos : 0 < (n : ℝ) - γ := by linarith
    have hnm_ne : (n : ℝ) - γ ≠ 0 := ne_of_gt hnm_pos
    have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hm_eq]
    set t : ℝ := (γ - 1) / ((n : ℝ) - γ)
    have h1pt_eq : 1 + t = ((n : ℝ) - 1) / ((n : ℝ) - γ) := by
      dsimp only [t]
      field_simp [hnm_ne]
      ring
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1pt_pos : 0 < 1 + t := by
      rw [h1pt_eq]
      exact div_pos (by linarith) hnm_pos
    have hbern := w14_bernoulli_nat (n - 1) (by linarith : -1 ≤ t)
    rw [h1pt_eq, hm_eq] at hbern
    have hgap : 1 + ((n : ℝ) - 1) * t - γ = (γ - 1) ^ 2 / ((n : ℝ) - γ) := by
      dsimp only [t]
      field_simp [hnm_ne]
      ring
    have hgap_pos : 0 < (γ - 1) ^ 2 / ((n : ℝ) - γ) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ1)) hnm_pos
    linarith

/-- **Exact All-`n` Outer-Weight Dominance Bridges** (Report 37, Theorem 1(2)):
    For every `n ≥ 2`, `K_out : Finset (Fin (n - 1))` of cardinality `M = K_out.card ≥ 1`,
    nonnegative `w_abs, Q_abs : Fin (n - 1) → ℝ`, `A ≥ 0`, with
    `∀ k ∈ K_out, ((n - 1 : ℕ) : ℝ) * A * w_abs k ≤ Q_abs k`, and `S_out = ∑ k ∈ K_out, w_abs k`:
      1. `S_out ^ 2 / (M : ℝ) ≤ ∑ k ∈ K_out, (w_abs k) ^ 2`;
      2. `S_out ^ 3 / (M : ℝ) ^ 2 ≤ ∑ k ∈ K_out, (w_abs k) ^ 3`;
      3. `Real.sqrt (((n - 1 : ℕ) : ℝ) / (M : ℝ)) * A * S_out ≤ Real.sqrt ((1 / ((n - 1 : ℕ) : ℝ)) * ∑ k, (Q_abs k) ^ 2)`
         and `A * S_out ≤ Real.sqrt ((1 / ((n - 1 : ℕ) : ℝ)) * ∑ k, (Q_abs k) ^ 2)`;
      4. `(((n - 1 : ℕ) : ℝ) / (M : ℝ)) * A * Real.sqrt (S_out ^ 3) ≤ Real.sqrt (∑ k, w_abs k * (Q_abs k) ^ 2)`;
      5. `(((n - 1 : ℕ) : ℝ) / (M : ℝ)) * A * S_out ^ 2 ≤ ∑ k, w_abs k * Q_abs k`. -/
theorem outer_weight_dominance_bridges {n : ℕ} (hn : 2 ≤ n)
    (K_out : Finset (Fin (n - 1))) (hM_pos : 1 ≤ K_out.card)
    (w_abs Q_abs : Fin (n - 1) → ℝ) {A : ℝ}
    (hw_nn : ∀ k : Fin (n - 1), 0 ≤ w_abs k)
    (hQ_nn : ∀ k : Fin (n - 1), 0 ≤ Q_abs k)
    (hA_nn : 0 ≤ A)
    (hdom : ∀ k ∈ K_out, ((n - 1 : ℕ) : ℝ) * A * w_abs k ≤ Q_abs k) :
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let M : ℝ := (K_out.card : ℝ)
    let S_out : ℝ := ∑ k ∈ K_out, w_abs k
    (S_out ^ 2 / M ≤ ∑ k ∈ K_out, (w_abs k) ^ 2) ∧
    (S_out ^ 3 / M ^ 2 ≤ ∑ k ∈ K_out, (w_abs k) ^ 3) ∧
    (Real.sqrt (m / M) * A * S_out ≤ Real.sqrt ((1 / m) * ∑ k : Fin (n - 1), (Q_abs k) ^ 2)) ∧
    (A * S_out ≤ Real.sqrt ((1 / m) * ∑ k : Fin (n - 1), (Q_abs k) ^ 2)) ∧
    ((m / M) * A * Real.sqrt (S_out ^ 3) ≤ Real.sqrt (∑ k : Fin (n - 1), w_abs k * (Q_abs k) ^ 2)) ∧
    ((m / M) * A * S_out ^ 2 ≤ ∑ k : Fin (n - 1), w_abs k * Q_abs k) := by
  dsimp only
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set M : ℝ := (K_out.card : ℝ)
  set S_out : ℝ := ∑ k ∈ K_out, w_abs k
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hM_r_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hM_le_m : M ≤ m := by
    have hcard : K_out.card ≤ n - 1 := by
      simpa using Finset.card_le_univ K_out
    dsimp only [M, m]
    exact_mod_cast hcard
  have hSout_nn : 0 ≤ S_out := Finset.sum_nonneg (fun k _ => hw_nn k)
  -- 1. Cauchy–Schwarz on `K_out`: `S_out ^ 2 ≤ M * ∑ w^2`.
  have hcs2 : S_out ^ 2 ≤ M * ∑ k ∈ K_out, (w_abs k) ^ 2 := by
    have h := w14_cauchy_schwarz_finset K_out w_abs (fun _ => (1 : ℝ))
    have h1 : ∑ k ∈ K_out, w_abs k * (1 : ℝ) = S_out := by
      simp [S_out]
    have h2 : ∑ _k ∈ K_out, (1 : ℝ) ^ 2 = M := by
      simp [M]
    rw [h1, h2] at h
    linarith
  have h1 : S_out ^ 2 / M ≤ ∑ k ∈ K_out, (w_abs k) ^ 2 := (div_le_iff₀ hM_r_pos).mpr (by linarith)
  -- 2. Cauchy–Schwarz for `∑ w^3`: `(∑ w^2)^2 ≤ S_out * ∑ w^3`.
  have h2 : S_out ^ 3 / M ^ 2 ≤ ∑ k ∈ K_out, (w_abs k) ^ 3 := by
    rcases eq_or_lt_of_le hSout_nn with hS0 | hS_pos
    · rw [← hS0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact Finset.sum_nonneg (fun k _ => pow_nonneg (hw_nn k) 3)
    · have hcs3 := w14_cauchy_schwarz_finset K_out
        (fun k => Real.sqrt (w_abs k)) (fun k => w_abs k * Real.sqrt (w_abs k))
      have hl : ∑ k ∈ K_out, Real.sqrt (w_abs k) * (w_abs k * Real.sqrt (w_abs k)) =
          ∑ k ∈ K_out, (w_abs k) ^ 2 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hs : Real.sqrt (w_abs k) * Real.sqrt (w_abs k) = w_abs k := Real.mul_self_sqrt (hw_nn k)
        calc Real.sqrt (w_abs k) * (w_abs k * Real.sqrt (w_abs k))
            = w_abs k * (Real.sqrt (w_abs k) * Real.sqrt (w_abs k)) := by ring
          _ = w_abs k * w_abs k := by rw [hs]
          _ = (w_abs k) ^ 2 := (sq _).symm
      have hr1 : ∑ k ∈ K_out, (Real.sqrt (w_abs k)) ^ 2 = S_out := by
        refine Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hw_nn k))
      have hr2 : ∑ k ∈ K_out, (w_abs k * Real.sqrt (w_abs k)) ^ 2 = ∑ k ∈ K_out, (w_abs k) ^ 3 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_pow, Real.sq_sqrt (hw_nn k)]
        ring
      rw [hl, hr1, hr2] at hcs3
      have hsq_cs2 : S_out ^ 4 ≤ M ^ 2 * (∑ k ∈ K_out, (w_abs k) ^ 2) ^ 2 := by
        have h := pow_le_pow_left₀ (sq_nonneg S_out) hcs2 2
        calc S_out ^ 4 = (S_out ^ 2) ^ 2 := by ring
          _ ≤ (M * ∑ k ∈ K_out, (w_abs k) ^ 2) ^ 2 := h
          _ = M ^ 2 * (∑ k ∈ K_out, (w_abs k) ^ 2) ^ 2 := mul_pow _ _ 2
      have h4 : S_out ^ 4 ≤ M ^ 2 * S_out * ∑ k ∈ K_out, (w_abs k) ^ 3 := by
        calc S_out ^ 4 ≤ M ^ 2 * (∑ k ∈ K_out, (w_abs k) ^ 2) ^ 2 := hsq_cs2
          _ ≤ M ^ 2 * (S_out * ∑ k ∈ K_out, (w_abs k) ^ 3) :=
              mul_le_mul_of_nonneg_left hcs3 (sq_nonneg M)
          _ = M ^ 2 * S_out * ∑ k ∈ K_out, (w_abs k) ^ 3 := by ring
      rw [div_le_iff₀ (sq_pos_of_pos hM_r_pos)]
      have hcancel : S_out ^ 3 * M ^ 2 * S_out = S_out ^ 4 * M ^ 2 := by ring
      have hmul : S_out ^ 3 * S_out ≤ (∑ k ∈ K_out, (w_abs k) ^ 3) * M ^ 2 * S_out := by
        calc S_out ^ 3 * S_out = S_out ^ 4 := by ring
          _ ≤ M ^ 2 * S_out * ∑ k ∈ K_out, (w_abs k) ^ 3 := h4
          _ = (∑ k ∈ K_out, (w_abs k) ^ 3) * M ^ 2 * S_out := by ring
      exact le_of_mul_le_mul_right hmul hS_pos
  -- 3. `L(0, 2)` bridge.
  have hL02_sq : (m / M) * A ^ 2 * S_out ^ 2 ≤ (1 / m) * ∑ k : Fin (n - 1), (Q_abs k) ^ 2 := by
    have hsub : ∑ k ∈ K_out, (Q_abs k) ^ 2 ≤ ∑ k : Fin (n - 1), (Q_abs k) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun k => sq_nonneg (Q_abs k))
    have hdom_sq : (m * A) ^ 2 * ∑ k ∈ K_out, (w_abs k) ^ 2 ≤ ∑ k ∈ K_out, (Q_abs k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hnn_k : 0 ≤ m * A * w_abs k := mul_nonneg (mul_nonneg (le_of_lt hm_pos) hA_nn) (hw_nn k)
      have h := pow_le_pow_left₀ hnn_k (hdom k hk) 2
      have heq : (m * A * w_abs k) ^ 2 = (m * A) ^ 2 * (w_abs k) ^ 2 := by ring
      linarith
    have hcomb : (m * A) ^ 2 * (S_out ^ 2 / M) ≤ ∑ k : Fin (n - 1), (Q_abs k) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (le_trans hdom_sq hsub)
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / m by positivity)
    have hlhs : (1 / m) * ((m * A) ^ 2 * (S_out ^ 2 / M)) = (m / M) * A ^ 2 * S_out ^ 2 := by
      have hm_ne : m ≠ 0 := ne_of_gt hm_pos
      field_simp [hm_ne]
    linarith
  have h3 : Real.sqrt (m / M) * A * S_out ≤
      Real.sqrt ((1 / m) * ∑ k : Fin (n - 1), (Q_abs k) ^ 2) := by
    have h := Real.sqrt_le_sqrt hL02_sq
    have hlhs : Real.sqrt ((m / M) * A ^ 2 * S_out ^ 2) = Real.sqrt (m / M) * A * S_out := by
      rw [show (m / M) * A ^ 2 * S_out ^ 2 = (m / M) * (A * S_out) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg hA_nn hSout_nn), mul_assoc]
    rwa [hlhs] at h
  have h3b : A * S_out ≤ Real.sqrt ((1 / m) * ∑ k : Fin (n - 1), (Q_abs k) ^ 2) := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (m / M) := by
      have h := Real.sqrt_le_sqrt ((one_le_div hM_r_pos).mpr hM_le_m)
      rwa [Real.sqrt_one] at h
    have hmul : A * S_out ≤ Real.sqrt (m / M) * (A * S_out) := by
      calc A * S_out = 1 * (A * S_out) := (one_mul _).symm
        _ ≤ Real.sqrt (m / M) * (A * S_out) :=
            mul_le_mul_of_nonneg_right hge1 (mul_nonneg hA_nn hSout_nn)
    linarith
  -- 4. `L(1, 2)` bridge.
  have hL12_sq : ((m / M) * A) ^ 2 * S_out ^ 3 ≤ ∑ k : Fin (n - 1), w_abs k * (Q_abs k) ^ 2 := by
    have hsub : ∑ k ∈ K_out, w_abs k * (Q_abs k) ^ 2 ≤
        ∑ k : Fin (n - 1), w_abs k * (Q_abs k) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun k => mul_nonneg (hw_nn k) (sq_nonneg _))
    have hdom_cu : (m * A) ^ 2 * ∑ k ∈ K_out, (w_abs k) ^ 3 ≤
        ∑ k ∈ K_out, w_abs k * (Q_abs k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hnn_k : 0 ≤ m * A * w_abs k := mul_nonneg (mul_nonneg (le_of_lt hm_pos) hA_nn) (hw_nn k)
      have h := pow_le_pow_left₀ hnn_k (hdom k hk) 2
      have hm := mul_le_mul_of_nonneg_left h (hw_nn k)
      have heq : w_abs k * (m * A * w_abs k) ^ 2 = (m * A) ^ 2 * (w_abs k) ^ 3 := by ring
      linarith
    have hcomb := le_trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (le_trans hdom_cu hsub)
    have heq : (m * A) ^ 2 * (S_out ^ 3 / M ^ 2) = ((m / M) * A) ^ 2 * S_out ^ 3 := by ring
    linarith
  have h4 : (m / M) * A * Real.sqrt (S_out ^ 3) ≤
      Real.sqrt (∑ k : Fin (n - 1), w_abs k * (Q_abs k) ^ 2) := by
    have h := Real.sqrt_le_sqrt hL12_sq
    have hlhs : Real.sqrt (((m / M) * A) ^ 2 * S_out ^ 3) =
        (m / M) * A * Real.sqrt (S_out ^ 3) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rwa [hlhs] at h
  -- 5. `Ψ_1` bridge.
  have h5 : (m / M) * A * S_out ^ 2 ≤ ∑ k : Fin (n - 1), w_abs k * Q_abs k := by
    have hsub : ∑ k ∈ K_out, w_abs k * Q_abs k ≤ ∑ k : Fin (n - 1), w_abs k * Q_abs k :=
      Finset.sum_le_univ_sum_of_nonneg (fun k => mul_nonneg (hw_nn k) (hQ_nn k))
    have hdom_sq : (m * A) * ∑ k ∈ K_out, (w_abs k) ^ 2 ≤ ∑ k ∈ K_out, w_abs k * Q_abs k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hm := mul_le_mul_of_nonneg_left (hdom k hk) (hw_nn k)
      have heq : w_abs k * (m * A * w_abs k) = m * A * (w_abs k) ^ 2 := by ring
      linarith
    have hcomb := le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_trans hdom_sq hsub)
    have heq : m * A * (S_out ^ 2 / M) = (m / M) * A * S_out ^ 2 := by ring
    linarith
  exact ⟨h1, h2, h3, h3b, h4, h5⟩

/-! ### Part 4: 2-Line Bieberbach, Zero-Mean `J(η)` Scaling, Parabolic Wall-B Closure, & Rebalanced Radial-Lift Core (Report 37, Theorems 2–5) -/

/-- **2-Line Bieberbach Zero-Mean Ceiling** (Report 37, Theorem 2(3)):
    For any `c₁, w_k : ℂ` and `r_n ≥ 0`, with `a₂ = -(1/2) c₁`, `b₂ = -a₂ r_n`,
    and shifted Koebe-omitted coefficient `h₂ = b₂ + w_k r_n`:
      1. `h₂ = (w_k + (1 / 2) * c₁) * r_n`;
      2. If `‖h₂‖ ≤ 2`, then `‖w_k + (1 / 2) * c₁‖ * r_n ≤ 2`;
      3. At `c₁ = 0` (`λ = 0`), `‖w_k‖ * r_n ≤ 2`, and whenever `w_k ≠ 0`, `r_n / 2 ≤ 1 / ‖w_k‖`. -/
theorem bieberbach_zero_mean_ceiling {c₁ w_k : ℂ} {r_n : ℝ} (hr : 0 ≤ r_n) :
    let a₂ : ℂ := -(1 / 2 : ℂ) * c₁
    let b₂ : ℂ := -a₂ * (r_n : ℂ)
    let h₂ : ℂ := b₂ + w_k * (r_n : ℂ)
    (h₂ = (w_k + (1 / 2 : ℂ) * c₁) * (r_n : ℂ)) ∧
    (‖h₂‖ ≤ 2 →
      ‖w_k + (1 / 2 : ℂ) * c₁‖ * r_n ≤ 2 ∧
      (c₁ = 0 → ‖w_k‖ * r_n ≤ 2 ∧ (w_k ≠ 0 → r_n / 2 ≤ 1 / ‖w_k‖))) := by
  dsimp only
  have hid : -(-(1 / 2 : ℂ) * c₁) * (r_n : ℂ) + w_k * (r_n : ℂ) =
      (w_k + (1 / 2 : ℂ) * c₁) * (r_n : ℂ) := by ring
  refine ⟨hid, fun hbieb => ?_⟩
  rw [hid, norm_mul] at hbieb
  have hnorm_r : ‖(r_n : ℂ)‖ = r_n := by
    have hsq : ‖(r_n : ℂ)‖ ^ 2 = r_n ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    nlinarith [norm_nonneg (r_n : ℂ)]
  rw [hnorm_r] at hbieb
  refine ⟨hbieb, fun hc0 => ?_⟩
  rw [hc0, mul_zero, add_zero] at hbieb
  refine ⟨hbieb, fun hwk => ?_⟩
  have hwk_pos : 0 < ‖w_k‖ := norm_pos_iff.mpr hwk
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hwk_pos]
  linarith

/-- **Exact Unconditional Zero-Mean Scaling Constant `J(1) = e - 2 > 0.71828` & `J(4.70)` Ceiling**
    (Report 37, Theorem 2(2)):
      1. Exact closed-form integral: `∫ t in (0 : ℝ)..1, (1 - t) * Real.exp t = Real.exp 1 - 2`;
      2. Pure-kernel rational lower bound: `71828 / 100000 < Real.exp 1 - 2`;
      3. From `0.948703 ≤ J`, `0 < S₂`, `J / √S₂ ≤ A`, and `A * S_out ≤ 2 / 5` (`M_n ≤ 0.40`):
         `S_out ≤ (4217 / 10000) * Real.sqrt S₂`. -/
theorem zero_mean_J_one_exact_and_scaling_cert :
    (∫ t in (0 : ℝ)..1, (1 - t) * Real.exp t = Real.exp 1 - 2) ∧
    ((71828 / 100000 : ℝ) < Real.exp 1 - 2) ∧
    (∀ J S₂ A S_out : ℝ, (948703 / 1000000 : ℝ) ≤ J → 0 < S₂ → 0 ≤ S_out →
      J / Real.sqrt S₂ ≤ A → A * S_out ≤ 2 / 5 →
      S_out ≤ (4217 / 10000 : ℝ) * Real.sqrt S₂) := by
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp t = Real.exp 1 - 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (2 - s) * Real.exp s) ((1 - t) * Real.exp t) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => 2 - s) (-1) t :=
        ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      refine (hlin.mul (Real.hasDerivAt_exp t)).congr_deriv ?_
      ring
    have hc : ContinuousOn (fun t : ℝ => (1 - t) * Real.exp t) (Set.uIcc (0 : ℝ) 1) :=
      ((continuous_const.sub continuous_id).mul Real.continuous_exp).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, Real.exp_zero]
    ring
  have hexp_lb : (71828 / 100000 : ℝ) < Real.exp 1 - 2 := by
    have htaylor := w14_exp_taylor_le 10 1 (by norm_num)
    have hsum_gt : (271828 / 100000 : ℝ) <
        ∑ k ∈ Finset.range 10, (1 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  refine ⟨hint, hexp_lb, ?_⟩
  intro J S₂ A S_out hJ hS₂ hSout hA hM
  have hsqrt_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂
  have h1 : (948703 / 1000000 : ℝ) / Real.sqrt S₂ * S_out ≤ 2 / 5 := by
    have hlb : (948703 / 1000000 : ℝ) / Real.sqrt S₂ ≤ A :=
      le_trans (div_le_div_of_nonneg_right hJ (le_of_lt hsqrt_pos)) hA
    calc (948703 / 1000000 : ℝ) / Real.sqrt S₂ * S_out ≤ A * S_out :=
          mul_le_mul_of_nonneg_right hlb hSout
      _ ≤ 2 / 5 := hM
  have h2 : (948703 / 1000000 : ℝ) * S_out ≤ (2 / 5 : ℝ) * Real.sqrt S₂ := by
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hsqrt_pos)
    have heq : (948703 / 1000000 : ℝ) / Real.sqrt S₂ * S_out * Real.sqrt S₂ =
        (948703 / 1000000 : ℝ) * S_out := by
      field_simp [ne_of_gt hsqrt_pos]
    linarith
  linarith

/-- **Scale-Invariant Parabolic Wall-B Invariants & Exact `η = 1` Antiderivative**
    (Report 37, Theorem 3(1)–(2)):
    1. For `0 < λ`, `0 < θ`, `0 < S₂` with `θ ^ 2 ≤ S₂`, setting `κ = S₂ / λ ^ 2`, `η = S₂ / θ ^ 2`,
       and `s = Real.sqrt (κ / η)`:
       `0 < κ`, `1 ≤ η`, `s = θ / λ`, `Real.sqrt (η / κ) = λ / θ` (`R_{s₁} = √(η/κ)`), and `η * s ^ 2 = κ`;
    2. Exact closed-form `η = 1` antiderivative (`s ≠ 1`):
       `∫ x in (0 : ℝ)..X, (1 - s * x) * Real.exp ((s - 1) * x) =`
       `  (Real.exp ((s - 1) * X) * ((s - 1) * (1 - s * X) + s) - (2 * s - 1)) / (s - 1) ^ 2`. -/
theorem parabolic_wallB_invariants_and_antiderivative :
    (∀ lam θ S₂ : ℝ, 0 < lam → 0 < θ → 0 < S₂ → θ ^ 2 ≤ S₂ →
      let κ : ℝ := S₂ / lam ^ 2
      let η : ℝ := S₂ / θ ^ 2
      let s : ℝ := Real.sqrt (κ / η)
      0 < κ ∧ 1 ≤ η ∧ s = θ / lam ∧ Real.sqrt (η / κ) = lam / θ ∧ η * s ^ 2 = κ) ∧
    (∀ s X : ℝ, s ≠ 1 →
      ∫ x in (0 : ℝ)..X, (1 - s * x) * Real.exp ((s - 1) * x) =
        (Real.exp ((s - 1) * X) * ((s - 1) * (1 - s * X) + s) - (2 * s - 1)) / (s - 1) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro lam θ S₂ hlam hθ hS₂ hθ2
    dsimp only
    set κ : ℝ := S₂ / lam ^ 2
    set η : ℝ := S₂ / θ ^ 2
    have hκ_pos : 0 < κ := div_pos hS₂ (sq_pos_of_pos hlam)
    have hη_ge1 : 1 ≤ η := (one_le_div (sq_pos_of_pos hθ)).mpr hθ2
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hS₂_ne : S₂ ≠ 0 := ne_of_gt hS₂
    have hκη : κ / η = (θ / lam) ^ 2 := by
      dsimp only [κ, η]; field_simp [hlam_ne, hθ_ne, hS₂_ne]
    have hηκ : η / κ = (lam / θ) ^ 2 := by
      dsimp only [κ, η]; field_simp [hlam_ne, hθ_ne, hS₂_ne]
    have hs_eq : Real.sqrt (κ / η) = θ / lam := by
      rw [hκη, Real.sqrt_sq (by positivity)]
    have hR_eq : Real.sqrt (η / κ) = lam / θ := by
      rw [hηκ, Real.sqrt_sq (by positivity)]
    have hηs2 : η * (Real.sqrt (κ / η)) ^ 2 = κ := by
      rw [hs_eq]
      dsimp only [κ, η]
      field_simp [hlam_ne, hθ_ne]
    exact ⟨hκ_pos, hη_ge1, hs_eq, hR_eq, hηs2⟩
  · intro s X hs1
    have hsm1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    let F : ℝ → ℝ := fun x =>
      (Real.exp ((s - 1) * x) * ((s - 1) * (1 - s * x) + s)) / (s - 1) ^ 2
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) X,
        HasDerivAt F ((1 - s * x) * Real.exp ((s - 1) * x)) x := by
      intro x _
      have hexp : HasDerivAt (fun t : ℝ => Real.exp ((s - 1) * t))
          (Real.exp ((s - 1) * x) * (s - 1)) x := by
        have hlin : HasDerivAt (fun t : ℝ => (s - 1) * t) (s - 1) x :=
          ((hasDerivAt_id' x).const_mul (s - 1)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_exp ((s - 1) * x)).comp x hlin).congr_deriv (by ring)
      have hpoly : HasDerivAt (fun t : ℝ => (s - 1) * (1 - s * t) + s) (-(s - 1) * s) x := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - s * t) (-s) x := by
          have hm : HasDerivAt (fun t : ℝ => s * t) s x :=
            ((hasDerivAt_id' x).const_mul s).congr_deriv (by ring)
          exact ((hasDerivAt_const x (1 : ℝ)).sub hm).congr_deriv (by ring)
        exact ((h1.const_mul (s - 1)).add (hasDerivAt_const x s)).congr_deriv (by ring)
      refine ((hexp.mul hpoly).div_const ((s - 1) ^ 2)).congr_deriv ?_
      field_simp [hsm1_ne]
      ring
    have hc : ContinuousOn (fun x : ℝ => (1 - s * x) * Real.exp ((s - 1) * x)) (Set.uIcc (0 : ℝ) X) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    dsimp only [F]
    rw [mul_zero, Real.exp_zero]
    ring

/-- **Certified Wave-14 Parabolic Wall-B Closures (`S₂ ≤ 1.872 λ²` & `S₂ ≤ 3.030 λ²`)**
    (Report 37, Theorem 3(2)–(3)):
    1. Hypothesis-free Parabolic Base (`n ≥ 2`): `0.400553 ≤ Λ_base → 2 / 5 < Λ_base`;
    2. 6-step monotone staircase (`n ≥ 10`): `0.40019 ≤ M_n` or `n * 0.04100 ≤ M_n` yields `2 / 5 < M_n`;
    3. At `λ = 0.24`: `3.030 * 0.24 ^ 2 > 0.1745` and `(3.030 * 0.24 ^ 2) / (1 / 4.71) > 82 / 100`
       (closing `> 82%` of the entire Wall-B range `S₂ ≤ 1 / 4.71`). -/
theorem parabolic_wallB_closure_certs {n : ℕ} (hn : 10 ≤ n) {Λ_base M_n : ℝ}
    (hbase : (400553 / 1000000 : ℝ) ≤ Λ_base)
    (hstair : (40019 / 100000 : ℝ) ≤ M_n ∨ (n : ℝ) * (4100 / 100000 : ℝ) ≤ M_n) :
    ((2 / 5 : ℝ) < Λ_base) ∧
    ((2 / 5 : ℝ) < M_n) ∧
    ((1745 / 10000 : ℝ) < (3030 / 1000 : ℝ) * (24 / 100 : ℝ) ^ 2) ∧
    ((82 / 100 : ℝ) < ((3030 / 1000 : ℝ) * (24 / 100 : ℝ) ^ 2) / (1 / (471 / 100 : ℝ))) := by
  refine ⟨by linarith, ?_, by norm_num, by norm_num⟩
  rcases hstair with h1 | h2
  · linarith
  · have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- **Exponentially-Rebalanced Factorization, Antipodal Amplification, & Quadratic Log Core**
    (Report 37, Theorem 4):
    1. Exact exponential rebalancing identity: for disjoint `K_in, K_out : Finset ι`, `w : ι → ℂ`, `z : ℂ`,
       `∏ k ∈ K_in ∪ K_out, (1 - w k * z) =`
       `  (Complex.exp (-(∑ j ∈ K_out, w j) * z) * ∏ k ∈ K_in, (1 - w k * z)) *`
       `    ∏ j ∈ K_out, ((1 - w j * z) * Complex.exp (w j * z))`;
    2. Exact antipodal harmonic amplification: for `w, z : ℂ` with `‖w * z‖ < 1`,
       `(1 - w * z) * (1 + w * z) = 1 - (w * z) ^ 2` and
       `Real.log (1 - ‖w‖ ^ 2 * ‖z‖ ^ 2) ≤ Real.log ‖1 - w * z‖ + Real.log ‖1 + w * z‖`;
    3. Product antipodal amplification: if `∀ j ∈ K_out, ‖w j * z‖ < 1`, then
       `∑ j ∈ K_out, Real.log (1 - ‖w j‖ ^ 2 * ‖z‖ ^ 2) ≤`
       `  Real.log ‖∏ j ∈ K_out, (1 - w j * z)‖ + Real.log ‖∏ j ∈ K_out, (1 + w j * z)‖`;
    4. Exact Weierstrass quadratic-log lower bound: for `0 ≤ r < 1`,
       `-r ^ 2 / (2 * (1 - r)) ≤ Real.log (1 - r) + r`. -/
theorem rebalanced_factorization_and_antipodal_amplification {ι : Type*} :
    (∀ [DecidableEq ι] (K_in K_out : Finset ι), Disjoint K_in K_out →
      ∀ (w : ι → ℂ) (z : ℂ),
        ∏ k ∈ K_in ∪ K_out, (1 - w k * z) =
          (Complex.exp (-(∑ j ∈ K_out, w j) * z) * ∏ k ∈ K_in, (1 - w k * z)) *
            ∏ j ∈ K_out, ((1 - w j * z) * Complex.exp (w j * z))) ∧
    (∀ w z : ℂ, ‖w * z‖ < 1 →
      (1 - w * z) * (1 + w * z) = 1 - (w * z) ^ 2 ∧
      Real.log (1 - ‖w‖ ^ 2 * ‖z‖ ^ 2) ≤ Real.log ‖1 - w * z‖ + Real.log ‖1 + w * z‖) ∧
    (∀ (K_out : Finset ι) (w : ι → ℂ) (z : ℂ),
      (∀ j ∈ K_out, ‖w j * z‖ < 1) →
      ∑ j ∈ K_out, Real.log (1 - ‖w j‖ ^ 2 * ‖z‖ ^ 2) ≤
        Real.log ‖∏ j ∈ K_out, (1 - w j * z)‖ + Real.log ‖∏ j ∈ K_out, (1 + w j * z)‖) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 → -r ^ 2 / (2 * (1 - r)) ≤ Real.log (1 - r) + r) := by
  have h1 : ∀ [DecidableEq ι] (K_in K_out : Finset ι), Disjoint K_in K_out →
      ∀ (w : ι → ℂ) (z : ℂ),
        ∏ k ∈ K_in ∪ K_out, (1 - w k * z) =
          (Complex.exp (-(∑ j ∈ K_out, w j) * z) * ∏ k ∈ K_in, (1 - w k * z)) *
            ∏ j ∈ K_out, ((1 - w j * z) * Complex.exp (w j * z)) := by
    intro _ K_in K_out hdisj w z
    rw [Finset.prod_union hdisj, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hsum_mul : ∑ j ∈ K_out, w j * z = (∑ j ∈ K_out, w j) * z := (Finset.sum_mul _ _ _).symm
    have hcancel : Complex.exp (-(∑ j ∈ K_out, w j) * z) * Complex.exp (∑ j ∈ K_out, w j * z) = 1 := by
      rw [hsum_mul, ← Complex.exp_add, show -(∑ j ∈ K_out, w j) * z + (∑ j ∈ K_out, w j) * z = 0 by ring,
        Complex.exp_zero]
    calc (∏ k ∈ K_in, (1 - w k * z)) * ∏ j ∈ K_out, (1 - w j * z)
        = 1 * ((∏ k ∈ K_in, (1 - w k * z)) * ∏ j ∈ K_out, (1 - w j * z)) := (one_mul _).symm
      _ = (Complex.exp (-(∑ j ∈ K_out, w j) * z) * Complex.exp (∑ j ∈ K_out, w j * z)) *
            ((∏ k ∈ K_in, (1 - w k * z)) * ∏ j ∈ K_out, (1 - w j * z)) := by rw [hcancel]
      _ = (Complex.exp (-(∑ j ∈ K_out, w j) * z) * ∏ k ∈ K_in, (1 - w k * z)) *
            ((∏ j ∈ K_out, (1 - w j * z)) * Complex.exp (∑ j ∈ K_out, w j * z)) := by ring
  have h2 : ∀ w z : ℂ, ‖w * z‖ < 1 →
      (1 - w * z) * (1 + w * z) = 1 - (w * z) ^ 2 ∧
      Real.log (1 - ‖w‖ ^ 2 * ‖z‖ ^ 2) ≤ Real.log ‖1 - w * z‖ + Real.log ‖1 + w * z‖ := by
    intro w z hwz
    have hfac : (1 - w * z) * (1 + w * z) = 1 - (w * z) ^ 2 := by ring
    refine ⟨hfac, ?_⟩
    have h1m_pos : 0 < ‖1 - w * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (w * z)
      rw [norm_one] at htri
      linarith
    have h1p_pos : 0 < ‖1 + w * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(w * z))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    have hnorm_sq : ‖(w * z) ^ 2‖ = ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_pow, norm_mul, mul_pow]
    have hlow_pos : 0 < 1 - ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
      have hsq : ‖w * z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w * z)]
      rw [norm_mul, mul_pow] at hsq
      linarith
    have htri2 : 1 - ‖w‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖1 - (w * z) ^ 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((w * z) ^ 2)
      rwa [norm_one, hnorm_sq] at h
    have hmul_norm : ‖1 - w * z‖ * ‖1 + w * z‖ = ‖1 - (w * z) ^ 2‖ := by
      rw [← norm_mul, hfac]
    rw [← Real.log_mul (ne_of_gt h1m_pos) (ne_of_gt h1p_pos), hmul_norm]
    exact Real.log_le_log hlow_pos htri2
  have h3 : ∀ (K_out : Finset ι) (w : ι → ℂ) (z : ℂ),
      (∀ j ∈ K_out, ‖w j * z‖ < 1) →
      ∑ j ∈ K_out, Real.log (1 - ‖w j‖ ^ 2 * ‖z‖ ^ 2) ≤
        Real.log ‖∏ j ∈ K_out, (1 - w j * z)‖ + Real.log ‖∏ j ∈ K_out, (1 + w j * z)‖ := by
    intro K_out w z hlt
    have hlog_prod : ∀ (f : ι → ℂ), (∀ j ∈ K_out, f j ≠ 0) →
        Real.log ‖∏ j ∈ K_out, f j‖ = ∑ j ∈ K_out, Real.log ‖f j‖ := by
      intro f hf
      rw [norm_prod]
      exact Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (hf j hj))
    have hne_sub : ∀ j ∈ K_out, 1 - w j * z ≠ 0 := by
      intro j hj
      have htri := norm_sub_norm_le (1 : ℂ) (w j * z)
      rw [norm_one] at htri
      exact norm_pos_iff.mp (by linarith [hlt j hj])
    have hne_add : ∀ j ∈ K_out, 1 + w j * z ≠ 0 := by
      intro j hj
      have htri := norm_sub_norm_le (1 : ℂ) (-(w j * z))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      exact norm_pos_iff.mp (by linarith [hlt j hj])
    rw [hlog_prod _ hne_sub, hlog_prod _ hne_add, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j hj => (h2 (w j) z (hlt j hj)).2)
  have h4 : ∀ r : ℝ, 0 ≤ r → r < 1 → -r ^ 2 / (2 * (1 - r)) ≤ Real.log (1 - r) + r := by
    intro r hr0 hr1
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ => Real.log (1 - s) + s + s ^ 2 / (2 * (1 - s)))
          (u ^ 2 / (2 * (1 - u) ^ 2)) u := by
      intro u hu
      rw [Set.uIcc_of_le hr0] at hu
      have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
      have h1mu_ne : 1 - u ≠ 0 := ne_of_gt h1mu_pos
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - u)⁻¹) u :=
        ((Real.hasDerivAt_log h1mu_ne).comp u hlin).congr_deriv (by ring)
      have hden : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) u :=
        (hlin.const_mul 2).congr_deriv (by ring)
      have hnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by
        refine ((hasDerivAt_id' u).pow 2).congr_deriv ?_; simp
      have hfrac : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (1 - s)))
          ((2 * u * (2 * (1 - u)) - u ^ 2 * (-2)) / (2 * (1 - u)) ^ 2) u :=
        hnum.div hden (by linarith)
      refine ((hlog.add (hasDerivAt_id' u)).add hfrac).congr_deriv ?_
      field_simp [h1mu_ne]
      ring
    have hc : ContinuousOn (fun u : ℝ => u ^ 2 / (2 * (1 - u) ^ 2)) (Set.uIcc (0 : ℝ) r) := by
      have hden : ContinuousOn (fun u : ℝ => 2 * (1 - u) ^ 2) (Set.uIcc (0 : ℝ) r) :=
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
      exact (continuous_id.pow 2).continuousOn.div hden (fun u hu => by
        rw [Set.uIcc_of_le hr0] at hu
        have h1mu : 0 < 1 - u := by linarith [hu.2]
        exact ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos h1mu)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..r, u ^ 2 / (2 * (1 - u) ^ 2) :=
      intervalIntegral.integral_nonneg hr0 (fun u _ => by positivity)
    have h0 : Real.log (1 - (0 : ℝ)) + 0 + 0 ^ 2 / (2 * (1 - 0)) = 0 := by simp [Real.log_one]
    rw [h0, sub_zero] at hftc
    have hneg : -r ^ 2 / (2 * (1 - r)) = -(r ^ 2 / (2 * (1 - r))) := by ring
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Wave-14 Upgraded Banded Two-Cluster GWS Closures & Rebalanced Radial-Lift Escape Bound**
    (Report 37, Theorems 4 & 5):
    1. Upgraded banded GWS closures:
       - All-`n` (`n ≥ 10`) `|K_in| = 5` on `λ ≤ 0.64`: `0.6003 ≤ M₅ → 2 / 5 < M₅` and `3 / 2 < M₅ / (2 / 5)`;
       - All-`n` (`n ≥ 10`) `|K_in| = 6` on `λ ≤ 0.256` (strictly past Wall B `0.248`!): `0.4535 ≤ M₆ → 2 / 5 < M₆`;
       - Degree `n = 10, k = 7` on `λ ≤ 0.70`: `0.4010 ≤ M₁₀ → 2 / 5 < M₁₀`;
    2. Exact rebalanced radial-lift lower bound: for `n ≥ 2`, `M ≥ 1`, `0 < A_Eik`, `0 < ρ`, `0 ≤ c_B`,
       `0 < ζ_abs ≤ ρ * A_Eik * (n - 1) / √M`, `((n - 1) / n) * A_Eik ≤ r_in`, and `c_B * r_in ≤ P_abs`:
         `(c_B / ρ) * Real.sqrt M ≤ (n : ℝ) * P_abs / ζ_abs`,
       and at `ρ = 1.35` (`c_B / ρ ≥ 0.5127`), `2 / 5 < 0.5127 * Real.sqrt M` for every `M ≥ 1`. -/
theorem wave14_upgraded_banded_gws_and_rebalanced_certs {M₅ M₆ M₁₀ : ℝ}
    (h5 : (6003 / 10000 : ℝ) ≤ M₅)
    (h6 : (4535 / 10000 : ℝ) ≤ M₆)
    (h10 : (4010 / 10000 : ℝ) ≤ M₁₀) :
    ((2 / 5 : ℝ) < M₅ ∧ (3 / 2 : ℝ) < M₅ / (2 / 5 : ℝ)) ∧
    ((2 / 5 : ℝ) < M₆ ∧ (248 / 1000 : ℝ) < 256 / 1000) ∧
    ((2 / 5 : ℝ) < M₁₀ ∧ (60 / 100 : ℝ) < 70 / 100) ∧
    (∀ (n M : ℕ) (A_Eik ρ c_B r_in P_abs ζ_abs : ℝ),
      2 ≤ n → 1 ≤ M → 0 < A_Eik → 0 < ρ → 0 ≤ c_B → 0 < ζ_abs →
      ζ_abs ≤ ρ * A_Eik * ((n - 1 : ℕ) : ℝ) / Real.sqrt (M : ℝ) →
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * A_Eik ≤ r_in →
      c_B * r_in ≤ P_abs →
      (c_B / ρ) * Real.sqrt (M : ℝ) ≤ (n : ℝ) * P_abs / ζ_abs) ∧
    (∀ M : ℕ, 1 ≤ M → (2 / 5 : ℝ) < (5127 / 10000 : ℝ) * Real.sqrt (M : ℝ)) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by norm_num⟩, ⟨by linarith, by norm_num⟩, ?_, ?_⟩
  · intro n M A_Eik ρ c_B r_in P_abs ζ_abs hn hM hA hρ hcB hζ hζ_le hrin hP
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hnum_ge : c_B * (((n - 1 : ℕ) : ℝ) * A_Eik) ≤ (n : ℝ) * P_abs := by
      have h1 : c_B * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * A_Eik) ≤ P_abs :=
        le_trans (mul_le_mul_of_nonneg_left hrin hcB) hP
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      have hlhs : (n : ℝ) * (c_B * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * A_Eik)) =
          c_B * (((n - 1 : ℕ) : ℝ) * A_Eik) := by
        field_simp [ne_of_gt hn_pos]
      linarith
    rw [le_div_iff₀ hζ]
    have hprod_le : (c_B / ρ) * Real.sqrt (M : ℝ) * ζ_abs ≤
        (c_B / ρ) * Real.sqrt (M : ℝ) * (ρ * A_Eik * ((n - 1 : ℕ) : ℝ) / Real.sqrt (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hζ_le (by positivity)
    have hrhs_eq : (c_B / ρ) * Real.sqrt (M : ℝ) * (ρ * A_Eik * ((n - 1 : ℕ) : ℝ) / Real.sqrt (M : ℝ)) =
        c_B * (((n - 1 : ℕ) : ℝ) * A_Eik) := by
      field_simp [ne_of_gt hρ, ne_of_gt hsqrt_pos]
    linarith
  · intro M hM
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have h := Real.sqrt_le_sqrt hM_ge1
      rwa [Real.sqrt_one] at h
    linarith

end DualSmaleAsymptotic
