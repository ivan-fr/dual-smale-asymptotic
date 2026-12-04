/-
  DualSmaleAsymptotic/Wave13ConformalEikonalCore.lean

  Pure-kernel Lean 4.36.0 formalization of Report 35 (Wave-13 Deep-Case-2 Wall-Breaker,
  Theorems 1–4 & Bonus Proposition):
    1. Conformal-Eikonal Pullback Identities & Monotonicity (`Theorem 1`):
         - `conformal_eikonal_zero_wrapping_modulus`: exact zero-wrapping modulus identity
           `‖1 - exp (-λ (x + i y))‖ ^ 2 = (1 - exp (-λ x)) ^ 2 + 4 * exp (-λ x) * sin (λ y / 2) ^ 2`.
         - `conformal_eikonal_real_part_dominance`: for `0 < λ u < 1`,
           `log (1 - λ u) ≤ log ‖1 - λ u * exp (i ψ)‖`, yielding `x ≤ r_max(u) = -(1/λ) log(1 - λ u)`
           with equality at `ψ = 0`.
         - `conformal_eikonal_unique_zero_in_strip`: on `|λ y| < 2 π` (`λ > 0`),
           `exp (-λ z) = 1 ↔ z = 0`.
         - `artanh_excess_nonneg_and_mono`: `eikArtanh t ≥ t + t ^ 3 / 3`,
           `0 < eikArtanh t / t - 1`, and strict monotonicity of `t ↦ eikArtanh t / t - 1` on `(0, 1)`.
         - `conformal_eikonal_metric_equiv`: exact equivalence of the two forms of `m(x, y)`.
         - `conformal_eikonal_pullback_ineq`: exact Conformal-Eikonal metric pullback inequality
           `m(r_max, r_max) / exp (-λ r_max) ≤ m(x, r) / exp (-λ x)` valid for BOTH `x ≥ 0` and `x < 0`.
         - `conformal_eikonal_jacobian_and_sharp_limit`: exact Jacobian cancellation `du/dx = exp (-λ x)`,
           inverse identities for `r_max(u)`, and exact sharp extremal integral
           `∫_0^{1/θ} (1 - θ x)^{1/θ} dx = 1 / (1 + θ)` (`431 / 531 > 0.8116` at `θ = 1 / 4.31`).
    2. `S₂`-Coupled Sharp Phase & Modulus Algebra (`Theorem 1(3)`):
         - `s2_log_quadratic_excess_mono`: monotonicity of `f(s) = (-log(1 - s) - s) / s ^ 2`,
           `f(s) ≤ 1/2 ≤ f(t)` across `(-1, 0) × (0, 1)`, and universal dominance
           `-x ^ 2 * f(t) ≤ log (1 - x) + x` on `[-t, t]`.
         - `s2_coupled_modulus_product_lb`: finite-sum `S₂`-coupled modulus lower bound
           `-λ x - (S₂ / θ ^ 2) * (-log (1 - θ r) - θ r) ≤ ∑ log (1 - x_k)`.
         - `s2_holder_and_cauchy_schwarz_weights`: exact Hölder (`S₂ ≤ θ S₁`, `S₂ / θ ^ 2 ≤ S₁ / θ`)
           and Cauchy-Schwarz (`S₁ ^ 2 ≤ m * S₂`) weight inequalities.
         - `s2_arg_slope_strictMono`: strict monotonicity of `g'(t) / t = c_+(t) / √(1 - c_+(t)^2)`
           on `(0, 1)` and the `S₂`-coupled finite sum bound for any `t ↦ g(t)/t^2`-monotone phase envelope.
    3. Banded Two-Cluster GWS Outer-Weight Monotonicity & Headroom (`Theorems 2 & 3`):
         - `banded_gws_outer_weight_mono_and_limit`: exact formula, strict monotonicity in `M`,
           and strict asymptotic ceiling `K * (c / A_base) / (1 - c / A_base)` for `M * ρ_out(K, M, A_n)`.
         - `wave13_global_eikonal_headroom_certs`: upgraded global headroom from `n r_n / H ≥ 0.801479`
           (Case-1b disk `2.5 A > 2.00369`, `S_in > 0.5009 > 1/2`, Near-Boundary `M_n > 0.5129`,
           `|P(ζ_k)| / r_n < 0.4991 < 1/2`).
         - `wave13_wallB_and_zero_mean_certs`: Wall-B (`S_in > 0.7528`) and zero-mean (`S_in > 0.8236`)
           weight floors plus Wall-B `|K_in| ≥ 7` bootstrap.
         - `wave13_wallA_alpha_headroom_certs`: shrunk Wall-B cutoff `λ ≥ 0.248` (`0.400230 > 2/5`) and
           Wall-A `α_in` headroom across `[0.35, 1]` (`> 0.1742`), `[0.50, 1]` (`> 0.3153`),
           and `[0.75, 1]` (`> 0.4131`).
         - `wave13_lambda_restricted_theta_exclusion_certs`: `Φ_{M₂}(3.71; λ ≤ 0.27)` & `Φ_{M₂}(3.85; λ = 0)`
           exclusion certificates (`n * 0.04100 ≥ 0.41 > 2/5` for all `n ≥ 10`).
         - `wave13_banded_all_n_kin_closures_certs`: all-`n` (`n ≥ 10`) banded closures for
           `|K_in| = 4` global (`≥ 1.2017 > 1`), `|K_in| = 5` on `λ ≤ 0.60` (`≥ 1.1009 > 1`),
           and `|K_in| = 6` on Wall B `λ ≤ 0.248` (`≥ 0.6502 > 2/5`).
         - `wave13_n10_compression_cert`: degree `n = 10` compression certificates
           (`k ∈ {5, 6}` global `≥ 0.7734 > 2/5`, `k = 7` on `λ ≤ 0.60` `≥ 0.4101 > 2/5`).
    4. Gronwall–Fekete–Szegő Cumulant Ceiling & Degree-2 Vieta–Blaschke Core (`Theorem 4 & Bonus`):
         - `gronwall_fekete_szego_inversion_identity`: exact polynomial-inversion algebraic identities
           and `b₂ ^ 2 - b₃ = -(1/6) * ((1/2) c₁ ^ 2 + s₂) * r ^ 2`.
         - `gronwall_fekete_szego_cumulant_ceiling`: `‖b₂ ^ 2 - b₃‖ ≤ 1 → ‖(1/2) c₁ ^ 2 + s₂‖ * r ^ 2 ≤ 6`
           (and at `c₁ = 0`, `‖s₂‖ * r ^ 2 ≤ 6`).
         - `deg2_blaschke_poisson_kernel_pos`: exact degree-2 Blaschke logarithmic derivative identity
           `u * B'(u) / (2 * B(u)) = (1 - β ^ 2) / ‖1 - β u ^ 2‖ ^ 2 > 0` on `‖u‖ = 1` for `|β| < 1`.
         - `deg2_blaschke_dirichlet_norm_identity`: exact summand and infinite-series Dirichlet-norm identity
           `∑' k, 2 * (k + 1) * (β ^ (k + 1) / (k + 1)) ^ 2 = 2 * log (1 / (1 - β ^ 2))` for `0 ≤ β < 1`.
         - `deg2_vieta_blaschke_area_bound`: sharp degree-2 centroid-displacement area bound
           `‖w_k - (1/2) (r₁⁻¹ + r₂⁻¹)‖ ≤ √((Area / (2 π)) * log (1 / (1 - β ^ 2)))`.
         - `vieta_blaschke_cauchy_schwarz_finite`: finite-truncation weighted Cauchy–Schwarz inequality
           for the Vieta–Blaschke–Dirichlet pairing.
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.Wave12GWSAndUnivalenceCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

open scoped BigOperators
open Complex MeasureTheory Filter

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Algebraic & Analytic Helpers -/

/-- Self-contained finite Cauchy–Schwarz inequality `(∑ u_k v_k) ^ 2 ≤ (∑ u_k ^ 2) * (∑ v_k ^ 2)`. -/
private lemma w13_cauchy_schwarz_fin {m : ℕ} (u v : Fin m → ℝ) :
    (∑ k : Fin m, u k * v k) ^ 2 ≤ (∑ k : Fin m, (u k) ^ 2) * (∑ k : Fin m, (v k) ^ 2) := by
  set A : ℝ := ∑ k : Fin m, (u k) ^ 2
  set B : ℝ := ∑ k : Fin m, u k * v k
  set C : ℝ := ∑ k : Fin m, (v k) ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun k _ => sq_nonneg (v k))
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hv0 : ∀ k : Fin m, v k = 0 := by
      intro k
      have hsq_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (v i) ^ 2 :=
        fun i _ => sq_nonneg (v i)
      have hsq0 : (v k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hsq_nn).mp hC0.symm k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := by
      dsimp only [B]
      refine Finset.sum_eq_zero ?_
      intro k _
      rw [hv0 k, mul_zero]
    rw [hB0, ← hC0]
    norm_num
  · have hsum_nn : 0 ≤ ∑ k : Fin m, (u k * C - B * v k) ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hexpand :
        ∑ k : Fin m, (u k * C - B * v k) ^ 2 = C * (A * C - B ^ 2) := by
      have hpt : ∀ k : Fin m,
          (u k * C - B * v k) ^ 2 =
            C ^ 2 * (u k) ^ 2 + (-(2 * C * B) * (u k * v k) + B ^ 2 * (v k) ^ 2) := by
        intro k; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [A, B, C]
      ring
    rw [hexpand] at hsum_nn
    have hdiff_nn : 0 ≤ A * C - B ^ 2 := by
      nlinarith
    linarith

private lemma w13_const_integral (a b c : ℝ) :
    ∫ _t in a..b, c = (b - a) * c := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s * c) c t :=
    fun t _ => ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_const.intervalIntegrable a b)]
  ring

private lemma w13_geom_sum_mul (t : ℝ) :
    ∀ N : ℕ, (1 - t) * (∑ k ∈ Finset.range N, t ^ k) = 1 - t ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, w13_geom_sum_mul t N]
    ring

private lemma w13_hasDerivAt_log_partial (t : ℝ) :
    ∀ N : ℕ, HasDerivAt
      (fun s : ℝ => ∑ k ∈ Finset.range N, s ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (∑ k ∈ Finset.range N, t ^ k) t
  | 0 => by simpa using hasDerivAt_const t (0 : ℝ)
  | N + 1 => by
    have ih := w13_hasDerivAt_log_partial t N
    have hterm : HasDerivAt (fun s : ℝ => s ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) (t ^ N) t := by
      have hpow := (hasDerivAt_id' t).pow (N + 1)
      refine (hpow.div_const ((N + 1 : ℕ) : ℝ)).congr_deriv ?_
      have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      simp only [Nat.succ_sub_one, mul_one]
      exact mul_div_cancel_left₀ (t ^ N) hne
    have hfun :
        (fun s : ℝ => ∑ k ∈ Finset.range (N + 1), s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        fun s : ℝ => (∑ k ∈ Finset.range N, s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
          s ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
      ext s
      exact Finset.sum_range_succ _ N
    rw [hfun, Finset.sum_range_succ]
    exact ih.add hterm

/-! ### Part 1: Conformal-Eikonal Pullback Identities & Monotonicity (`Theorem 1`) -/

/-- Self-contained inverse hyperbolic tangent `artanh(t) = (1 / 2) * log ((1 + t) / (1 - t))`
    on `(-1, 1)` (Report 35, Theorem 1(2)). -/
noncomputable def eikArtanh (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))

/-- Conformal-Eikonal Riemannian metric envelope
    `m(x, r) = (1 - (θ r) ^ 2) ^ (1 / (2 θ)) * exp (-λ x * artanh(θ r) / (θ r))`
    (Report 35, Theorem 1(2)). -/
noncomputable def eikMetric (θ lam x r : ℝ) : ℝ :=
  (1 - (θ * r) ^ 2) ^ (1 / (2 * θ)) * Real.exp (-lam * x * (eikArtanh (θ * r) / (θ * r)))

private lemma w13_hasDerivAt_eikArtanh {u : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1) :
    HasDerivAt eikArtanh ((1 - u ^ 2)⁻¹) u := by
  unfold eikArtanh
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hq_pos : 0 < (1 + u) / (1 - u) := div_pos h1pu h1mu
  have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - u) ^ 2) u := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
    refine (h1.div h2 (ne_of_gt h1mu)).congr_deriv ?_
    ring
  have hlog := (Real.hasDerivAt_log (ne_of_gt hq_pos)).comp u hdiv
  refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hinv_q : ((1 + u) / (1 - u))⁻¹ = (1 - u) / (1 + u) := inv_div (1 + u) (1 - u)
  rw [hinv_q]
  apply mul_right_cancel₀ (ne_of_gt (mul_pos h1pu (sq_pos_of_pos h1mu)))
  have hc1 : ((1 - u) / (1 + u)) * (1 + u) = 1 - u := div_mul_cancel₀ _ (ne_of_gt h1pu)
  have hc2 : (2 / (1 - u) ^ 2) * (1 - u) ^ 2 = 2 := div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos h1mu))
  have hc3 : (1 - u ^ 2)⁻¹ * (1 - u ^ 2) = 1 := inv_mul_cancel₀ (ne_of_gt h1mu2)
  calc (1 / 2 : ℝ) * (((1 - u) / (1 + u)) * (2 / (1 - u) ^ 2)) * ((1 + u) * (1 - u) ^ 2)
      = (1 / 2 : ℝ) * (((1 - u) / (1 + u)) * (1 + u)) * ((2 / (1 - u) ^ 2) * (1 - u) ^ 2) := by ring
    _ = (1 / 2 : ℝ) * (1 - u) * 2 := by rw [hc1, hc2]
    _ = 1 - u := by ring
    _ = ((1 - u ^ 2)⁻¹ * (1 - u ^ 2)) * (1 - u) := by rw [hc3, one_mul]
    _ = (1 - u ^ 2)⁻¹ * ((1 + u) * (1 - u) ^ 2) := by ring

/-- **Exact Zero-Wrapping Modulus Identity for `w(z) = (1 - exp (-λ z)) / λ`**
    (Report 35, Theorem 1(2)):
    For every `λ, x, y : ℝ`,
      `‖1 - exp (-λ (x + i y))‖ ^ 2 = (1 - exp (-λ x)) ^ 2 + 4 * exp (-λ x) * sin (λ y / 2) ^ 2`,
    and whenever `0 < λ`,
      `‖(1 - exp (-λ (x + i y))) / λ‖ ^ 2 = ((1 - exp (-λ x)) ^ 2 + 4 * exp (-λ x) * sin (λ y / 2) ^ 2) / λ ^ 2`. -/
theorem conformal_eikonal_zero_wrapping_modulus (lam x y : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(lam : ℂ) * ⟨x, y⟩)‖ ^ 2 =
      (1 - Real.exp (-lam * x)) ^ 2 + 4 * Real.exp (-lam * x) * Real.sin (lam * y / 2) ^ 2 ∧
    (0 < lam →
      ‖((1 : ℂ) - Complex.exp (-(lam : ℂ) * ⟨x, y⟩)) / (lam : ℂ)‖ ^ 2 =
        ((1 - Real.exp (-lam * x)) ^ 2 + 4 * Real.exp (-lam * x) * Real.sin (lam * y / 2) ^ 2) /
          lam ^ 2) := by
  have harg_re : (-(lam : ℂ) * ⟨x, y⟩).re = -lam * x := by
    simp [Complex.mul_re]
  have harg_im : (-(lam : ℂ) * ⟨x, y⟩).im = -lam * y := by
    simp [Complex.mul_im]
  have htrig_half : 1 - Real.cos (lam * y) = 2 * Real.sin (lam * y / 2) ^ 2 := by
    have hcos_add := Real.cos_add (lam * y / 2) (lam * y / 2)
    rw [show lam * y / 2 + lam * y / 2 = lam * y by ring] at hcos_add
    have hpyth := Real.cos_sq_add_sin_sq (lam * y / 2)
    nlinarith
  have hmain :
      ‖(1 : ℂ) - Complex.exp (-(lam : ℂ) * ⟨x, y⟩)‖ ^ 2 =
        (1 - Real.exp (-lam * x)) ^ 2 + 4 * Real.exp (-lam * x) * Real.sin (lam * y / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_re, Complex.exp_im, harg_re, harg_im]
    have hpyth := Real.cos_sq_add_sin_sq (-lam * y)
    have hcos_neg : Real.cos (-lam * y) = Real.cos (lam * y) := by
      rw [show -lam * y = -(lam * y) by ring, Real.cos_neg]
    have hexpand :
        (1 - Real.exp (-lam * x) * Real.cos (-lam * y)) *
            (1 - Real.exp (-lam * x) * Real.cos (-lam * y)) +
          (0 - Real.exp (-lam * x) * Real.sin (-lam * y)) *
            (0 - Real.exp (-lam * x) * Real.sin (-lam * y)) =
        1 - 2 * Real.exp (-lam * x) * Real.cos (-lam * y) +
          Real.exp (-lam * x) ^ 2 * (Real.cos (-lam * y) ^ 2 + Real.sin (-lam * y) ^ 2) := by
      ring
    rw [hexpand, hpyth, mul_one, hcos_neg]
    nlinarith
  refine ⟨hmain, fun hlam => ?_⟩
  rw [norm_div, div_pow, hmain]
  have hnorm_lam : ‖(lam : ℂ)‖ ^ 2 = lam ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hnorm_lam]

/-- **Exact Exponential-Series Real-Part Dominance** (Report 35, Theorem 1(2)):
    For `0 < λ`, `0 < u`, `λ * u < 1`, and every `ψ : ℝ`:
      1. `1 - λ u ≤ ‖1 - λ u * exp (i ψ)‖` (with equality at `ψ = 0`);
      2. `log (1 - λ u) ≤ log ‖1 - λ u * exp (i ψ)‖`;
      3. `-(1 / λ) * log ‖1 - λ u * exp (i ψ)‖ ≤ -(1 / λ) * log (1 - λ u)`
         (giving `x ≤ r_max(u)` on every level curve `|w(z)| = u`, with equality at `ψ = 0`). -/
theorem conformal_eikonal_real_part_dominance {lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u)
    (hlu : lam * u < 1) (ψ : ℝ) :
    1 - lam * u ≤ ‖(1 : ℂ) - ((lam * u : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ∧
    ‖(1 : ℂ) - ((lam * u : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℝ))‖ = 1 - lam * u ∧
    Real.log (1 - lam * u) ≤
      Real.log ‖(1 : ℂ) - ((lam * u : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ∧
    -(1 / lam) * Real.log ‖(1 : ℂ) - ((lam * u : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ≤
      -(1 / lam) * Real.log (1 - lam * u) := by
  set q : ℝ := lam * u
  have hq_pos : 0 < q := mul_pos hlam hu
  have h1mq_pos : 0 < 1 - q := by linarith
  have hIψ_re : (Complex.I * (ψ : ℂ)).re = 0 := by simp
  have hIψ_im : (Complex.I * (ψ : ℂ)).im = ψ := by simp
  have hnorm_sq :
      ‖(1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ^ 2 =
        1 - 2 * q * Real.cos ψ + q ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im,
      hIψ_re, hIψ_im, Real.exp_zero, one_mul, one_mul]
    have hpyth := Real.cos_sq_add_sin_sq ψ
    nlinarith
  have hcos_le : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have hsq_ge : (1 - q) ^ 2 ≤ ‖(1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith
  have hnorm_ge : 1 - q ≤ ‖(1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ := by
    nlinarith [norm_nonneg ((1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))]
  have heq0 : ‖(1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))‖ = 1 - q := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsq0 : ‖(1 : ℂ) - (q : ℂ)‖ ^ 2 = (1 - q) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    nlinarith [norm_nonneg ((1 : ℂ) - (q : ℂ))]
  have hlog_ge :
      Real.log (1 - q) ≤ Real.log ‖(1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ :=
    Real.log_le_log h1mq_pos hnorm_ge
  have hrmax :
      -(1 / lam) * Real.log ‖(1 : ℂ) - (q : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ≤
        -(1 / lam) * Real.log (1 - q) := by
    have hinv_pos : 0 < 1 / lam := div_pos one_pos hlam
    nlinarith
  exact ⟨hnorm_ge, heq0, hlog_ge, hrmax⟩

/-- **Uniqueness of the Zero `z = 0` of `w(z) = (1 - exp (-λ z)) / λ` in the Strip `|λ y| < 2 π`**
    (Report 35, Theorem 1(2)):
    For `0 < λ` and any `z : ℂ` with `|λ * z.im| < 2 * π`, `exp (-λ z) = 1 ↔ z = 0`. -/
theorem conformal_eikonal_unique_zero_in_strip {lam : ℝ} (hlam : 0 < lam) {z : ℂ}
    (hstrip : |lam * z.im| < 2 * Real.pi) :
    Complex.exp (-(lam : ℂ) * z) = 1 ↔ z = 0 := by
  constructor
  · intro hexp
    have hmod := (conformal_eikonal_zero_wrapping_modulus lam z.re z.im).1
    have hz_eta : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
    rw [hz_eta, hexp, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hmod
    have ht1_nn : 0 ≤ (1 - Real.exp (-lam * z.re)) ^ 2 := sq_nonneg _
    have ht2_nn : 0 ≤ 4 * Real.exp (-lam * z.re) * Real.sin (lam * z.im / 2) ^ 2 := by
      have hexp_pos := Real.exp_pos (-lam * z.re)
      positivity
    have ht1_eq : (1 - Real.exp (-lam * z.re)) ^ 2 = 0 := by linarith
    have ht2_eq : 4 * Real.exp (-lam * z.re) * Real.sin (lam * z.im / 2) ^ 2 = 0 := by linarith
    have hexp_x : Real.exp (-lam * z.re) = 1 := by
      have hsub0 : 1 - Real.exp (-lam * z.re) = 0 := sq_eq_zero_iff.mp ht1_eq
      linarith
    have hx0 : z.re = 0 := by
      have hlog := congrArg Real.log hexp_x
      rw [Real.log_exp, Real.log_one] at hlog
      nlinarith
    have hsin0 : Real.sin (lam * z.im / 2) = 0 := by
      rw [hexp_x, mul_one] at ht2_eq
      have hsq0 : Real.sin (lam * z.im / 2) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    have hy0 : z.im = 0 := by
      set θ : ℝ := lam * z.im / 2
      have hθ_abs : |θ| < Real.pi := by
        have h1 : |lam * z.im / 2| = |lam * z.im| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp only [θ]
        linarith
      have hθ0 : θ = 0 := by
        rcases lt_trichotomy θ 0 with hneg | hzero | hpos
        · have hneg_pos : 0 < -θ := by linarith
          have hneg_lt : -θ < Real.pi := by
            rw [abs_of_neg hneg] at hθ_abs
            exact hθ_abs
          have hsin_pos : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi hneg_pos hneg_lt
          rw [Real.sin_neg] at hsin_pos
          linarith
        · exact hzero
        · have hpos_lt : θ < Real.pi := by
            rw [abs_of_pos hpos] at hθ_abs
            exact hθ_abs
          have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hpos_lt
          linarith
      dsimp only [θ] at hθ0
      nlinarith
    exact Complex.ext hx0 hy0
  · intro hz
    rw [hz, mul_zero, Complex.exp_zero]

/-- **Exact `artanh` Excess Nonnegativity, Cubic Lower Bound, & Strict Monotonicity**
    (Report 35, Theorem 1(2)):
    1. For `0 ≤ t < 1`, `t + t ^ 3 / 3 ≤ eikArtanh t` (in particular `t ≤ eikArtanh t`);
    2. For `0 < t < 1`, `0 < t ^ 2 / 3 ≤ eikArtanh t / t - 1`;
    3. For `0 < a < b < 1`, `eikArtanh a / a - 1 < eikArtanh b / b - 1`. -/
theorem artanh_excess_nonneg_and_mono :
    (∀ t : ℝ, 0 ≤ t → t < 1 → t + t ^ 3 / 3 ≤ eikArtanh t) ∧
    (∀ t : ℝ, 0 < t → t < 1 → 0 < t ^ 2 / 3 ∧ t ^ 2 / 3 ≤ eikArtanh t / t - 1) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < 1 → eikArtanh a / a - 1 < eikArtanh b / b - 1) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t < 1 → t + t ^ 3 / 3 ≤ eikArtanh t := by
    intro t ht0 ht1
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => eikArtanh s - (s + s ^ 3 / 3))
          (u ^ 4 / (1 - u ^ 2)) u := by
      intro u hu
      rw [Set.uIcc_of_le ht0] at hu
      have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have ha := w13_hasDerivAt_eikArtanh (by linarith [hu.1]) (by linarith [hu.2])
      have hpoly : HasDerivAt (fun s : ℝ => s + s ^ 3 / 3) (1 + u ^ 2) u := by
        have hcube : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (u ^ 2) u := by
          refine (((hasDerivAt_id' u).pow 3).div_const 3).congr_deriv ?_
          simp only [Nat.cast_ofNat, mul_one]
          ring
        exact (hasDerivAt_id' u).add hcube
      refine (ha.sub hpoly).congr_deriv ?_
      apply mul_right_cancel₀ (ne_of_gt h1mu2_pos)
      have hc1 : (1 - u ^ 2)⁻¹ * (1 - u ^ 2) = 1 := inv_mul_cancel₀ (ne_of_gt h1mu2_pos)
      have hc2 : (u ^ 4 / (1 - u ^ 2)) * (1 - u ^ 2) = u ^ 4 :=
        div_mul_cancel₀ _ (ne_of_gt h1mu2_pos)
      calc ((1 - u ^ 2)⁻¹ - (1 + u ^ 2)) * (1 - u ^ 2)
          = (1 - u ^ 2)⁻¹ * (1 - u ^ 2) - (1 + u ^ 2) * (1 - u ^ 2) := by ring
        _ = 1 - (1 + u ^ 2) * (1 - u ^ 2) := by rw [hc1]
        _ = u ^ 4 := by ring
        _ = (u ^ 4 / (1 - u ^ 2)) * (1 - u ^ 2) := hc2.symm
    have hc : ContinuousOn (fun u : ℝ => u ^ 4 / (1 - u ^ 2)) (Set.uIcc (0 : ℝ) t) := by
      have hnum : ContinuousOn (fun u : ℝ => u ^ 4) (Set.uIcc (0 : ℝ) t) :=
        (continuous_id.pow 4).continuousOn
      have hden : ContinuousOn (fun u : ℝ => 1 - u ^ 2) (Set.uIcc (0 : ℝ) t) :=
        (continuous_const.sub (continuous_id.pow 2)).continuousOn
      refine hnum.div hden (fun u hu => ?_)
      rw [Set.uIcc_of_le ht0] at hu
      have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact ne_of_gt hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, u ^ 4 / (1 - u ^ 2) := by
      refine intervalIntegral.integral_nonneg ht0 ?_
      intro u hu
      exact div_nonneg (by positivity) (by nlinarith [hu.1, hu.2])
    have h0 : eikArtanh 0 - (0 + (0 : ℝ) ^ 3 / 3) = 0 := by
      unfold eikArtanh
      simp [Real.log_one]
    rw [h0, sub_zero] at hftc
    linarith
  have h2 : ∀ t : ℝ, 0 < t → t < 1 → 0 < t ^ 2 / 3 ∧ t ^ 2 / 3 ≤ eikArtanh t / t - 1 := by
    intro t ht0 ht1
    have hge := h1 t (le_of_lt ht0) ht1
    refine ⟨div_pos (sq_pos_of_pos ht0) (by norm_num), ?_⟩
    have hmul : (t ^ 2 / 3 + 1) * t ≤ (eikArtanh t / t) * t := by
      rw [div_mul_cancel₀ _ (ne_of_gt ht0)]
      linarith
    have hdiv := le_of_mul_le_mul_right hmul ht0
    linarith
  have h3 : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      eikArtanh a / a - 1 < eikArtanh b / b - 1 := by
    intro a b ha hab hb
    -- Step 1: `2 * s ^ 3 / 3 ≤ s / (1 - s ^ 2) - eikArtanh s` for all `s ∈ [0, b]`.
    have hN_ge : ∀ s : ℝ, 0 ≤ s → s ≤ b →
        2 * s ^ 3 / 3 ≤ s / (1 - s ^ 2) - eikArtanh s := by
      intro s hs0 hsb
      have hdN : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun v : ℝ => v / (1 - v ^ 2) - eikArtanh v - 2 * v ^ 3 / 3)
            (2 * u ^ 4 * (2 - u ^ 2) / (1 - u ^ 2) ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hs0] at hu
        have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hden : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * u) u := by
          have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
            refine ((hasDerivAt_id' u).pow 2).congr_deriv ?_
            simp
          exact ((hasDerivAt_const u (1 : ℝ)).sub hsq).congr_deriv (by ring)
        have hquot := (hasDerivAt_id' u).div hden (ne_of_gt h1mu2_pos)
        have hart := w13_hasDerivAt_eikArtanh (by linarith [hu.1]) (by linarith [hu.2])
        have hcub : HasDerivAt (fun v : ℝ => 2 * v ^ 3 / 3) (2 * u ^ 2) u := by
          refine ((((hasDerivAt_id' u).pow 3).const_mul 2).div_const 3).congr_deriv ?_
          simp only [Nat.cast_ofNat, mul_one]
          ring
        refine ((hquot.sub hart).sub hcub).congr_deriv ?_
        have hsq_pos : 0 < (1 - u ^ 2) ^ 2 := sq_pos_of_pos h1mu2_pos
        apply mul_right_cancel₀ (ne_of_gt hsq_pos)
        have hc1 : ((1 * (1 - u ^ 2) - u * (-2 * u)) / (1 - u ^ 2) ^ 2) * (1 - u ^ 2) ^ 2 =
            1 + u ^ 2 := by
          rw [div_mul_cancel₀ _ (ne_of_gt hsq_pos)]; ring
        have hc2 : (1 - u ^ 2)⁻¹ * (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := by
          calc (1 - u ^ 2)⁻¹ * (1 - u ^ 2) ^ 2 = ((1 - u ^ 2)⁻¹ * (1 - u ^ 2)) * (1 - u ^ 2) := by ring
            _ = 1 - u ^ 2 := by rw [inv_mul_cancel₀ (ne_of_gt h1mu2_pos), one_mul]
        have hc3 : (2 * u ^ 4 * (2 - u ^ 2) / (1 - u ^ 2) ^ 2) * (1 - u ^ 2) ^ 2 =
            2 * u ^ 4 * (2 - u ^ 2) := div_mul_cancel₀ _ (ne_of_gt hsq_pos)
        calc ((1 * (1 - u ^ 2) - u * (-2 * u)) / (1 - u ^ 2) ^ 2 - (1 - u ^ 2)⁻¹ - 2 * u ^ 2) *
              (1 - u ^ 2) ^ 2
            = ((1 * (1 - u ^ 2) - u * (-2 * u)) / (1 - u ^ 2) ^ 2) * (1 - u ^ 2) ^ 2 -
              (1 - u ^ 2)⁻¹ * (1 - u ^ 2) ^ 2 - 2 * u ^ 2 * (1 - u ^ 2) ^ 2 := by ring
          _ = (1 + u ^ 2) - (1 - u ^ 2) - 2 * u ^ 2 * (1 - u ^ 2) ^ 2 := by rw [hc1, hc2]
          _ = 2 * u ^ 4 * (2 - u ^ 2) := by ring
          _ = (2 * u ^ 4 * (2 - u ^ 2) / (1 - u ^ 2) ^ 2) * (1 - u ^ 2) ^ 2 := hc3.symm
      have hcN : ContinuousOn (fun u : ℝ => 2 * u ^ 4 * (2 - u ^ 2) / (1 - u ^ 2) ^ 2)
          (Set.uIcc (0 : ℝ) s) := by
        have hnum : ContinuousOn (fun u : ℝ => 2 * u ^ 4 * (2 - u ^ 2)) (Set.uIcc (0 : ℝ) s) :=
          ((continuous_const.mul (continuous_id.pow 4)).mul
            (continuous_const.sub (continuous_id.pow 2))).continuousOn
        have hden : ContinuousOn (fun u : ℝ => (1 - u ^ 2) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          ((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousOn
        refine hnum.div hden (fun u hu => ?_)
        rw [Set.uIcc_of_le hs0] at hu
        have hpos : 0 < (1 - u ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith [hu.1, hu.2])
        exact ne_of_gt hpos
      have hftcN := intervalIntegral.integral_eq_sub_of_hasDerivAt hdN hcN.intervalIntegrable
      have hnnN : 0 ≤ ∫ u in (0 : ℝ)..s, 2 * u ^ 4 * (2 - u ^ 2) / (1 - u ^ 2) ^ 2 := by
        refine intervalIntegral.integral_nonneg hs0 ?_
        intro u hu
        have h2mu2 : 0 ≤ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hnum : 0 ≤ 2 * u ^ 4 * (2 - u ^ 2) := mul_nonneg (by positivity) h2mu2
        exact div_nonneg hnum (sq_nonneg _)
      have hN0 : (0 : ℝ) / (1 - 0 ^ 2) - eikArtanh 0 - 2 * 0 ^ 3 / 3 = 0 := by
        unfold eikArtanh; simp [Real.log_one]
      rw [hN0, sub_zero] at hftcN
      linarith
    -- Step 2: FTC on `[a, b]` for `u ↦ eikArtanh u / u`, whose derivative is `≥ 2 * a / 3 > 0`.
    have hdH : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => eikArtanh s / s)
          ((u / (1 - u ^ 2) - eikArtanh u) / u ^ 2) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt hab)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hart := w13_hasDerivAt_eikArtanh (by linarith [hu.1]) (by linarith [hu.2])
      refine (hart.div (hasDerivAt_id' u) (ne_of_gt hu_pos)).congr_deriv ?_
      rw [mul_one, ← div_eq_inv_mul]
    have hcH : ContinuousOn (fun u : ℝ => (u / (1 - u ^ 2) - eikArtanh u) / u ^ 2)
        (Set.uIcc a b) := by
      have hc1 : ContinuousOn (fun u : ℝ => u / (1 - u ^ 2)) (Set.uIcc a b) := by
        have hden : ContinuousOn (fun u : ℝ => 1 - u ^ 2) (Set.uIcc a b) :=
          (continuous_const.sub (continuous_id.pow 2)).continuousOn
        refine continuousOn_id.div hden (fun u hu => ?_)
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        exact ne_of_gt hpos
      have hc2 : ContinuousOn eikArtanh (Set.uIcc a b) := fun u hu => by
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        exact (w13_hasDerivAt_eikArtanh (by linarith [hu.1]) (by linarith [hu.2])).continuousAt.continuousWithinAt
      exact (hc1.sub hc2).div ((continuous_id.pow 2).continuousOn) (fun u hu => by
        rw [Set.uIcc_of_le (le_of_lt hab)] at hu
        exact ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha hu.1)))
    have hftcH := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH hcH.intervalIntegrable
    have hmono : ∫ _u in a..b, (2 * a / 3 : ℝ) ≤
        ∫ u in a..b, (u / (1 - u ^ 2) - eikArtanh u) / u ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hab)
        (continuous_const.intervalIntegrable a b) hcH.intervalIntegrable ?_
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hN := hN_ge u (le_of_lt hu_pos) hu.2
      have hle_u : 2 * u / 3 ≤ (u / (1 - u ^ 2) - eikArtanh u) / u ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]
        linarith
      linarith [hu.1]
    rw [w13_const_integral a b (2 * a / 3)] at hmono
    have hpos : 0 < (b - a) * (2 * a / 3) := mul_pos (by linarith) (by linarith)
    linarith
  exact ⟨h1, h2, h3⟩

/-- **Exact Equivalence of the Two Forms of the Conformal-Eikonal Metric**
    (Report 35, Theorem 1(2)):
    For `0 < θ`, `0 < r`, `θ * r < 1`, and any `lam, x : ℝ`:
      1. Log form:
         `((1 + lam * (x / r)) / (2 * θ)) * log (1 - θ * r) + ((1 - lam * (x / r)) / (2 * θ)) * log (1 + θ * r)`
         `= (1 / (2 * θ)) * log (1 - (θ * r) ^ 2) - lam * x * (eikArtanh (θ * r) / (θ * r))`;
      2. Product form:
         `(1 - θ * r) ^ ((1 + lam * (x / r)) / (2 * θ)) * (1 + θ * r) ^ ((1 - lam * (x / r)) / (2 * θ))`
         `= eikMetric θ lam x r`. -/
theorem conformal_eikonal_metric_equiv {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) (hθr : θ * r < 1)
    (lam x : ℝ) :
    ((1 + lam * (x / r)) / (2 * θ)) * Real.log (1 - θ * r) +
        ((1 - lam * (x / r)) / (2 * θ)) * Real.log (1 + θ * r) =
      (1 / (2 * θ)) * Real.log (1 - (θ * r) ^ 2) -
        lam * x * (eikArtanh (θ * r) / (θ * r)) ∧
    (1 - θ * r) ^ ((1 + lam * (x / r)) / (2 * θ)) *
        (1 + θ * r) ^ ((1 - lam * (x / r)) / (2 * θ)) =
      eikMetric θ lam x r := by
  set t : ℝ := θ * r
  have ht0 : 0 < t := mul_pos hθ hr
  have h1mt_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hlog_sq : Real.log (1 - t ^ 2) = Real.log (1 - t) + Real.log (1 + t) := by
    have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfac, Real.log_mul (ne_of_gt h1mt_pos) (ne_of_gt h1pt_pos)]
  have hart_eq : eikArtanh t = (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) := by
    unfold eikArtanh
    rw [Real.log_div (ne_of_gt h1pt_pos) (ne_of_gt h1mt_pos)]
  have hcoeff : lam * (x / r) / (2 * θ) = lam * x * ((1 / 2 : ℝ) / t) := by
    dsimp only [t]
    have hden_ne : 2 * θ * r ≠ 0 := ne_of_gt (by positivity)
    apply mul_right_cancel₀ hden_ne
    have h2θ_ne : 2 * θ ≠ 0 := ne_of_gt (by positivity)
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hθr_ne : θ * r ≠ 0 := ne_of_gt ht0
    calc (lam * (x / r) / (2 * θ)) * (2 * θ * r)
        = ((lam * (x / r) / (2 * θ)) * (2 * θ)) * r := by ring
      _ = lam * ((x / r) * r) := by rw [div_mul_cancel₀ _ h2θ_ne]; ring
      _ = lam * x := by rw [div_mul_cancel₀ _ hr_ne]
      _ = (lam * x * (1 / 2 : ℝ) * 2) * 1 := by ring
      _ = (lam * x * (1 / 2 : ℝ) * 2) * ((θ * r)⁻¹ * (θ * r)) := by rw [inv_mul_cancel₀ hθr_ne]
      _ = (lam * x * ((1 / 2 : ℝ) / (θ * r))) * (2 * θ * r) := by rw [div_eq_mul_inv]; ring
  have hlog_id :
      ((1 + lam * (x / r)) / (2 * θ)) * Real.log (1 - t) +
          ((1 - lam * (x / r)) / (2 * θ)) * Real.log (1 + t) =
        (1 / (2 * θ)) * Real.log (1 - t ^ 2) - lam * x * (eikArtanh t / t) := by
    rw [hlog_sq, hart_eq]
    have hstep1 :
        ((1 + lam * (x / r)) / (2 * θ)) * Real.log (1 - t) +
            ((1 - lam * (x / r)) / (2 * θ)) * Real.log (1 + t) =
          (1 / (2 * θ)) * (Real.log (1 - t) + Real.log (1 + t)) -
            (lam * (x / r) / (2 * θ)) * (Real.log (1 + t) - Real.log (1 - t)) := by ring
    have hstep2 :
        lam * x * (((1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t))) / t) =
          (lam * x * ((1 / 2 : ℝ) / t)) * (Real.log (1 + t) - Real.log (1 - t)) := by ring
    rw [hstep1, hstep2, hcoeff]
  refine ⟨hlog_id, ?_⟩
  unfold eikMetric
  rw [Real.rpow_def_of_pos h1mt_pos, Real.rpow_def_of_pos h1pt_pos,
    Real.rpow_def_of_pos h1mt2_pos, ← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith

/-- **Exact Conformal-Eikonal Metric Pullback Inequality (Valid for BOTH `x ≥ 0` AND `x < 0`)**
    (Report 35, Theorem 1(2)):
    For `0 < θ`, `0 ≤ λ`, `0 < r ≤ r_max`, `θ * r_max < 1`, and ANY `x : ℝ` with `x ≤ r`
    (regardless of whether `x ≥ 0` or `x < 0`!):
      `eikMetric θ lam r_max r_max / exp (-lam * r_max) ≤ eikMetric θ lam x r / exp (-lam * x)`.
    Moreover, at the origin `r = 0, x = 0`, `eikMetric θ lam r_max r_max / exp (-lam * r_max) ≤ 1`. -/
theorem conformal_eikonal_pullback_ineq {θ lam x r r_max : ℝ}
    (hθ : 0 < θ) (hlam : 0 ≤ lam) (hr0 : 0 < r) (hr_le : r ≤ r_max)
    (hrmax : θ * r_max < 1) (hxr : x ≤ r) :
    eikMetric θ lam r_max r_max / Real.exp (-lam * r_max) ≤
      eikMetric θ lam x r / Real.exp (-lam * x) ∧
    eikMetric θ lam r_max r_max / Real.exp (-lam * r_max) ≤ 1 := by
  have hrmax_pos : 0 < r_max := lt_of_lt_of_le hr0 hr_le
  have hθr_pos : 0 < θ * r := mul_pos hθ hr0
  have hθrmax_pos : 0 < θ * r_max := mul_pos hθ hrmax_pos
  have hθr_le : θ * r ≤ θ * r_max := mul_le_mul_of_nonneg_left hr_le (le_of_lt hθ)
  have hθr_lt1 : θ * r < 1 := lt_of_le_of_lt hθr_le hrmax
  have hE_r_pos : 0 < eikArtanh (θ * r) / (θ * r) - 1 := by
    obtain ⟨hpos, hge⟩ := artanh_excess_nonneg_and_mono.2.1 (θ * r) hθr_pos hθr_lt1
    exact lt_of_lt_of_le hpos hge
  have hE_rmax_pos : 0 < eikArtanh (θ * r_max) / (θ * r_max) - 1 := by
    obtain ⟨hpos, hge⟩ := artanh_excess_nonneg_and_mono.2.1 (θ * r_max) hθrmax_pos hrmax
    exact lt_of_lt_of_le hpos hge
  have hE_le : eikArtanh (θ * r) / (θ * r) - 1 ≤
      eikArtanh (θ * r_max) / (θ * r_max) - 1 := by
    rcases eq_or_lt_of_le hθr_le with heq | hlt
    · rw [heq]
    · exact le_of_lt (artanh_excess_nonneg_and_mono.2.2 (θ * r) (θ * r_max) hθr_pos hlt hrmax)
  have hdiv_form : ∀ a b : ℝ,
      eikMetric θ lam a b / Real.exp (-lam * a) =
        (1 - (θ * b) ^ 2) ^ (1 / (2 * θ)) *
          Real.exp (-lam * a * (eikArtanh (θ * b) / (θ * b) - 1)) := by
    intro a b
    unfold eikMetric
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring
  rw [hdiv_form r_max r_max, hdiv_form x r]
  have hbase_pos : 0 < 1 - (θ * r_max) ^ 2 := by nlinarith
  have hbase_le : 1 - (θ * r_max) ^ 2 ≤ 1 - (θ * r) ^ 2 := by nlinarith
  have hexp_pow_nn : 0 ≤ 1 / (2 * θ) := by positivity
  have hpow_le : (1 - (θ * r_max) ^ 2) ^ (1 / (2 * θ)) ≤ (1 - (θ * r) ^ 2) ^ (1 / (2 * θ)) :=
    Real.rpow_le_rpow (le_of_lt hbase_pos) hbase_le hexp_pow_nn
  have hpow_le1 : (1 - (θ * r_max) ^ 2) ^ (1 / (2 * θ)) ≤ 1 := by
    have h1 := Real.rpow_le_rpow (le_of_lt hbase_pos) (by nlinarith : 1 - (θ * r_max) ^ 2 ≤ 1)
      hexp_pow_nn
    rwa [Real.one_rpow] at h1
  -- Exponent comparison valid for BOTH `x ≥ 0` and `x < 0`!
  have hexp_arg_le :
      lam * x * (eikArtanh (θ * r) / (θ * r) - 1) ≤
        lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1) := by
    rcases le_or_gt x 0 with hx_np | hx_pos
    · have hlhs_np : lam * x * (eikArtanh (θ * r) / (θ * r) - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam hx_np) (le_of_lt hE_r_pos)
      have hrhs_nn : 0 ≤ lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1) :=
        mul_nonneg (mul_nonneg hlam (le_of_lt hrmax_pos)) (le_of_lt hE_rmax_pos)
      linarith
    · have hx_le_rmax : x ≤ r_max := le_trans hxr hr_le
      have hlamx_le : lam * x ≤ lam * r_max := mul_le_mul_of_nonneg_left hx_le_rmax hlam
      exact mul_le_mul hlamx_le hE_le (le_of_lt hE_r_pos) (mul_nonneg hlam (le_of_lt hrmax_pos))
  have hexp_le :
      Real.exp (-lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1)) ≤
        Real.exp (-lam * x * (eikArtanh (θ * r) / (θ * r) - 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_le1 :
      Real.exp (-lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1)) ≤ 1 := by
    have hnp : -lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1) ≤ 0 := by
      have hnn : 0 ≤ lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1) :=
        mul_nonneg (mul_nonneg hlam (le_of_lt hrmax_pos)) (le_of_lt hE_rmax_pos)
      linarith
    have h1 := Real.exp_le_exp.mpr hnp
    rwa [Real.exp_zero] at h1
  refine ⟨mul_le_mul hpow_le hexp_le (le_of_lt (Real.exp_pos _))
      (Real.rpow_nonneg (by linarith) _), ?_⟩
  calc (1 - (θ * r_max) ^ 2) ^ (1 / (2 * θ)) *
        Real.exp (-lam * r_max * (eikArtanh (θ * r_max) / (θ * r_max) - 1))
      ≤ 1 * 1 := mul_le_mul hpow_le1 hexp_le1 (le_of_lt (Real.exp_pos _)) (by norm_num)
    _ = 1 := mul_one 1

/-- **Exact Jacobian Cancellation & Sharp Extremal Limit Integral** (Report 35, Theorem 1(2)):
    1. For `0 < λ`, `u(x) = (1 - exp (-λ x)) / λ` satisfies `du/dx = exp (-λ x)`;
    2. `r_max(v) = -(1 / λ) * log (1 - λ v)` satisfies `exp (-λ * r_max(v)) = 1 - λ v`,
       `r_max(u(x)) = x`, `u(r_max(v)) = v`, and `dr_max/dv = (1 - λ v)⁻¹` for `λ v < 1`;
    3. For every `0 < θ`,
         `∫ x in (0 : ℝ)..(1 / θ), (1 - θ * x) ^ (1 / θ) = 1 / (1 + θ)`;
    4. At `θ = 1 / 4.31`, `1 / (1 + 1 / 4.31) = 431 / 531` and `0.8116 < 431 / 531`. -/
theorem conformal_eikonal_jacobian_and_sharp_limit {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    (∀ x : ℝ, HasDerivAt (fun s : ℝ => (1 - Real.exp (-lam * s)) / lam) (Real.exp (-lam * x)) x) ∧
    (∀ x : ℝ, -(1 / lam) * Real.log (1 - lam * ((1 - Real.exp (-lam * x)) / lam)) = x) ∧
    (∀ v : ℝ, lam * v < 1 →
      Real.exp (-lam * (-(1 / lam) * Real.log (1 - lam * v))) = 1 - lam * v ∧
      (1 - Real.exp (-lam * (-(1 / lam) * Real.log (1 - lam * v)))) / lam = v ∧
      HasDerivAt (fun s : ℝ => -(1 / lam) * Real.log (1 - lam * s)) ((1 - lam * v)⁻¹) v) ∧
    (∫ x in (0 : ℝ)..(1 / θ), (1 - θ * x) ^ (1 / θ) = 1 / (1 + θ)) ∧
    ((1 : ℝ) / (1 + 1 / (431 / 100 : ℝ)) = 431 / 531 ∧ (8116 / 10000 : ℝ) < 431 / 531) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hdu : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (1 - Real.exp (-lam * s)) / lam)
      (Real.exp (-lam * x)) x := by
    intro x
    have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) x :=
      ((hasDerivAt_id' x).const_mul (-lam)).congr_deriv (by ring)
    have hexp := (Real.hasDerivAt_exp (-lam * x)).comp x hlin
    have hnum := (hasDerivAt_const x (1 : ℝ)).sub hexp
    refine (hnum.div_const lam).congr_deriv ?_
    have htop : 0 - Real.exp (-lam * x) * -lam = Real.exp (-lam * x) * lam := by ring
    rw [htop, mul_div_cancel_right₀ _ hlam_ne]
  have hleft_inv : ∀ x : ℝ,
      -(1 / lam) * Real.log (1 - lam * ((1 - Real.exp (-lam * x)) / lam)) = x := by
    intro x
    have hcancel : lam * ((1 - Real.exp (-lam * x)) / lam) = 1 - Real.exp (-lam * x) :=
      mul_div_cancel₀ _ hlam_ne
    rw [hcancel, show 1 - (1 - Real.exp (-lam * x)) = Real.exp (-lam * x) by ring, Real.log_exp]
    calc -(1 / lam) * (-lam * x) = ((1 / lam) * lam) * x := by ring
      _ = 1 * x := by rw [one_div_mul_cancel hlam_ne]
      _ = x := one_mul x
  have hright_inv : ∀ v : ℝ, lam * v < 1 →
      Real.exp (-lam * (-(1 / lam) * Real.log (1 - lam * v))) = 1 - lam * v ∧
      (1 - Real.exp (-lam * (-(1 / lam) * Real.log (1 - lam * v)))) / lam = v ∧
      HasDerivAt (fun s : ℝ => -(1 / lam) * Real.log (1 - lam * s)) ((1 - lam * v)⁻¹) v := by
    intro v hv
    have h1mlv_pos : 0 < 1 - lam * v := by linarith
    have hexp_eq : Real.exp (-lam * (-(1 / lam) * Real.log (1 - lam * v))) = 1 - lam * v := by
      have harg : -lam * (-(1 / lam) * Real.log (1 - lam * v)) = Real.log (1 - lam * v) := by
        calc -lam * (-(1 / lam) * Real.log (1 - lam * v))
            = (lam * (1 / lam)) * Real.log (1 - lam * v) := by ring
          _ = 1 * Real.log (1 - lam * v) := by rw [mul_one_div_cancel hlam_ne]
          _ = Real.log (1 - lam * v) := one_mul _
      rw [harg, Real.exp_log h1mlv_pos]
    have hu_eq : (1 - Real.exp (-lam * (-(1 / lam) * Real.log (1 - lam * v)))) / lam = v := by
      rw [hexp_eq, show 1 - (1 - lam * v) = lam * v by ring]
      exact mul_div_cancel_left₀ v hlam_ne
    have hderiv : HasDerivAt (fun s : ℝ => -(1 / lam) * Real.log (1 - lam * s))
        ((1 - lam * v)⁻¹) v := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - lam * s) (-lam) v := by
        have hm : HasDerivAt (fun s : ℝ => lam * s) lam v :=
          ((hasDerivAt_id' v).const_mul lam).congr_deriv (by ring)
        exact ((hasDerivAt_const v (1 : ℝ)).sub hm).congr_deriv (by ring)
      have hlog := (Real.hasDerivAt_log (ne_of_gt h1mlv_pos)).comp v hlin
      refine (hlog.const_mul (-(1 / lam))).congr_deriv ?_
      calc -(1 / lam) * ((1 - lam * v)⁻¹ * -lam)
          = ((1 / lam) * lam) * (1 - lam * v)⁻¹ := by ring
        _ = 1 * (1 - lam * v)⁻¹ := by rw [one_div_mul_cancel hlam_ne]
        _ = (1 - lam * v)⁻¹ := one_mul _
    exact ⟨hexp_eq, hu_eq, hderiv⟩
  have hint : ∫ x in (0 : ℝ)..(1 / θ), (1 - θ * x) ^ (1 / θ) = 1 / (1 + θ) := by
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have h1pθ_pos : 0 < 1 + θ := by linarith
    have h1pθ_ne : 1 + θ ≠ 0 := ne_of_gt h1pθ_pos
    have hp_ge1 : (1 : ℝ) ≤ 1 / θ + 1 := by
      have hpos : 0 < 1 / θ := div_pos one_pos hθ
      linarith
    have hp_ne : 1 / θ + 1 ≠ 0 := ne_of_gt (by linarith)
    let F : ℝ → ℝ := fun s => -((1 - θ * s) ^ (1 / θ + 1)) / (1 + θ)
    have hdF : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / θ), HasDerivAt F ((1 - θ * x) ^ (1 / θ)) x := by
      intro x _
      have hlin : HasDerivAt (fun s : ℝ => 1 - θ * s) (-θ) x := by
        have hm : HasDerivAt (fun s : ℝ => θ * s) θ x :=
          ((hasDerivAt_id' x).const_mul θ).congr_deriv (by ring)
        exact ((hasDerivAt_const x (1 : ℝ)).sub hm).congr_deriv (by ring)
      have hpow0 : HasDerivAt (fun y : ℝ => y ^ (1 / θ + 1))
          ((1 / θ + 1) * (1 - θ * x) ^ ((1 / θ + 1) - 1)) (1 - θ * x) :=
        Real.hasDerivAt_rpow_const (Or.inr hp_ge1)
      have hrpow := hpow0.comp x hlin
      refine (hrpow.neg.div_const (1 + θ)).congr_deriv ?_
      rw [add_sub_cancel_right]
      have hcoef : -((1 / θ + 1) * (1 - θ * x) ^ (1 / θ) * -θ) =
          (1 - θ * x) ^ (1 / θ) * (1 + θ) := by
        calc -((1 / θ + 1) * (1 - θ * x) ^ (1 / θ) * -θ)
            = (1 - θ * x) ^ (1 / θ) * ((1 / θ) * θ + θ) := by ring
          _ = (1 - θ * x) ^ (1 / θ) * (1 + θ) := by rw [one_div_mul_cancel hθ_ne]
      rw [hcoef, mul_div_cancel_right₀ _ h1pθ_ne]
    have hcont : Continuous (fun x : ℝ => (1 - θ * x) ^ (1 / θ)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
        (fun _ => Or.inr (le_of_lt (div_pos one_pos hθ)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hcont.intervalIntegrable 0 (1 / θ))]
    dsimp only [F]
    rw [mul_one_div_cancel hθ_ne, sub_self, Real.zero_rpow hp_ne, neg_zero, zero_div,
      mul_zero, sub_zero, Real.one_rpow]
    ring
  exact ⟨hdu, hleft_inv, hright_inv, hint, ⟨by norm_num, by norm_num⟩⟩

/-! ### Part 2: `S₂`-Coupled Sharp Phase & Modulus Algebra (`Theorem 1(3)`) -/

/-- Normalized quadratic log-remainder `f(s) = (-log (1 - s) - s) / s ^ 2` (Report 35, Theorem 1(3)). -/
noncomputable def logQuadExcess (s : ℝ) : ℝ :=
  (-Real.log (1 - s) - s) / s ^ 2

/-- **Monotonicity & Universal Quadratic Dominance of `f(s) = (-log (1 - s) - s) / s ^ 2`**
    (Report 35, Theorem 1(3)):
    1. For `0 < t < 1`, `1 / 2 ≤ logQuadExcess t`;
    2. For `-1 < s < 0`, `logQuadExcess s ≤ 1 / 2`;
    3. For `0 < a ≤ b < 1`, `logQuadExcess a ≤ logQuadExcess b`;
    4. For `0 < t < 1` and every `x ∈ [-t, t]`,
         `-x ^ 2 * logQuadExcess t ≤ Real.log (1 - x) + x`. -/
theorem s2_log_quadratic_excess_mono :
    (∀ t : ℝ, 0 < t → t < 1 → (1 / 2 : ℝ) ≤ logQuadExcess t) ∧
    (∀ s : ℝ, -1 < s → s < 0 → logQuadExcess s ≤ (1 / 2 : ℝ)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → logQuadExcess a ≤ logQuadExcess b) ∧
    (∀ t x : ℝ, 0 < t → t < 1 → -t ≤ x → x ≤ t →
      -(x ^ 2) * logQuadExcess t ≤ Real.log (1 - x) + x) := by
  have hpos_half : ∀ t : ℝ, 0 < t → t < 1 → (1 / 2 : ℝ) ≤ logQuadExcess t := by
    intro t ht0 ht1
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun v : ℝ => -Real.log (1 - v) - v - v ^ 2 / 2)
          (u ^ 2 / (1 - u)) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt ht0)] at hu
      have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
      have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun v : ℝ => -Real.log (1 - v)) ((1 - u)⁻¹) u :=
        (((Real.hasDerivAt_log (ne_of_gt h1mu_pos)).comp u hlin).neg).congr_deriv (by ring)
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        refine (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv ?_
        simp
      refine ((hlog.sub (hasDerivAt_id' u)).sub hsq).congr_deriv ?_
      apply mul_right_cancel₀ (ne_of_gt h1mu_pos)
      calc ((1 - u)⁻¹ - 1 - u) * (1 - u)
          = (1 - u)⁻¹ * (1 - u) - (1 + u) * (1 - u) := by ring
        _ = 1 - (1 + u) * (1 - u) := by rw [inv_mul_cancel₀ (ne_of_gt h1mu_pos)]
        _ = u ^ 2 := by ring
        _ = (u ^ 2 / (1 - u)) * (1 - u) := (div_mul_cancel₀ _ (ne_of_gt h1mu_pos)).symm
    have hc : ContinuousOn (fun u : ℝ => u ^ 2 / (1 - u)) (Set.uIcc (0 : ℝ) t) := by
      have hnum : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc (0 : ℝ) t) :=
        (continuous_id.pow 2).continuousOn
      have hden : ContinuousOn (fun u : ℝ => 1 - u) (Set.uIcc (0 : ℝ) t) :=
        (continuous_const.sub continuous_id).continuousOn
      refine hnum.div hden (fun u hu => ?_)
      rw [Set.uIcc_of_le (le_of_lt ht0)] at hu
      have hpos : 0 < 1 - u := by linarith [hu.2]
      exact ne_of_gt hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, u ^ 2 / (1 - u) := by
      refine intervalIntegral.integral_nonneg (le_of_lt ht0) ?_
      intro u hu
      exact div_nonneg (sq_nonneg u) (by linarith [hu.2])
    have h0 : -Real.log (1 - (0 : ℝ)) - 0 - 0 ^ 2 / 2 = 0 := by simp [Real.log_one]
    rw [h0, sub_zero] at hftc
    unfold logQuadExcess
    rw [le_div_iff₀ (sq_pos_of_pos ht0)]
    linarith
  have hneg_half : ∀ s : ℝ, -1 < s → s < 0 → logQuadExcess s ≤ (1 / 2 : ℝ) := by
    intro s hs_lo hs_hi
    set w : ℝ := -s
    have hw0 : 0 < w := by linarith
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) w,
        HasDerivAt (fun v : ℝ => Real.log (1 + v) - v + v ^ 2 / 2)
          (u ^ 2 / (1 + u)) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt hw0)] at hu
      have h1pu_pos : 0 < 1 + u := by linarith [hu.1]
      have hlin : HasDerivAt (fun v : ℝ => 1 + v) 1 u :=
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + u)⁻¹) u :=
        ((Real.hasDerivAt_log (ne_of_gt h1pu_pos)).comp u hlin).congr_deriv (by ring)
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        refine (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv ?_
        simp
      refine ((hlog.sub (hasDerivAt_id' u)).add hsq).congr_deriv ?_
      apply mul_right_cancel₀ (ne_of_gt h1pu_pos)
      calc ((1 + u)⁻¹ - 1 + u) * (1 + u)
          = (1 + u)⁻¹ * (1 + u) - (1 - u) * (1 + u) := by ring
        _ = 1 - (1 - u) * (1 + u) := by rw [inv_mul_cancel₀ (ne_of_gt h1pu_pos)]
        _ = u ^ 2 := by ring
        _ = (u ^ 2 / (1 + u)) * (1 + u) := (div_mul_cancel₀ _ (ne_of_gt h1pu_pos)).symm
    have hc : ContinuousOn (fun u : ℝ => u ^ 2 / (1 + u)) (Set.uIcc (0 : ℝ) w) := by
      have hnum : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc (0 : ℝ) w) :=
        (continuous_id.pow 2).continuousOn
      have hden : ContinuousOn (fun u : ℝ => 1 + u) (Set.uIcc (0 : ℝ) w) :=
        (continuous_const.add continuous_id).continuousOn
      refine hnum.div hden (fun u hu => ?_)
      rw [Set.uIcc_of_le (le_of_lt hw0)] at hu
      have hpos : 0 < 1 + u := by linarith [hu.1]
      exact ne_of_gt hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..w, u ^ 2 / (1 + u) := by
      refine intervalIntegral.integral_nonneg (le_of_lt hw0) ?_
      intro u hu
      exact div_nonneg (sq_nonneg u) (by linarith [hu.1])
    have h0 : Real.log (1 + (0 : ℝ)) - 0 + 0 ^ 2 / 2 = 0 := by simp [Real.log_one]
    rw [h0, sub_zero] at hftc
    have h1ms : 1 - s = 1 + w := by dsimp only [w]; ring
    have hs2 : s ^ 2 = w ^ 2 := by dsimp only [w]; ring
    unfold logQuadExcess
    rw [div_le_iff₀ (sq_pos_of_ne_zero (ne_of_lt hs_hi)), h1ms, hs2]
    dsimp only [w] at hftc hnn ⊢
    linarith
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → logQuadExcess a ≤ logQuadExcess b := by
    intro a b ha hab hb
    -- Helper: `0 ≤ s ^ 2 / (1 - s) + 2 * log (1 - s) + 2 * s` for `s ∈ [0, b]`.
    have hh_nn : ∀ s : ℝ, 0 ≤ s → s ≤ b →
        0 ≤ s ^ 2 / (1 - s) + 2 * Real.log (1 - s) + 2 * s := by
      intro s hs0 hsb
      have hdh : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun v : ℝ => v ^ 2 / (1 - v) + 2 * Real.log (1 - v) + 2 * v)
            (u ^ 2 / (1 - u) ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hs0] at hu
        have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
        have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
          refine ((hasDerivAt_id' u).pow 2).congr_deriv ?_
          simp
        have hq := hsq.div hlin (ne_of_gt h1mu_pos)
        have hlog : HasDerivAt (fun v : ℝ => 2 * Real.log (1 - v)) (-(2 * (1 - u)⁻¹)) u :=
          (((Real.hasDerivAt_log (ne_of_gt h1mu_pos)).comp u hlin).const_mul 2).congr_deriv (by ring)
        have h2v : HasDerivAt (fun v : ℝ => 2 * v) 2 u :=
          ((hasDerivAt_id' u).const_mul 2).congr_deriv (by ring)
        refine ((hq.add hlog).add h2v).congr_deriv ?_
        have hsq_pos : 0 < (1 - u) ^ 2 := sq_pos_of_pos h1mu_pos
        apply mul_right_cancel₀ (ne_of_gt hsq_pos)
        have hc1 : ((2 * u * (1 - u) - u ^ 2 * -1) / (1 - u) ^ 2) * (1 - u) ^ 2 =
            2 * u * (1 - u) + u ^ 2 := by
          rw [div_mul_cancel₀ _ (ne_of_gt hsq_pos)]; ring
        have hc2 : (1 - u)⁻¹ * (1 - u) ^ 2 = 1 - u := by
          calc (1 - u)⁻¹ * (1 - u) ^ 2 = ((1 - u)⁻¹ * (1 - u)) * (1 - u) := by ring
            _ = 1 - u := by rw [inv_mul_cancel₀ (ne_of_gt h1mu_pos), one_mul]
        have hc3 : (u ^ 2 / (1 - u) ^ 2) * (1 - u) ^ 2 = u ^ 2 :=
          div_mul_cancel₀ _ (ne_of_gt hsq_pos)
        calc ((2 * u * (1 - u) - u ^ 2 * -1) / (1 - u) ^ 2 + -(2 * (1 - u)⁻¹) + 2) * (1 - u) ^ 2
            = ((2 * u * (1 - u) - u ^ 2 * -1) / (1 - u) ^ 2) * (1 - u) ^ 2 -
              2 * ((1 - u)⁻¹ * (1 - u) ^ 2) + 2 * (1 - u) ^ 2 := by ring
          _ = (2 * u * (1 - u) + u ^ 2) - 2 * (1 - u) + 2 * (1 - u) ^ 2 := by rw [hc1, hc2]
          _ = u ^ 2 := by ring
          _ = (u ^ 2 / (1 - u) ^ 2) * (1 - u) ^ 2 := hc3.symm
      have hch : ContinuousOn (fun u : ℝ => u ^ 2 / (1 - u) ^ 2) (Set.uIcc (0 : ℝ) s) := by
        have hnum : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc (0 : ℝ) s) :=
          (continuous_id.pow 2).continuousOn
        have hden : ContinuousOn (fun u : ℝ => (1 - u) ^ 2) (Set.uIcc (0 : ℝ) s) :=
          ((continuous_const.sub continuous_id).pow 2).continuousOn
        refine hnum.div hden (fun u hu => ?_)
        rw [Set.uIcc_of_le hs0] at hu
        have hpos : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by linarith [hu.2])
        exact ne_of_gt hpos
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdh hch.intervalIntegrable
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..s, u ^ 2 / (1 - u) ^ 2 := by
        refine intervalIntegral.integral_nonneg hs0 ?_
        intro u _
        exact div_nonneg (sq_nonneg u) (sq_nonneg _)
      have h0 : (0 : ℝ) ^ 2 / (1 - 0) + 2 * Real.log (1 - 0) + 2 * 0 = 0 := by simp [Real.log_one]
      rw [h0, sub_zero] at hftc
      linarith
    have hdf : ∀ u ∈ Set.uIcc a b,
        HasDerivAt logQuadExcess
          ((u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
      have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      have hnum : HasDerivAt (fun v : ℝ => -Real.log (1 - v) - v) ((1 - u)⁻¹ - 1) u :=
        ((((Real.hasDerivAt_log (ne_of_gt h1mu_pos)).comp u hlin).neg).sub
          (hasDerivAt_id' u)).congr_deriv (by ring)
      have hden : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
        refine ((hasDerivAt_id' u).pow 2).congr_deriv ?_
        simp
      unfold logQuadExcess
      refine (hnum.div hden (ne_of_gt (sq_pos_of_pos hu_pos))).congr_deriv ?_
      have hu4_pos : 0 < u ^ 4 := pow_pos hu_pos 4
      apply mul_right_cancel₀ (ne_of_gt (mul_pos hu4_pos h1mu_pos))
      have h1mu_ne : 1 - u ≠ 0 := ne_of_gt h1mu_pos
      have hu3_ne : u ^ 3 ≠ 0 := ne_of_gt (pow_pos hu_pos 3)
      have hsq2 : (u ^ 2) ^ 2 = u ^ 4 := by ring
      rw [hsq2]
      have hc1 : (((1 - u)⁻¹ - 1) * u ^ 2 - (-Real.log (1 - u) - u) * (2 * u)) / u ^ 4 * u ^ 4 =
          ((1 - u)⁻¹ - 1) * u ^ 2 - (-Real.log (1 - u) - u) * (2 * u) :=
        div_mul_cancel₀ _ (ne_of_gt hu4_pos)
      have hc2 : (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ h1mu_ne
      have hc3 : ((u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3) * u ^ 3 =
          u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u := div_mul_cancel₀ _ hu3_ne
      have hc4 : (u ^ 2 / (1 - u)) * (1 - u) = u ^ 2 := div_mul_cancel₀ _ h1mu_ne
      calc ((((1 - u)⁻¹ - 1) * u ^ 2 - (-Real.log (1 - u) - u) * (2 * u)) / u ^ 4) *
            (u ^ 4 * (1 - u))
          = (((((1 - u)⁻¹ - 1) * u ^ 2 - (-Real.log (1 - u) - u) * (2 * u)) / u ^ 4) * u ^ 4) *
              (1 - u) := by ring
        _ = (((1 - u)⁻¹ - 1) * u ^ 2 - (-Real.log (1 - u) - u) * (2 * u)) * (1 - u) := by rw [hc1]
        _ = ((1 - u)⁻¹ * (1 - u)) * u ^ 2 - u ^ 2 * (1 - u) +
              (2 * Real.log (1 - u) + 2 * u) * u * (1 - u) := by ring
        _ = 1 * u ^ 2 - u ^ 2 * (1 - u) + (2 * Real.log (1 - u) + 2 * u) * u * (1 - u) := by rw [hc2]
        _ = u * (u ^ 2 + (2 * Real.log (1 - u) + 2 * u) * (1 - u)) := by ring
        _ = u * ((u ^ 2 / (1 - u)) * (1 - u) + (2 * Real.log (1 - u) + 2 * u) * (1 - u)) := by rw [hc4]
        _ = (u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) * (u * (1 - u)) := by ring
        _ = (((u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3) * u ^ 3) *
              (u * (1 - u)) := by rw [hc3]
        _ = ((u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3) * (u ^ 4 * (1 - u)) := by ring
    have hcf : ContinuousOn
        (fun u : ℝ => (u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3)
        (Set.uIcc a b) := by
      have hc1 : ContinuousOn (fun u : ℝ => u ^ 2 / (1 - u)) (Set.uIcc a b) := by
        have hnum : ContinuousOn (fun u : ℝ => u ^ 2) (Set.uIcc a b) :=
          (continuous_id.pow 2).continuousOn
        have hden : ContinuousOn (fun u : ℝ => 1 - u) (Set.uIcc a b) :=
          (continuous_const.sub continuous_id).continuousOn
        refine hnum.div hden (fun u hu => ?_)
        rw [Set.uIcc_of_le hab] at hu
        have hpos : 0 < 1 - u := by linarith [hu.2]
        exact ne_of_gt hpos
      have hc2 : ContinuousOn (fun u : ℝ => 2 * Real.log (1 - u)) (Set.uIcc a b) := fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
        have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
        exact (((Real.hasDerivAt_log (ne_of_gt h1mu_pos)).comp u hlin).const_mul 2).continuousAt.continuousWithinAt
      exact ((hc1.add hc2).add ((continuous_const.mul continuous_id).continuousOn)).div
        ((continuous_id.pow 3).continuousOn) (fun u hu => by
          rw [Set.uIcc_of_le hab] at hu
          exact ne_of_gt (pow_pos (lt_of_lt_of_le ha hu.1) 3))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdf hcf.intervalIntegrable
    have hnn : 0 ≤ ∫ u in a..b, (u ^ 2 / (1 - u) + 2 * Real.log (1 - u) + 2 * u) / u ^ 3 := by
      refine intervalIntegral.integral_nonneg hab ?_
      intro u hu
      exact div_nonneg (hh_nn u (le_of_lt (lt_of_lt_of_le ha hu.1)) hu.2)
        (pow_nonneg (le_of_lt (lt_of_lt_of_le ha hu.1)) 3)
    linarith
  have hdom : ∀ t x : ℝ, 0 < t → t < 1 → -t ≤ x → x ≤ t →
      -(x ^ 2) * logQuadExcess t ≤ Real.log (1 - x) + x := by
    intro t x ht0 ht1 hx_lo hx_hi
    rcases lt_trichotomy x 0 with hx_neg | hx_zero | hx_pos
    · have hle : logQuadExcess x ≤ logQuadExcess t :=
        le_trans (hneg_half x (by linarith) hx_neg) (hpos_half t ht0 ht1)
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg x)
      unfold logQuadExcess at hmul ⊢
      rw [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_ne_zero (ne_of_lt hx_neg)))] at hmul
      linarith
    · subst hx_zero
      simp [Real.log_one]
    · have hle : logQuadExcess x ≤ logQuadExcess t := hmono x t hx_pos hx_hi ht1
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg x)
      unfold logQuadExcess at hmul ⊢
      rw [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hx_pos))] at hmul
      linarith
  exact ⟨hpos_half, hneg_half, hmono, hdom⟩

/-- **`S₂`-Coupled Sharp Finite-Product Modulus Lower Bound** (Report 35, Theorem 1(3)):
    For weights `w : Fin m → ℝ` with `0 ≤ w k ≤ θ` (`0 < θ`), `0 < r`, `θ * r < 1`,
    and `x : Fin m → ℝ` with `|x k| ≤ w k * r` and `∑ x k = lam * x_re`:
      `-lam * x_re - ((∑ (w k) ^ 2) / θ ^ 2) * (-Real.log (1 - θ * r) - θ * r) ≤ ∑ Real.log (1 - x k)`. -/
theorem s2_coupled_modulus_product_lb {m : ℕ} (w x : Fin m → ℝ)
    {θ r lam x_re : ℝ}
    (hθ : 0 < θ) (hr : 0 < r) (hθr : θ * r < 1)
    (_hw_nn : ∀ k : Fin m, 0 ≤ w k)
    (hw_le : ∀ k : Fin m, w k ≤ θ)
    (hx_abs : ∀ k : Fin m, |x k| ≤ w k * r)
    (hx_sum : ∑ k : Fin m, x k = lam * x_re) :
    -lam * x_re -
        ((∑ k : Fin m, (w k) ^ 2) / θ ^ 2) * (-Real.log (1 - θ * r) - θ * r) ≤
      ∑ k : Fin m, Real.log (1 - x k) := by
  set t : ℝ := θ * r
  have ht0 : 0 < t := mul_pos hθ hr
  have hf_nn : 0 ≤ logQuadExcess t := by
    have h1 := s2_log_quadratic_excess_mono.1 t ht0 hθr
    linarith
  have hpt : ∀ k : Fin m,
      -x k - (w k * r) ^ 2 * logQuadExcess t ≤ Real.log (1 - x k) := by
    intro k
    have hxk_le_t : |x k| ≤ t :=
      le_trans (hx_abs k) (mul_le_mul_of_nonneg_right (hw_le k) (le_of_lt hr))
    have hlo : -t ≤ x k := neg_le_of_abs_le hxk_le_t
    have hhi : x k ≤ t := le_of_abs_le hxk_le_t
    have hdom := s2_log_quadratic_excess_mono.2.2.2 t (x k) ht0 hθr hlo hhi
    have hsq_le : (x k) ^ 2 ≤ (w k * r) ^ 2 := by
      rw [← sq_abs (x k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx_abs k) 2
    have hmul := mul_le_mul_of_nonneg_right hsq_le hf_nn
    linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
  have hrhs_eq :
      ∑ k : Fin m, (-x k - (w k * r) ^ 2 * logQuadExcess t) =
        -lam * x_re - ((∑ k : Fin m, (w k) ^ 2) / θ ^ 2) * (-Real.log (1 - t) - t) := by
    have hterm : ∀ k : Fin m,
        -x k - (w k * r) ^ 2 * logQuadExcess t =
          -x k - (w k) ^ 2 * (r ^ 2 * logQuadExcess t) := fun k => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hx_sum]
    have hfac : r ^ 2 * logQuadExcess t = (-Real.log (1 - t) - t) / θ ^ 2 := by
      unfold logQuadExcess
      dsimp only [t]
      have hθ2_ne : θ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hθ)
      have hr2_ne : r ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hr)
      have hθr2_ne : (θ * r) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ht0)
      apply mul_right_cancel₀ hθr2_ne
      calc r ^ 2 * ((-Real.log (1 - θ * r) - θ * r) / (θ * r) ^ 2) * (θ * r) ^ 2
          = r ^ 2 * (((-Real.log (1 - θ * r) - θ * r) / (θ * r) ^ 2) * (θ * r) ^ 2) := by ring
        _ = r ^ 2 * (-Real.log (1 - θ * r) - θ * r) := by rw [div_mul_cancel₀ _ hθr2_ne]
        _ = (((-Real.log (1 - θ * r) - θ * r) / θ ^ 2) * θ ^ 2) * r ^ 2 := by
              rw [div_mul_cancel₀ _ hθ2_ne]; ring
        _ = ((-Real.log (1 - θ * r) - θ * r) / θ ^ 2) * (θ * r) ^ 2 := by ring
    rw [hfac]
    ring
  linarith

/-- **Exact Hölder & Cauchy–Schwarz Weight Inequalities for `S₁` and `S₂`**
    (Report 35, Theorem 1(3)):
    For `w : Fin m → ℝ` with `0 ≤ w k ≤ θ` (`0 < θ`), `S₁ = ∑ w k`, `S₂ = ∑ (w k) ^ 2`:
      1. `S₂ ≤ θ * S₁`;
      2. `S₂ / θ ^ 2 ≤ S₁ / θ`;
      3. When `S₁ = 1`, `S₂ / θ ^ 2 ≤ 1 / θ` and `S₂ ≤ θ`;
      4. `S₁ ^ 2 ≤ m * S₂`. -/
theorem s2_holder_and_cauchy_schwarz_weights {m : ℕ} (w : Fin m → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hw_nn : ∀ k : Fin m, 0 ≤ w k) (hw_le : ∀ k : Fin m, w k ≤ θ) :
    (∑ k : Fin m, (w k) ^ 2) ≤ θ * (∑ k : Fin m, w k) ∧
    (∑ k : Fin m, (w k) ^ 2) / θ ^ 2 ≤ (∑ k : Fin m, w k) / θ ∧
    ((∑ k : Fin m, w k) = 1 →
      (∑ k : Fin m, (w k) ^ 2) ≤ θ ∧ (∑ k : Fin m, (w k) ^ 2) / θ ^ 2 ≤ 1 / θ) ∧
    (∑ k : Fin m, w k) ^ 2 ≤ (m : ℝ) * (∑ k : Fin m, (w k) ^ 2) := by
  have hS2_le : ∑ k : Fin m, (w k) ^ 2 ≤ θ * ∑ k : Fin m, w k := by
    calc ∑ k : Fin m, (w k) ^ 2 = ∑ k : Fin m, w k * w k := by simp only [sq]
      _ ≤ ∑ k : Fin m, θ * w k :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hw_le k) (hw_nn k))
      _ = θ * ∑ k : Fin m, w k := (Finset.mul_sum _ _ _).symm
  have hdiv : (∑ k : Fin m, (w k) ^ 2) / θ ^ 2 ≤ (∑ k : Fin m, w k) / θ := by
    have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ
    rw [div_le_div_iff₀ hθ2_pos hθ]
    have hmul := mul_le_mul_of_nonneg_right hS2_le (le_of_lt hθ)
    linarith
  have hcs : (∑ k : Fin m, w k) ^ 2 ≤ (m : ℝ) * (∑ k : Fin m, (w k) ^ 2) := by
    have h := w13_cauchy_schwarz_fin (fun _ : Fin m => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  refine ⟨hS2_le, hdiv, fun h1 => ?_, hcs⟩
  rw [h1, mul_one] at hS2_le
  rw [h1] at hdiv
  exact ⟨hS2_le, hdiv⟩

/-- **Strict Monotonicity of `g'(t) / t = c_+(t) / √(1 - c_+(t)^2)` & `S₂`-Coupled Phase Sum**
    (Report 35, Theorem 1(3)):
    1. On `(0, 1)`, `t ↦ c_+(t) / √(1 - c_+(t) ^ 2)` is strictly positive and strictly increasing;
    2. For any envelope `g : ℝ → ℝ` with `g 0 = 0` and `t ↦ g(t) / t ^ 2` monotone on `(0, 1)`,
       every `w : Fin m → ℝ` (`0 ≤ w k ≤ θ`) and `r > 0` (`θ * r < 1`) satisfy
         `∑ k, g (w k * r) ≤ ((∑ k, (w k) ^ 2) / θ ^ 2) * g (θ * r)`. -/
theorem s2_arg_slope_strictMono :
    (∀ t : ℝ, 0 < t → t < 1 → 0 < cPlus t / Real.sqrt (1 - (cPlus t) ^ 2)) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < 1 →
      cPlus a / Real.sqrt (1 - (cPlus a) ^ 2) < cPlus b / Real.sqrt (1 - (cPlus b) ^ 2)) ∧
    (∀ {m : ℕ} (g : ℝ → ℝ) (w : Fin m → ℝ) {θ r : ℝ},
      0 < θ → 0 < r → θ * r < 1 →
      g 0 = 0 →
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → g a / a ^ 2 ≤ g b / b ^ 2) →
      (∀ k : Fin m, 0 ≤ w k) →
      (∀ k : Fin m, w k ≤ θ) →
      ∑ k : Fin m, g (w k * r) ≤ ((∑ k : Fin m, (w k) ^ 2) / θ ^ 2) * g (θ * r)) := by
  have hc_bounds : ∀ t : ℝ, 0 < t → t < 1 → 0 < cPlus t ∧ cPlus t < 1 := by
    intro t ht0 ht1
    obtain ⟨_, hlo, hhi, _⟩ := sharp_arg_cplus_quadratic ht0 ht1
    have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨lt_trans hinv_pos hlo, hhi⟩
  have hpos : ∀ t : ℝ, 0 < t → t < 1 → 0 < cPlus t / Real.sqrt (1 - (cPlus t) ^ 2) := by
    intro t ht0 ht1
    obtain ⟨hc0, hc1⟩ := hc_bounds t ht0 ht1
    exact div_pos hc0 (Real.sqrt_pos.mpr (by nlinarith))
  have hmono : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      cPlus a / Real.sqrt (1 - (cPlus a) ^ 2) < cPlus b / Real.sqrt (1 - (cPlus b) ^ 2) := by
    intro a b ha hab hb
    obtain ⟨hca0, hca1⟩ := hc_bounds a ha (lt_trans hab hb)
    obtain ⟨hcb0, hcb1⟩ := hc_bounds b (lt_trans ha hab) hb
    obtain ⟨_, _, _, hc_mono⟩ := sharp_arg_cplus_quadratic ha (lt_trans hab hb)
    have hc_lt : cPlus a < cPlus b := hc_mono a b (le_of_lt ha) hab
    have h1mb_pos : 0 < 1 - (cPlus b) ^ 2 := by nlinarith
    have hden_lt : Real.sqrt (1 - (cPlus b) ^ 2) < Real.sqrt (1 - (cPlus a) ^ 2) :=
      Real.sqrt_lt_sqrt (le_of_lt h1mb_pos) (by nlinarith)
    have hden_b_pos : 0 < Real.sqrt (1 - (cPlus b) ^ 2) := Real.sqrt_pos.mpr h1mb_pos
    have hden_a_pos : 0 < Real.sqrt (1 - (cPlus a) ^ 2) := lt_trans hden_b_pos hden_lt
    calc cPlus a / Real.sqrt (1 - (cPlus a) ^ 2)
        < cPlus b / Real.sqrt (1 - (cPlus a) ^ 2) := div_lt_div_of_pos_right hc_lt hden_a_pos
      _ < cPlus b / Real.sqrt (1 - (cPlus b) ^ 2) := div_lt_div_of_pos_left hcb0 hden_b_pos hden_lt
  refine ⟨hpos, hmono, ?_⟩
  intro m g w θ r hθ hr hθr hg0 hg_mono hw_nn hw_le
  have hθr_pos : 0 < θ * r := mul_pos hθ hr
  have hpt : ∀ k : Fin m, g (w k * r) ≤ ((w k) ^ 2 / θ ^ 2) * g (θ * r) := by
    intro k
    rcases eq_or_lt_of_le (hw_nn k) with hw0 | hw_pos
    · rw [← hw0, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, hg0]
    · have hwr_pos : 0 < w k * r := mul_pos hw_pos hr
      have hwr_le : w k * r ≤ θ * r := mul_le_mul_of_nonneg_right (hw_le k) (le_of_lt hr)
      have hratio := hg_mono (w k * r) (θ * r) hwr_pos hwr_le hθr
      have hmul := mul_le_mul_of_nonneg_left hratio (le_of_lt (sq_pos_of_pos hwr_pos))
      have hlhs : (w k * r) ^ 2 * (g (w k * r) / (w k * r) ^ 2) = g (w k * r) :=
        mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hwr_pos))
      have hrhs : (w k * r) ^ 2 * (g (θ * r) / (θ * r) ^ 2) =
          ((w k) ^ 2 / θ ^ 2) * g (θ * r) := by
        have hθ2_ne : θ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hθ)
        have hθr2_ne : (θ * r) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hθr_pos)
        apply mul_right_cancel₀ hθr2_ne
        calc (w k * r) ^ 2 * (g (θ * r) / (θ * r) ^ 2) * (θ * r) ^ 2
            = (w k * r) ^ 2 * ((g (θ * r) / (θ * r) ^ 2) * (θ * r) ^ 2) := by ring
          _ = (w k * r) ^ 2 * g (θ * r) := by rw [div_mul_cancel₀ _ hθr2_ne]
          _ = (((w k) ^ 2 / θ ^ 2) * θ ^ 2) * r ^ 2 * g (θ * r) := by
                rw [div_mul_cancel₀ _ hθ2_ne]; ring
          _ = ((w k) ^ 2 / θ ^ 2) * g (θ * r) * (θ * r) ^ 2 := by ring
      linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
  rw [← Finset.sum_mul, ← Finset.sum_div] at hsum
  exact hsum

/-! ### Part 3: Banded Two-Cluster GWS Outer-Weight Monotonicity & Headroom (`Theorems 2 & 3`) -/

/-- Effective finite-degree harmonic-mean floor `A_n = ((K + 1 + M) / (K + M)) * A_base`
    for `n = K + 1 + M` (Report 35, Theorem 3). -/
noncomputable def gwsAn (K M A_base : ℝ) : ℝ :=
  ((K + 1 + M) / (K + M)) * A_base

/-- Two-cluster GWS outer-weight radius `M * ρ_out(K, M, A) = K * ((c / A) * M) / (M * (1 - c / A) + K)`
    (Report 35, Theorem 3). -/
noncomputable def gwsMrhoOut (K M c A : ℝ) : ℝ :=
  K * ((c / A) * M) / (M * (1 - c / A) + K)

/-- **Banded Two-Cluster GWS Outer-Weight Monotonicity & Asymptotic Ceiling**
    (Report 35, Theorem 3):
    For `0 < K`, `0 < c < A_base`:
      1. For `0 < M`, `A_base < gwsAn K M A_base`, and `gwsAn K M₂ A_base < gwsAn K M₁ A_base`
         for `0 < M₁ < M₂`;
      2. For fixed `A > c` and `0 < M₁ < M₂`,
         `gwsMrhoOut K M₁ c A < gwsMrhoOut K M₂ c A < K * (c / A) / (1 - c / A)`;
      3. For fixed `M > 0` and `c < A₁ < A₂`, `gwsMrhoOut K M c A₂ < gwsMrhoOut K M c A₁`;
      4. Coupled finite-degree outer-weight monotonicity across bands: for `0 < M₁ < M₂`,
         `gwsMrhoOut K M₁ c (gwsAn K M₁ A_base) < gwsMrhoOut K M₂ c (gwsAn K M₂ A_base)`
         and `gwsMrhoOut K M₁ c (gwsAn K M₁ A_base) < K * (c / A_base) / (1 - c / A_base)`. -/
theorem banded_gws_outer_weight_mono_and_limit {K c A_base : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hA : c < A_base) :
    (∀ M : ℝ, 0 < M → A_base < gwsAn K M A_base) ∧
    (∀ M₁ M₂ : ℝ, 0 < M₁ → M₁ < M₂ → gwsAn K M₂ A_base < gwsAn K M₁ A_base) ∧
    (∀ A M₁ M₂ : ℝ, c < A → 0 < M₁ → M₁ < M₂ →
      gwsMrhoOut K M₁ c A < gwsMrhoOut K M₂ c A ∧
      gwsMrhoOut K M₂ c A < K * (c / A) / (1 - c / A)) ∧
    (∀ M A₁ A₂ : ℝ, 0 < M → c < A₁ → A₁ < A₂ →
      gwsMrhoOut K M c A₂ < gwsMrhoOut K M c A₁) ∧
    (∀ M₁ M₂ : ℝ, 0 < M₁ → M₁ < M₂ →
      gwsMrhoOut K M₁ c (gwsAn K M₁ A_base) < gwsMrhoOut K M₂ c (gwsAn K M₂ A_base) ∧
      gwsMrhoOut K M₁ c (gwsAn K M₁ A_base) < K * (c / A_base) / (1 - c / A_base)) := by
  have hA_pos : 0 < A_base := lt_trans hc hA
  have hAn_gt : ∀ M : ℝ, 0 < M → A_base < gwsAn K M A_base := by
    intro M hM
    unfold gwsAn
    have hgt1 : (1 : ℝ) < (K + 1 + M) / (K + M) := (one_lt_div (by linarith)).mpr (by linarith)
    have hmul := mul_lt_mul_of_pos_right hgt1 hA_pos
    linarith
  have hAn_anti : ∀ M₁ M₂ : ℝ, 0 < M₁ → M₁ < M₂ → gwsAn K M₂ A_base < gwsAn K M₁ A_base := by
    intro M₁ M₂ hM₁ hM
    unfold gwsAn
    have hfrac : (K + 1 + M₂) / (K + M₂) < (K + 1 + M₁) / (K + M₁) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact mul_lt_mul_of_pos_right hfrac hA_pos
  have hM_mono : ∀ A M₁ M₂ : ℝ, c < A → 0 < M₁ → M₁ < M₂ →
      gwsMrhoOut K M₁ c A < gwsMrhoOut K M₂ c A ∧
      gwsMrhoOut K M₂ c A < K * (c / A) / (1 - c / A) := by
    intro A M₁ M₂ hAc hM₁ hM
    have hA0 : 0 < A := lt_trans hc hAc
    have hq_pos : 0 < c / A := div_pos hc hA0
    have h1mq_pos : 0 < 1 - c / A := by
      have hlt1 : c / A < 1 := (div_lt_one hA0).mpr hAc
      linarith
    have hd1 : 0 < M₁ * (1 - c / A) + K := by nlinarith
    have hd2 : 0 < M₂ * (1 - c / A) + K := by nlinarith
    unfold gwsMrhoOut
    constructor
    · rw [div_lt_div_iff₀ hd1 hd2]
      have hdiff : K * ((c / A) * M₂) * (M₁ * (1 - c / A) + K) -
          K * ((c / A) * M₁) * (M₂ * (1 - c / A) + K) =
          K ^ 2 * (c / A) * (M₂ - M₁) := by ring
      have hpos : 0 < K ^ 2 * (c / A) * (M₂ - M₁) :=
        mul_pos (mul_pos (sq_pos_of_pos hK) hq_pos) (by linarith)
      linarith
    · rw [div_lt_div_iff₀ hd2 h1mq_pos]
      have hdiff : K * (c / A) * (M₂ * (1 - c / A) + K) -
          K * ((c / A) * M₂) * (1 - c / A) = K ^ 2 * (c / A) := by ring
      have hpos : 0 < K ^ 2 * (c / A) := mul_pos (sq_pos_of_pos hK) hq_pos
      linarith
  have hA_anti : ∀ M A₁ A₂ : ℝ, 0 < M → c < A₁ → A₁ < A₂ →
      gwsMrhoOut K M c A₂ < gwsMrhoOut K M c A₁ := by
    intro M A₁ A₂ hM hA₁ hA12
    have hA₁0 : 0 < A₁ := lt_trans hc hA₁
    have hA₂0 : 0 < A₂ := lt_trans hA₁0 hA12
    have hq_lt : c / A₂ < c / A₁ := div_lt_div_of_pos_left hc hA₁0 hA12
    have h1mq1_pos : 0 < 1 - c / A₁ := by
      have : c / A₁ < 1 := (div_lt_one hA₁0).mpr hA₁
      linarith
    have h1mq2_pos : 0 < 1 - c / A₂ := by linarith
    have hd1 : 0 < M * (1 - c / A₁) + K := by nlinarith
    have hd2 : 0 < M * (1 - c / A₂) + K := by nlinarith
    unfold gwsMrhoOut
    rw [div_lt_div_iff₀ hd2 hd1]
    have hdiff : K * ((c / A₁) * M) * (M * (1 - c / A₂) + K) -
        K * ((c / A₂) * M) * (M * (1 - c / A₁) + K) =
        K * M * (M + K) * (c / A₁ - c / A₂) := by ring
    have hpos : 0 < K * M * (M + K) * (c / A₁ - c / A₂) :=
      mul_pos (mul_pos (mul_pos hK hM) (by linarith)) (by linarith)
    linarith
  refine ⟨hAn_gt, hAn_anti, hM_mono, hA_anti, fun M₁ M₂ hM₁ hM => ?_⟩
  have hAn1_gt : c < gwsAn K M₁ A_base := lt_trans hA (hAn_gt M₁ hM₁)
  have hAn2_gt : c < gwsAn K M₂ A_base := lt_trans hA (hAn_gt M₂ (lt_trans hM₁ hM))
  have hstep1 := (hM_mono (gwsAn K M₁ A_base) M₁ M₂ hAn1_gt hM₁ hM).1
  have hstep2 := hA_anti M₂ (gwsAn K M₂ A_base) (gwsAn K M₁ A_base) (lt_trans hM₁ hM) hAn2_gt
    (hAn_anti M₁ M₂ hM₁ hM)
  have hceil1 := hA_anti M₁ A_base (gwsAn K M₁ A_base) hM₁ hA (hAn_gt M₁ hM₁)
  have hceil2 := (hM_mono A_base (M₁ / 2) M₁ hA (by linarith) (by linarith)).2
  exact ⟨lt_trans hstep1 hstep2, lt_trans hceil1 hceil2⟩

/-- **Wave-13 Global Conformal-Eikonal Headroom Certificates** (Report 35, Theorem 1):
    From `n * r_n / H ≥ 0.801479`:
      1. Case-1b disk radius `2.5 * A > 2.00369` (breaks `2 H` for the first time!);
      2. Global inner weight floor `1 - 0.40 / A > 0.5009 > 1 / 2` (crosses `50%`!);
      3. Near-Boundary Case-2 floor `A * 0.80 / 1.25 > 0.5129 > 2 / 5`;
      4. Critical-value ratio on `|ζ_k| ≤ H`: `0.40 / A < 0.4991 < 1 / 2`. -/
theorem wave13_global_eikonal_headroom_certs {A : ℝ} (hA : (801479 / 1000000 : ℝ) ≤ A) :
    (200369 / 100000 : ℝ) < (25 / 10 : ℝ) * A ∧
    (1 / 2 : ℝ) < (5009 / 10000 : ℝ) ∧
    (5009 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / A ∧
    (2 / 5 : ℝ) < (5129 / 10000 : ℝ) ∧
    (5129 / 10000 : ℝ) < A * (80 / 100 : ℝ) / (125 / 100 : ℝ) ∧
    (40 / 100 : ℝ) / A < (4991 / 10000 : ℝ) ∧
    (4991 / 10000 : ℝ) < (1 / 2 : ℝ) := by
  have hA0 : (0 : ℝ) < 801479 / 1000000 := by norm_num
  have hdiv_le : (40 / 100 : ℝ) / A ≤ (40 / 100 : ℝ) / (801479 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hA0 hA
  have hdiv_num : (40 / 100 : ℝ) / (801479 / 1000000 : ℝ) < (4991 / 10000 : ℝ) := by norm_num
  exact ⟨by linarith, by norm_num, by linarith, by norm_num, by linarith,
    lt_of_le_of_lt hdiv_le hdiv_num, by norm_num⟩

/-- **Wave-13 Wall-B & Zero-Mean Weight Floors & Forced `|K_in| ≥ 7` Bootstrap**
    (Report 35, Theorems 1–3):
    1. On Wall B (`A ≥ 1.618533`), `0.7528 < 1 - 0.40 / A`;
    2. At `λ = 0` (`A ≥ 2.268893`), `0.8236 < 1 - 0.40 / A`;
    3. Combining `σ ≥ 3.71` (`θ < 1 / 4.71`) with `A ≥ 1.618533` gives
       `3.54 < (1 + σ) * (1 - 0.40 / A)`, forcing `4 ≤ k` and, with `k ∉ {4, 5, 6}`, `7 ≤ k`. -/
theorem wave13_wallB_and_zero_mean_certs {A_B A_0 σ : ℝ}
    (hAB : (1618533 / 1000000 : ℝ) ≤ A_B)
    (hA0 : (2268893 / 1000000 : ℝ) ≤ A_0)
    (hσ : (371 / 100 : ℝ) ≤ σ) :
    (7528 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / A_B ∧
    (8236 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / A_0 ∧
    (354 / 100 : ℝ) < (1 + σ) * (1 - (40 / 100 : ℝ) / A_B) ∧
    (∀ k : ℕ, (1 + σ) * (1 - (40 / 100 : ℝ) / A_B) < (k : ℝ) →
      k ≠ 4 → k ≠ 5 → k ≠ 6 → 7 ≤ k) := by
  have hdivB : (40 / 100 : ℝ) / A_B ≤ (40 / 100 : ℝ) / (1618533 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAB
  have hdiv0 : (40 / 100 : ℝ) / A_0 ≤ (40 / 100 : ℝ) / (2268893 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA0
  have hSB : (7528 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / A_B := by
    have hnum : (7528 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / (1618533 / 1000000 : ℝ) := by norm_num
    linarith
  have hS0 : (8236 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / A_0 := by
    have hnum : (8236 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / (2268893 / 1000000 : ℝ) := by norm_num
    linarith
  have hprod : (354 / 100 : ℝ) < (1 + σ) * (1 - (40 / 100 : ℝ) / A_B) := by
    have h1 : (1 + (371 / 100 : ℝ)) * (7528 / 10000 : ℝ) ≤
        (1 + σ) * (1 - (40 / 100 : ℝ) / A_B) :=
      mul_le_mul (by linarith) (le_of_lt hSB) (by norm_num) (by linarith)
    have h2 : (354 / 100 : ℝ) < (1 + (371 / 100 : ℝ)) * (7528 / 10000 : ℝ) := by norm_num
    linarith
  refine ⟨hSB, hS0, hprod, fun k hk h4 h5 h6 => ?_⟩
  have hk3 : (3 : ℝ) < (k : ℝ) := by linarith
  have hk_nat : 3 < k := by exact_mod_cast hk3
  omega

/-- **Shrunk Wall-B Cutoff `λ ≥ 0.248` & Wall-A `α_in` Headroom Certificates**
    (Report 35, Theorem 2(2)):
    1. On `[0.248, 1]`, `α_in ≤ 0`, `0.400230 ≤ lamF`, `(1 - α_in) * lamF < M` implies `2 / 5 < M`;
    2. On `[0.35, 1]`, `0.484401 ≤ lamF₁` implies `0.1742 < 1 - 0.40 / lamF₁` and
       `α_in ≤ 0.1742 → 2 / 5 < (1 - α_in) * lamF₁`;
    3. On `[0.50, 1]`, `0.584230 ≤ lamF₂` implies `0.3153 < 1 - 0.40 / lamF₂` and
       `α_in ≤ 0.3153 → 2 / 5 < (1 - α_in) * lamF₂`;
    4. On `[0.75, 1]`, `0.681642 ≤ lamF₃` implies `0.4131 < 1 - 0.40 / lamF₃` and
       `α_in ≤ 0.4131 → 2 / 5 < (1 - α_in) * lamF₃`. -/
theorem wave13_wallA_alpha_headroom_certs {α_in lamF M lamF₁ lamF₂ lamF₃ : ℝ}
    (hα : α_in ≤ 0) (hlamF : (400230 / 1000000 : ℝ) ≤ lamF)
    (hM : (1 - α_in) * lamF < M)
    (h1 : (484401 / 1000000 : ℝ) ≤ lamF₁)
    (h2 : (584230 / 1000000 : ℝ) ≤ lamF₂)
    (h3 : (681642 / 1000000 : ℝ) ≤ lamF₃) :
    ((400230 / 1000000 : ℝ) < M ∧ (2 / 5 : ℝ) < M) ∧
    ((1742 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / lamF₁ ∧
      ∀ α : ℝ, α ≤ (1742 / 10000 : ℝ) → (2 / 5 : ℝ) < (1 - α) * lamF₁) ∧
    ((3153 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / lamF₂ ∧
      ∀ α : ℝ, α ≤ (3153 / 10000 : ℝ) → (2 / 5 : ℝ) < (1 - α) * lamF₂) ∧
    ((4131 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / lamF₃ ∧
      ∀ α : ℝ, α ≤ (4131 / 10000 : ℝ) → (2 / 5 : ℝ) < (1 - α) * lamF₃) := by
  have hM0 : (400230 / 1000000 : ℝ) < M := by
    have hmul : (1 : ℝ) * lamF ≤ (1 - α_in) * lamF :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hd1 : (40 / 100 : ℝ) / lamF₁ ≤ (40 / 100 : ℝ) / (484401 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have hd2 : (40 / 100 : ℝ) / lamF₂ ≤ (40 / 100 : ℝ) / (584230 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have hd3 : (40 / 100 : ℝ) / lamF₃ ≤ (40 / 100 : ℝ) / (681642 / 1000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  have hn1 : (1742 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / (484401 / 1000000 : ℝ) := by norm_num
  have hn2 : (3153 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / (584230 / 1000000 : ℝ) := by norm_num
  have hn3 : (4131 / 10000 : ℝ) < 1 - (40 / 100 : ℝ) / (681642 / 1000000 : ℝ) := by norm_num
  refine ⟨⟨hM0, by linarith⟩, ⟨by linarith, fun α hα1 => ?_⟩,
    ⟨by linarith, fun α hα2 => ?_⟩, ⟨by linarith, fun α hα3 => ?_⟩⟩
  · have hmul : (1 - (1742 / 10000 : ℝ)) * (484401 / 1000000 : ℝ) ≤ (1 - α) * lamF₁ :=
      mul_le_mul (by linarith) h1 (by norm_num) (by linarith)
    have hgt : (2 / 5 : ℝ) < (1 - (1742 / 10000 : ℝ)) * (484401 / 1000000 : ℝ) := by norm_num
    linarith
  · have hmul : (1 - (3153 / 10000 : ℝ)) * (584230 / 1000000 : ℝ) ≤ (1 - α) * lamF₂ :=
      mul_le_mul (by linarith) h2 (by norm_num) (by linarith)
    have hgt : (2 / 5 : ℝ) < (1 - (3153 / 10000 : ℝ)) * (584230 / 1000000 : ℝ) := by norm_num
    linarith
  · have hmul : (1 - (4131 / 10000 : ℝ)) * (681642 / 1000000 : ℝ) ≤ (1 - α) * lamF₃ :=
      mul_le_mul (by linarith) h3 (by norm_num) (by linarith)
    have hgt : (2 / 5 : ℝ) < (1 - (4131 / 10000 : ℝ)) * (681642 / 1000000 : ℝ) := by norm_num
    linarith

/-- **Upgraded `λ`-Restricted `θ`-Exclusion Certificate for All `n ≥ 10`** (Report 35, Theorem 2(1)):
    From `Φ_{M₂}(3.71; λ ≤ 0.27) ≥ 0.04100` and `Φ_{M₂}(3.85; λ = 0) ≥ 0.04100`,
    every `n ≥ 10` and `P₀ ≥ 0.04100` satisfy `0.41 ≤ n * P₀` and `2 / 5 < n * P₀`. -/
theorem wave13_lambda_restricted_theta_exclusion_certs {n : ℕ} (hn : 10 ≤ n) {P₀ : ℝ}
    (hP₀ : (4100 / 100000 : ℝ) ≤ P₀) :
    (41 / 100 : ℝ) ≤ (n : ℝ) * P₀ ∧ (2 / 5 : ℝ) < (n : ℝ) * P₀ := by
  have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : (10 : ℝ) * (4100 / 100000 : ℝ) ≤ (n : ℝ) * P₀ :=
    mul_le_mul hn_r hP₀ (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Banded All-`n` (`n ≥ 10`) `|K_in| ∈ {4, 5, 6}` Multi-Component Closure Certificates**
    (Report 35, Theorem 3(1)–(3)):
    1. `|K_in| = 4` global (`1.2017 ≤ M₄`): beats Full Dual Smale (`1 < M₄`) and `2 / 5 < M₄`;
    2. `|K_in| = 5` on `λ ≤ 0.60` (`1.1009 ≤ M₅`): beats Full Dual Smale (`1 < M₅`) and `2 / 5 < M₅`;
    3. `|K_in| = 6` on Wall B `λ ≤ 0.248` (`0.6502 ≤ M₆`): beats Goel (`2 / 5 < M₆` and `1.62 < M₆ / (2/5)`). -/
theorem wave13_banded_all_n_kin_closures_certs {M₄ M₅ M₆ : ℝ}
    (h4 : (12017 / 10000 : ℝ) ≤ M₄)
    (h5 : (11009 / 10000 : ℝ) ≤ M₅)
    (h6 : (6502 / 10000 : ℝ) ≤ M₆) :
    ((1 : ℝ) < M₄ ∧ (2 / 5 : ℝ) < M₄) ∧
    ((1 : ℝ) < M₅ ∧ (2 / 5 : ℝ) < M₅) ∧
    ((2 / 5 : ℝ) < M₆ ∧ (162 / 100 : ℝ) < M₆ / (2 / 5 : ℝ)) := by
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Degree `n = 10` Compression Certificates** (Report 35, Theorem 3(4)):
    1. Globally for `k ∈ {5, 6}` (`1.3364 ≤ M₁₀` or `0.7734 ≤ M₁₀`): `0.7734 ≤ M₁₀` and `2 / 5 < M₁₀`;
    2. On `λ ≤ 0.60` for `k = 7` (`0.4101 ≤ M₁₀'`): `2 / 5 < M₁₀'`. -/
theorem wave13_n10_compression_cert {M₁₀ M₁₀' : ℝ}
    (hglob : (13364 / 10000 : ℝ) ≤ M₁₀ ∨ (7734 / 10000 : ℝ) ≤ M₁₀)
    (hk7 : (4101 / 10000 : ℝ) ≤ M₁₀') :
    ((7734 / 10000 : ℝ) ≤ M₁₀ ∧ (2 / 5 : ℝ) < M₁₀) ∧
    (2 / 5 : ℝ) < M₁₀' := by
  refine ⟨?_, by linarith⟩
  rcases hglob with h | h <;> exact ⟨by linarith, by linarith⟩

/-! ### Part 4: Gronwall–Fekete–Szegő Cumulant Ceiling & Degree-2 Vieta–Blaschke Core (`Theorem 4 & Bonus`) -/

/-- **Exact Polynomial-Inversion & Gronwall–Fekete–Szegő Algebraic Identity**
    (Report 35, Bonus Proposition):
    For `P(z) = z + a₂ z ^ 2 + a₃ z ^ 3 + …` with `a₂ = -(1/2) c₁`, `a₃ = (1/6) (c₁ ^ 2 - s₂)`,
    and normalized inverse `f(u) = P₀⁻¹(r u) / r = u + b₂ u ^ 2 + b₃ u ^ 3 + …` with
    `b₂ = -a₂ r`, `b₃ = (2 a₂ ^ 2 - a₃) r ^ 2`:
      1. Exact cubic inversion check: `a₂ r + b₂ = 0` and `b₃ + 2 a₂ r b₂ + a₃ r ^ 2 = 0`;
      2. Exact Gronwall coefficient identity:
           `b₂ ^ 2 - b₃ = -(1 / 6) * ((1 / 2) * c₁ ^ 2 + s₂) * r ^ 2`. -/
theorem gronwall_fekete_szego_inversion_identity (c₁ s₂ : ℂ) (r : ℝ) :
    let a₂ : ℂ := -(1 / 2 : ℂ) * c₁
    let a₃ : ℂ := (1 / 6 : ℂ) * (c₁ ^ 2 - s₂)
    let b₂ : ℂ := -a₂ * (r : ℂ)
    let b₃ : ℂ := (2 * a₂ ^ 2 - a₃) * (r : ℂ) ^ 2
    a₂ * (r : ℂ) + b₂ = 0 ∧
    b₃ + 2 * a₂ * (r : ℂ) * b₂ + a₃ * (r : ℂ) ^ 2 = 0 ∧
    b₂ ^ 2 - b₃ = -(1 / 6 : ℂ) * ((1 / 2 : ℂ) * c₁ ^ 2 + s₂) * (r : ℂ) ^ 2 := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- **3-Line Gronwall–Fekete–Szegő Cumulant Ceiling** (Report 35, Bonus Proposition):
    For any `c₁, s₂ : ℂ` and `r ≥ 0`, with `a₂ = -(1/2) c₁`, `a₃ = (1/6) (c₁ ^ 2 - s₂)`,
    `b₂ = -a₂ r`, `b₃ = (2 a₂ ^ 2 - a₃) r ^ 2`:
    if `‖b₂ ^ 2 - b₃‖ ≤ 1`, then `‖(1 / 2 : ℂ) * c₁ ^ 2 + s₂‖ * r ^ 2 ≤ 6`,
    and at `c₁ = 0` (`λ = 0`), `‖s₂‖ * r ^ 2 ≤ 6`. -/
theorem gronwall_fekete_szego_cumulant_ceiling {c₁ s₂ : ℂ} {r : ℝ} (_hr : 0 ≤ r)
    (hgronwall :
      let a₂ : ℂ := -(1 / 2 : ℂ) * c₁
      let a₃ : ℂ := (1 / 6 : ℂ) * (c₁ ^ 2 - s₂)
      let b₂ : ℂ := -a₂ * (r : ℂ)
      let b₃ : ℂ := (2 * a₂ ^ 2 - a₃) * (r : ℂ) ^ 2
      ‖b₂ ^ 2 - b₃‖ ≤ 1) :
    ‖(1 / 2 : ℂ) * c₁ ^ 2 + s₂‖ * r ^ 2 ≤ 6 ∧
    (c₁ = 0 → ‖s₂‖ * r ^ 2 ≤ 6) := by
  dsimp only at hgronwall
  have hid := (gronwall_fekete_szego_inversion_identity c₁ s₂ r).2.2
  rw [hid] at hgronwall
  have hnorm_r : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hnorm_c : ‖-(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by
    rw [norm_neg]
    norm_num
  rw [norm_mul, norm_mul, norm_pow, hnorm_c, hnorm_r] at hgronwall
  have hmain : ‖(1 / 2 : ℂ) * c₁ ^ 2 + s₂‖ * r ^ 2 ≤ 6 := by linarith
  refine ⟨hmain, fun hc0 => ?_⟩
  rw [hc0] at hmain
  simpa using hmain

/-- **Exact Degree-2 Blaschke Poisson Kernel Identity & Positivity on `∂𝔻`**
    (Report 35, Theorem 4(2)):
    For `β : ℝ` with `|β| < 1` and every `u : ℂ` with `‖u‖ = 1` (in particular `u = exp (i θ)`):
      1. `0 < (1 - |β|) ^ 2 ≤ ‖1 - β * u ^ 2‖ ^ 2` and `0 < (1 - β ^ 2) / ‖1 - β * u ^ 2‖ ^ 2`;
      2. Letting `B(u) = (u ^ 2 - β) / (1 - β * u ^ 2)` and `B'(u) = 2 * u * (1 - β ^ 2) / (1 - β * u ^ 2) ^ 2`,
         both `B(u) ≠ 0` and `1 - β * u ^ 2 ≠ 0`, and
           `u * B'(u) / (2 * B(u)) = (((1 - β ^ 2) / ‖1 - β * u ^ 2‖ ^ 2 : ℝ) : ℂ)`. -/
theorem deg2_blaschke_poisson_kernel_pos {β : ℝ} (hβ : |β| < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    let den : ℂ := 1 - (β : ℂ) * u ^ 2
    let B : ℂ := (u ^ 2 - (β : ℂ)) / den
    let B' : ℂ := 2 * u * ((1 - β ^ 2 : ℝ) : ℂ) / den ^ 2
    0 < (1 - |β|) ^ 2 ∧
    (1 - |β|) ^ 2 ≤ ‖den‖ ^ 2 ∧
    0 < (1 - β ^ 2) / ‖den‖ ^ 2 ∧
    den ≠ 0 ∧
    B ≠ 0 ∧
    u * B' / (2 * B) = (((1 - β ^ 2) / ‖den‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  set den : ℂ := 1 - (β : ℂ) * u ^ 2
  set B : ℂ := (u ^ 2 - (β : ℂ)) / den
  set B' : ℂ := 2 * u * ((1 - β ^ 2 : ℝ) : ℂ) / den ^ 2
  have hβ2_lt1 : β ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg β]
  have h1mβ2_pos : 0 < 1 - β ^ 2 := by linarith
  have h1mabs_pos : 0 < 1 - |β| := by linarith
  have hu2_norm : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hβu2_norm : ‖(β : ℂ) * u ^ 2‖ = |β| := by
    have hnorm_β : ‖(β : ℂ)‖ = |β| := by
      have hsq : ‖(β : ℂ)‖ ^ 2 = |β| ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
        simp [sq]
      nlinarith [norm_nonneg (β : ℂ), abs_nonneg β]
    rw [norm_mul, hnorm_β, hu2_norm, mul_one]
  have hden_ge : 1 - |β| ≤ ‖den‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((β : ℂ) * u ^ 2)
    rw [norm_one, hβu2_norm] at htri
    exact htri
  have hden_sq_ge : (1 - |β|) ^ 2 ≤ ‖den‖ ^ 2 :=
    pow_le_pow_left₀ (le_of_lt h1mabs_pos) hden_ge 2
  have hden_sq_pos : 0 < ‖den‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h1mabs_pos) hden_sq_ge
  have hden_ne : den ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden_ge
    linarith
  have hu2mβ_ne : u ^ 2 - (β : ℂ) ≠ 0 := by
    intro h
    have heq : u ^ 2 = (β : ℂ) := sub_eq_zero.mp h
    have hnorm_eq := congrArg norm heq
    have hnorm_β : ‖(β : ℂ)‖ = |β| := by
      have hsq : ‖(β : ℂ)‖ ^ 2 = |β| ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
        simp [sq]
      nlinarith [norm_nonneg (β : ℂ), abs_nonneg β]
    rw [hu2_norm, hnorm_β] at hnorm_eq
    linarith
  have hB_ne : B ≠ 0 := div_ne_zero hu2mβ_ne hden_ne
  have hu_mul_conj : u * starRingEnd ℂ u = 1 := by
    have hsq : u.re * u.re + u.im * u.im = 1 := by
      have h1 : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
      rwa [Complex.normSq_apply] at h1
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
      linarith
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
      ring
  have hu2_mul_conj : u ^ 2 * starRingEnd ℂ (u ^ 2) = 1 := by
    rw [map_pow]
    calc u ^ 2 * (starRingEnd ℂ u) ^ 2 = (u * starRingEnd ℂ u) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hu_mul_conj]
      _ = 1 := one_pow 2
  have hden_mul_conj : den * starRingEnd ℂ den = ((‖den‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : den.re * den.re + den.im * den.im = ‖den‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      linarith
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hconj_den : starRingEnd ℂ den = (u ^ 2 - (β : ℂ)) * starRingEnd ℂ (u ^ 2) := by
    dsimp only [den]
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
    calc (1 : ℂ) - (β : ℂ) * starRingEnd ℂ (u ^ 2)
        = u ^ 2 * starRingEnd ℂ (u ^ 2) - (β : ℂ) * starRingEnd ℂ (u ^ 2) := by rw [hu2_mul_conj]
      _ = (u ^ 2 - (β : ℂ)) * starRingEnd ℂ (u ^ 2) := by ring
  have hprod_eq : den * (u ^ 2 - (β : ℂ)) * starRingEnd ℂ (u ^ 2) = ((‖den‖ ^ 2 : ℝ) : ℂ) := by
    calc den * (u ^ 2 - (β : ℂ)) * starRingEnd ℂ (u ^ 2)
        = den * ((u ^ 2 - (β : ℂ)) * starRingEnd ℂ (u ^ 2)) := by ring
      _ = den * starRingEnd ℂ den := by rw [hconj_den]
      _ = ((‖den‖ ^ 2 : ℝ) : ℂ) := hden_mul_conj
  have h2B_ne : (2 : ℂ) * B ≠ 0 := mul_ne_zero (by norm_num) hB_ne
  have hden_sq_c_ne : ((‖den‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_sq_pos)
  have hid : u * B' / (2 * B) = (((1 - β ^ 2) / ‖den‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    apply mul_right_cancel₀ (mul_ne_zero h2B_ne hden_sq_c_ne)
    have hlhs : (u * B' / (2 * B)) * (2 * B * ((‖den‖ ^ 2 : ℝ) : ℂ)) =
        u * B' * ((‖den‖ ^ 2 : ℝ) : ℂ) := by
      calc (u * B' / (2 * B)) * (2 * B * ((‖den‖ ^ 2 : ℝ) : ℂ))
          = ((u * B' / (2 * B)) * (2 * B)) * ((‖den‖ ^ 2 : ℝ) : ℂ) := by ring
        _ = u * B' * ((‖den‖ ^ 2 : ℝ) : ℂ) := by rw [div_mul_cancel₀ _ h2B_ne]
    have hrhs : (((1 - β ^ 2 : ℝ) : ℂ) / ((‖den‖ ^ 2 : ℝ) : ℂ)) *
          (2 * B * ((‖den‖ ^ 2 : ℝ) : ℂ)) =
        ((1 - β ^ 2 : ℝ) : ℂ) * (2 * B) := by
      calc (((1 - β ^ 2 : ℝ) : ℂ) / ((‖den‖ ^ 2 : ℝ) : ℂ)) * (2 * B * ((‖den‖ ^ 2 : ℝ) : ℂ))
          = ((((1 - β ^ 2 : ℝ) : ℂ) / ((‖den‖ ^ 2 : ℝ) : ℂ)) * ((‖den‖ ^ 2 : ℝ) : ℂ)) *
              (2 * B) := by ring
        _ = ((1 - β ^ 2 : ℝ) : ℂ) * (2 * B) := by rw [div_mul_cancel₀ _ hden_sq_c_ne]
    rw [hlhs, hrhs]
    apply mul_right_cancel₀ (pow_ne_zero 2 hden_ne)
    dsimp only [B, B']
    have hc1 : (2 * u * ((1 - β ^ 2 : ℝ) : ℂ) / den ^ 2) * den ^ 2 =
        2 * u * ((1 - β ^ 2 : ℝ) : ℂ) := div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)
    have hc2 : ((u ^ 2 - (β : ℂ)) / den) * den = u ^ 2 - (β : ℂ) := div_mul_cancel₀ _ hden_ne
    calc u * (2 * u * ((1 - β ^ 2 : ℝ) : ℂ) / den ^ 2) * ((‖den‖ ^ 2 : ℝ) : ℂ) * den ^ 2
        = u * ((2 * u * ((1 - β ^ 2 : ℝ) : ℂ) / den ^ 2) * den ^ 2) * ((‖den‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = 2 * ((1 - β ^ 2 : ℝ) : ℂ) * u ^ 2 * ((‖den‖ ^ 2 : ℝ) : ℂ) := by rw [hc1]; ring
      _ = 2 * ((1 - β ^ 2 : ℝ) : ℂ) * u ^ 2 *
            (den * (u ^ 2 - (β : ℂ)) * starRingEnd ℂ (u ^ 2)) := by rw [hprod_eq]
      _ = 2 * ((1 - β ^ 2 : ℝ) : ℂ) * (u ^ 2 * starRingEnd ℂ (u ^ 2)) *
            (den * (u ^ 2 - (β : ℂ))) := by ring
      _ = 2 * ((1 - β ^ 2 : ℝ) : ℂ) * 1 * (den * (u ^ 2 - (β : ℂ))) := by rw [hu2_mul_conj]
      _ = 2 * ((1 - β ^ 2 : ℝ) : ℂ) * (((u ^ 2 - (β : ℂ)) / den) * den) * den := by
            rw [hc2]; ring
      _ = ((1 - β ^ 2 : ℝ) : ℂ) * (2 * ((u ^ 2 - (β : ℂ)) / den)) * den ^ 2 := by ring
  exact ⟨sq_pos_of_pos h1mabs_pos, hden_sq_ge, div_pos h1mβ2_pos hden_sq_pos, hden_ne, hB_ne, hid⟩

/-- **Exact Degree-2 Blaschke Dirichlet-Norm (`Ḣ^{1/2}`) Identity** (Report 35, Theorem 4(2)):
    For `0 ≤ β < 1`:
      1. Exact summand identity: for every `k ≥ 1`,
         `2 * k * (β ^ k / k) ^ 2 = 2 * ((β ^ 2) ^ k / k)`;
      2. Exact infinite-series identity (`HasSum` and `tsum`):
         `HasSum (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2)
            (2 * Real.log (1 / (1 - β ^ 2)))`
         and
         `∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2 =
            2 * Real.log (1 / (1 - β ^ 2))`. -/
theorem deg2_blaschke_dirichlet_norm_identity {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) * (β ^ k / (k : ℝ)) ^ 2 = 2 * ((β ^ 2) ^ k / (k : ℝ))) ∧
    HasSum (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2)
      (2 * Real.log (1 / (1 - β ^ 2))) ∧
    ∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2 =
      2 * Real.log (1 / (1 - β ^ 2)) := by
  have hterm : ∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) * (β ^ k / (k : ℝ)) ^ 2 = 2 * ((β ^ 2) ^ k / (k : ℝ)) := by
    intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (β ^ k) ^ 2 = (β ^ 2) ^ k := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [div_pow, hpow]
    apply mul_right_cancel₀ (pow_ne_zero 2 hk_ne)
    have hc1 : ((β ^ 2) ^ k / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = (β ^ 2) ^ k :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hk_ne)
    have hc2 : ((β ^ 2) ^ k / (k : ℝ)) * (k : ℝ) = (β ^ 2) ^ k := div_mul_cancel₀ _ hk_ne
    calc 2 * (k : ℝ) * ((β ^ 2) ^ k / (k : ℝ) ^ 2) * (k : ℝ) ^ 2
        = 2 * (k : ℝ) * (((β ^ 2) ^ k / (k : ℝ) ^ 2) * (k : ℝ) ^ 2) := by ring
      _ = 2 * (k : ℝ) * (β ^ 2) ^ k := by rw [hc1]
      _ = 2 * (((β ^ 2) ^ k / (k : ℝ)) * (k : ℝ)) * (k : ℝ) := by rw [hc2]; ring
      _ = 2 * ((β ^ 2) ^ k / (k : ℝ)) * (k : ℝ) ^ 2 := by ring
  set x : ℝ := β ^ 2
  have hx0 : 0 ≤ x := sq_nonneg β
  have hx1 : x < 1 := by dsimp only [x]; nlinarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hlog_eq : Real.log (1 / (1 - x)) = -Real.log (1 - x) := by
    rw [Real.log_div one_ne_zero (ne_of_gt h1mx_pos), Real.log_one, zero_sub]
  -- Exact FTC remainder for partial sums `S N = ∑_{k < N} x^{k+1}/(k+1)`.
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hrem_bounds : ∀ N : ℕ,
      -Real.log (1 - x) - x * x ^ N / (1 - x) ≤ S N ∧ S N ≤ -Real.log (1 - x) := by
    intro N
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt
          (fun s : ℝ => -Real.log (1 - s) -
            ∑ k ∈ Finset.range N, s ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
          (t ^ N / (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx0] at ht
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) ((1 - t)⁻¹) t :=
        (((Real.hasDerivAt_log (ne_of_gt h1mt_pos)).comp t hlin).neg).congr_deriv (by ring)
      have hsum := w13_hasDerivAt_log_partial t N
      refine (hlog.sub hsum).congr_deriv ?_
      apply mul_right_cancel₀ (ne_of_gt h1mt_pos)
      have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ (ne_of_gt h1mt_pos)
      have hc2 : (t ^ N / (1 - t)) * (1 - t) = t ^ N := div_mul_cancel₀ _ (ne_of_gt h1mt_pos)
      have hgeom := w13_geom_sum_mul t N
      calc ((1 - t)⁻¹ - ∑ k ∈ Finset.range N, t ^ k) * (1 - t)
          = (1 - t)⁻¹ * (1 - t) - (1 - t) * (∑ k ∈ Finset.range N, t ^ k) := by ring
        _ = 1 - (1 - t ^ N) := by rw [hc1, hgeom]
        _ = t ^ N := by ring
        _ = (t ^ N / (1 - t)) * (1 - t) := hc2.symm
    have hc : ContinuousOn (fun t : ℝ => t ^ N / (1 - t)) (Set.uIcc (0 : ℝ) x) := by
      have hnum : ContinuousOn (fun t : ℝ => t ^ N) (Set.uIcc (0 : ℝ) x) :=
        (continuous_id.pow N).continuousOn
      have hden : ContinuousOn (fun t : ℝ => 1 - t) (Set.uIcc (0 : ℝ) x) :=
        (continuous_const.sub continuous_id).continuousOn
      refine hnum.div hden (fun t ht => ?_)
      rw [Set.uIcc_of_le hx0] at ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      exact ne_of_gt hpos
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have h0 : -Real.log (1 - (0 : ℝ)) -
        ∑ k ∈ Finset.range N, (0 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) = 0 := by
      simp [Real.log_one, zero_pow (Nat.succ_ne_zero _)]
    rw [h0, sub_zero] at hftc
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ N / (1 - t) := by
      refine intervalIntegral.integral_nonneg hx0 ?_
      intro t ht
      exact div_nonneg (pow_nonneg ht.1 N) (by linarith [ht.2])
    have hub : ∫ t in (0 : ℝ)..x, t ^ N / (1 - t) ≤ x * (x ^ N / (1 - x)) := by
      have hmono : ∫ t in (0 : ℝ)..x, t ^ N / (1 - t) ≤
          ∫ _t in (0 : ℝ)..x, (x ^ N / (1 - x)) := by
        refine intervalIntegral.integral_mono_on hx0 hc.intervalIntegrable
          (continuous_const.intervalIntegrable 0 x) ?_
        intro t ht
        have hnum : t ^ N ≤ x ^ N := pow_le_pow_left₀ ht.1 ht.2 N
        have hden : 1 - x ≤ 1 - t := by linarith [ht.2]
        calc t ^ N / (1 - t) ≤ x ^ N / (1 - t) :=
              div_le_div_of_nonneg_right hnum (by linarith [ht.2])
          _ ≤ x ^ N / (1 - x) :=
              div_le_div_of_nonneg_left (pow_nonneg hx0 N) h1mx_pos hden
      rw [w13_const_integral 0 x (x ^ N / (1 - x)), sub_zero] at hmono
      exact hmono
    have hmul_eq : x * (x ^ N / (1 - x)) = x * x ^ N / (1 - x) := by ring
    dsimp only [S]
    exact ⟨by linarith, by linarith⟩
  have hS_tendsto : Tendsto S atTop (nhds (-Real.log (1 - x))) := by
    have hpow0 : Tendsto (fun N : ℕ => x ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
    have herr0 : Tendsto (fun N : ℕ => x * x ^ N / (1 - x)) atTop (nhds 0) := by
      have h1 := (hpow0.const_mul x).div_const (1 - x)
      simpa using h1
    have hlo : Tendsto (fun N : ℕ => -Real.log (1 - x) - x * x ^ N / (1 - x))
        atTop (nhds (-Real.log (1 - x))) := by
      have h1 : Tendsto (fun N : ℕ => -Real.log (1 - x) - x * x ^ N / (1 - x))
          atTop (nhds (-Real.log (1 - x) - 0)) := tendsto_const_nhds.sub herr0
      simpa using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun N => (hrem_bounds N).1) (fun N => (hrem_bounds N).2)
  have hhasSum_x : HasSum (fun k : ℕ => x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (Real.log (1 / (1 - x))) := by
    rw [hlog_eq, hasSum_iff_tendsto_nat_of_nonneg]
    · exact hS_tendsto
    · intro k
      exact div_nonneg (pow_nonneg hx0 (k + 1)) (Nat.cast_nonneg (k + 1))
  have hhasSum_2 : HasSum (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2)
      (2 * Real.log (1 / (1 - β ^ 2))) := by
    have hmul2 := hhasSum_x.mul_left 2
    have hfun_eq :
        (fun k : ℕ => 2 * (x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
        (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ^ 2) := by
      ext k
      exact (hterm (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).symm
    rw [hfun_eq] at hmul2
    exact hmul2
  exact ⟨hterm, hhasSum_2, hhasSum_2.tsum_eq⟩

/-- **Sharp Degree-2 Vieta–Blaschke Centroid-Displacement Area Bound** (Report 35, Theorem 4(2)):
    Moving `-h_j(0) = -w_k` to the LHS doubles `w_k → 2 w_k` and dividing by `2` yields:
    for `area ≥ 0`, `0 ≤ β < 1`, if
      `‖w_k - (r₁_inv + r₂_inv) + w_k‖ ≤ √(area / π) * √(2 * log (1 / (1 - β ^ 2)))`,
    then
      `‖w_k - (1 / 2) * (r₁_inv + r₂_inv)‖ ≤ √((area / (2 * π)) * log (1 / (1 - β ^ 2)))`. -/
theorem deg2_vieta_blaschke_area_bound {w_k r₁_inv r₂_inv : ℂ} {area β : ℝ}
    (harea : 0 ≤ area) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcs : ‖w_k - (r₁_inv + r₂_inv) + w_k‖ ≤
      Real.sqrt (area / Real.pi) * Real.sqrt (2 * Real.log (1 / (1 - β ^ 2)))) :
    ‖w_k - (1 / 2 : ℂ) * (r₁_inv + r₂_inv)‖ ≤
      Real.sqrt (area / (2 * Real.pi) * Real.log (1 / (1 - β ^ 2))) := by
  have hlhs_eq : w_k - (r₁_inv + r₂_inv) + w_k = (2 : ℂ) * (w_k - (1 / 2 : ℂ) * (r₁_inv + r₂_inv)) := by
    ring
  rw [hlhs_eq, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hcs
  have h1mβ2_pos : 0 < 1 - β ^ 2 := by nlinarith
  have h1mβ2_le1 : 1 - β ^ 2 ≤ 1 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (1 / (1 - β ^ 2)) := by
    have hge1 : (1 : ℝ) ≤ 1 / (1 - β ^ 2) := (one_le_div h1mβ2_pos).mpr h1mβ2_le1
    exact Real.log_nonneg hge1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrhs_eq :
      Real.sqrt (area / Real.pi) * Real.sqrt (2 * Real.log (1 / (1 - β ^ 2))) =
        2 * Real.sqrt (area / (2 * Real.pi) * Real.log (1 / (1 - β ^ 2))) := by
    rw [← Real.sqrt_mul (div_nonneg harea (le_of_lt hpi_pos))]
    have h2eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hstep : 2 * Real.sqrt (area / (2 * Real.pi) * Real.log (1 / (1 - β ^ 2))) =
        Real.sqrt 4 * Real.sqrt (area / (2 * Real.pi) * Real.log (1 / (1 - β ^ 2))) := by
      rw [← h2eq]
    rw [hstep, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt (by linarith)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    apply mul_right_cancel₀ h2pi_ne
    have hc1 : (area / Real.pi) * Real.pi = area := div_mul_cancel₀ _ hpi_ne
    have hc2 : (area / (2 * Real.pi)) * (2 * Real.pi) = area := div_mul_cancel₀ _ h2pi_ne
    calc area / Real.pi * (2 * Real.log (1 / (1 - β ^ 2))) * (2 * Real.pi)
        = ((area / Real.pi) * Real.pi) * (4 * Real.log (1 / (1 - β ^ 2))) := by ring
      _ = area * (4 * Real.log (1 / (1 - β ^ 2))) := by rw [hc1]
      _ = 4 * ((area / (2 * Real.pi)) * (2 * Real.pi)) * Real.log (1 / (1 - β ^ 2)) := by
            rw [hc2]; ring
      _ = 4 * (area / (2 * Real.pi) * Real.log (1 / (1 - β ^ 2))) * (2 * Real.pi) := by ring
  linarith

/-- **Finite-Truncation Weighted Cauchy–Schwarz Bound for the Vieta–Blaschke–Dirichlet Pairing**
    (Report 35, Theorem 4(1)):
    For any `N : ℕ`, `a L : Fin N → ℂ`, and nonnegative weights `w : Fin N → ℝ`:
      1. `‖∑ m, (w m : ℂ) * a m * L m‖ ^ 2 ≤ (∑ m, w m * ‖a m‖ ^ 2) * (∑ m, w m * ‖L m‖ ^ 2)`;
      2. Specialized to the Dirichlet/Ḣ^{1/2} weights `w m = m + 1`:
         `‖-(∑ m, ((m.1 + 1 : ℕ) : ℂ) * a m * L m)‖ ≤
            √(∑ m, ((m.1 + 1 : ℕ) : ℝ) * ‖a m‖ ^ 2) * √(∑ m, ((m.1 + 1 : ℕ) : ℝ) * ‖L m‖ ^ 2)`. -/
theorem vieta_blaschke_cauchy_schwarz_finite {N : ℕ} (a L : Fin N → ℂ) (w : Fin N → ℝ)
    (hw : ∀ m : Fin N, 0 ≤ w m) :
    ‖∑ m : Fin N, (w m : ℂ) * a m * L m‖ ^ 2 ≤
      (∑ m : Fin N, w m * ‖a m‖ ^ 2) * (∑ m : Fin N, w m * ‖L m‖ ^ 2) ∧
    ‖-(∑ m : Fin N, ((m.1 + 1 : ℕ) : ℂ) * a m * L m)‖ ≤
      Real.sqrt (∑ m : Fin N, ((m.1 + 1 : ℕ) : ℝ) * ‖a m‖ ^ 2) *
        Real.sqrt (∑ m : Fin N, ((m.1 + 1 : ℕ) : ℝ) * ‖L m‖ ^ 2) := by
  have hgen : ∀ (wt : Fin N → ℝ), (∀ m : Fin N, 0 ≤ wt m) →
      ‖∑ m : Fin N, (wt m : ℂ) * a m * L m‖ ^ 2 ≤
        (∑ m : Fin N, wt m * ‖a m‖ ^ 2) * (∑ m : Fin N, wt m * ‖L m‖ ^ 2) := by
    intro wt hwt
    have htri : ‖∑ m : Fin N, (wt m : ℂ) * a m * L m‖ ≤
        ∑ m : Fin N, (Real.sqrt (wt m) * ‖a m‖) * (Real.sqrt (wt m) * ‖L m‖) := by
      calc ‖∑ m : Fin N, (wt m : ℂ) * a m * L m‖
          ≤ ∑ m : Fin N, ‖(wt m : ℂ) * a m * L m‖ := norm_sum_le _ _
        _ = ∑ m : Fin N, (Real.sqrt (wt m) * ‖a m‖) * (Real.sqrt (wt m) * ‖L m‖) := by
              refine Finset.sum_congr rfl ?_
              intro m _
              have hnorm_wt : ‖(wt m : ℂ)‖ = wt m := by
                have hsq : ‖(wt m : ℂ)‖ ^ 2 = (wt m) ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                  simp [sq]
                nlinarith [norm_nonneg (wt m : ℂ), hwt m]
              rw [norm_mul, norm_mul, hnorm_wt]
              have hmul_sq : Real.sqrt (wt m) * Real.sqrt (wt m) = wt m :=
                Real.mul_self_sqrt (hwt m)
              calc wt m * ‖a m‖ * ‖L m‖
                  = (Real.sqrt (wt m) * Real.sqrt (wt m)) * ‖a m‖ * ‖L m‖ := by rw [hmul_sq]
                _ = (Real.sqrt (wt m) * ‖a m‖) * (Real.sqrt (wt m) * ‖L m‖) := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := w13_cauchy_schwarz_fin (fun m => Real.sqrt (wt m) * ‖a m‖)
      (fun m => Real.sqrt (wt m) * ‖L m‖)
    have hA : ∑ m : Fin N, (Real.sqrt (wt m) * ‖a m‖) ^ 2 = ∑ m : Fin N, wt m * ‖a m‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [mul_pow, Real.sq_sqrt (hwt m)]
    have hB : ∑ m : Fin N, (Real.sqrt (wt m) * ‖L m‖) ^ 2 = ∑ m : Fin N, wt m * ‖L m‖ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [mul_pow, Real.sq_sqrt (hwt m)]
    rw [hA, hB] at hcs
    exact le_trans hsq hcs
  refine ⟨hgen w hw, ?_⟩
  rw [norm_neg]
  have hwt_dir : ∀ m : Fin N, 0 ≤ ((m.1 + 1 : ℕ) : ℝ) := fun m => Nat.cast_nonneg (m.1 + 1)
  have hsq := hgen (fun m : Fin N => ((m.1 + 1 : ℕ) : ℝ)) hwt_dir
  have hcast : (fun m : Fin N => ((((m.1 + 1 : ℕ) : ℝ) : ℂ) * a m * L m)) =
      (fun m : Fin N => ((m.1 + 1 : ℕ) : ℂ) * a m * L m) := by
    ext m
    simp
  rw [hcast] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (Finset.sum_nonneg (fun m _ => mul_nonneg (hwt_dir m) (sq_nonneg _)))] at hsqrt
  exact hsqrt

end DualSmaleAsymptotic
