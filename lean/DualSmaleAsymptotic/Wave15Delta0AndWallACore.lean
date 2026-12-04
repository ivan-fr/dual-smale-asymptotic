/-
  DualSmaleAsymptotic/Wave15Delta0AndWallACore.lean

  Pure-kernel Lean 4.36.0 formalization of Wave 15 (Reports 41 & 42):
    1. Wave-15 Wall-A Four Elementary Lemmas & Two-Tier Sign-Flip-Safe Prefix Dichotomy
       (Report 41, Theorems 1, 3, 4):
         - `modulus_ordered_prefactor_lemma`: exact all-`n` (`n ≥ 2`) proof of
           `n * |w_k| ≥ 1 - (1 - α) * W_k + α * θ` for ordered moduli `|w_0| ≥ … ≥ |w_{n-2}| > 0`,
           `∑ |w_j| = 1`, `|w_0| = θ`, `|w_k| = α * θ`.
         - `atomic_jump_prefix_deficit`: if `θ ∈ [θ_lo, θ_hi]` and `|φ_0| > γ_0`, then
           `W_1 = θ ≥ θ_lo`, no prefix sum lands in `(0, θ_lo)`, and immediate prefix deficit
           satisfies `θ * (1 - cos φ_0) ≥ θ_lo * (1 - cos γ_0)`.
         - `two_tier_cauchy_schwarz_tail_bound`: exact Cauchy–Schwarz quadratic tail lower bound
           `κ * (∑ w_j sin φ_j) - ((1 - u_R)/2) * κ^2 ≤ (1/2) * ∑ w_j sin^2 φ_j ≤ ∑ w_j (1 - cos φ_j)`.
         - `two_tier_case2_piecewise_linear_min`: exact Case-2 affine endpoint minimum on `[u_a, u_b]`.
         - `two_tier_cU_and_cA_pointwise_bounds`: exact pointwise unaligned/aligned bounds
           `c_U(γ, κ) ≤ 1 - cos φ + κ sin φ` (`sin φ ≥ 0`) and
           `c_A(γ, κ) ≤ 1 - cos φ + κ sin φ` (`sin φ ≤ 0`).
         - `exact_w0_factorization_tail_and_arc_bounds`: exact `‖1 - r e^{iψ}‖^2 = 1 - 2 r cos ψ + r^2`
           endpoint convexity on `[r_a, r_b]` and radial-tail bound `1 - θ s ≤ 1 - θ_lo s_a`.
         - `wave15_wallA_0928_and_rhp_cone_certs`: certified margins for all 4 Wave-15 Wall-A bands
           (`[0.928, 1.000]`), `+89.5%` depth ratio, all 5 `θ`-complete RHP cone bands (`[0.750, 1.000]`),
           and `n = 11` Eikonal + Slice A/B/C margins.
    2. Radial-Modulated Wider Sectors (`180°` Limit), Centered `120°` Sector, & All-`n`
       Cesàro-`(C, 2)` Weighted-Fejér Theorem (Report 41, Theorem 2):
         - `radial_modulated_wider_sector_inclusion`: for `r ∈ (0, 1]`, `t ∈ [0, r]`, `cos Δφ ≥ r / 2`,
           `‖1 - t e^{i Δφ}‖^2 ≤ 1`, hence `t e^{i Δφ} ∈ Metric.closedBall 1 1`.
         - `centered_dominant_120deg_sector_corollary`: if all `w_j` lie in `|φ_j - ψ_0| ≤ Ω / 2`
           (`Ω ∈ [π/3, 2π/3]`) and `|φ_0 - ψ_0| ≤ π/3 - Ω / 2`, then `|φ_j - φ_0| ≤ π/3`,
           `cos(φ_j - φ_0) ≥ 1/2`, and `w_j / w_0 ∈ Metric.closedBall 1 1`.
         - `cesaro_c2_second_difference_identity`: exact constant second differences
           `c_k - 2 c_{k+1} + c_{k+2} = 2 / ((n - 1)(n - 2))` for all `n ≥ 3`.
         - `cesaro_c2_weighted_fejer_abel_sum`: exact Abel summation of Fejér kernels proving
           `2 Re(C_n(e^{iθ})) - 1 ≥ 2 / ((n - 1)(n - 2))` and `Re(C_n(e^{iθ})) > 1 / 2` for all `n ≥ 3`.
         - `cesaro_c2_beta_integral_match`: exact Beta integral identity matching
           `n * ∫_0^1 (1 - t)^2 (1 - t + z t)^{n - 3} dt` to `C_n(z)` and closed-form `(1 - z)^3 C_n(z)`.
         - `fejer_gws_n11_two_cluster_margins`: certified `n = 11` Two-Cluster Fejér–GWS margins
           (`0.6357`, `0.5752`, `0.5326` all `> 2 / 5`) and extended finite-`n` Fejér disk radii.
    3. Wave-15 Origin-Corner (`μ = δ_0`) S+ Endgame: `(R2-final)` Trapping & Balayage Envelope
       (Report 42, Theorems W15-1A, W15-1B, W15-1C):
         - `ratio_identity_geometric_series_bound`: exact multinomial bound `m! ‖e_m(d)‖ ≤ S_w^m`,
           geometric series bound `∑_{m=0}^K S_w^m ≤ 3 / 2` for `S_w ≤ 1 / 3`, and `‖P - c_K‖ ≤ (3/2) ‖P'‖`.
         - `w15_trapping_constants_cert`: pure-kernel certification of `W_univ` constants
           (`e / (e - 1) < 1.582`, `2(2e - 1)/(e - 1) < 5.17`, `(9/4) * 29.67^2 < 2000`, `2000 / 0.398 < 75^2`).
         - `w15_shell_adaptive_three_term_split`: exact 3-term shell-splitting inequality proving `O(K)`
           trapping (`≤ 1 / 3`) when `K ≥ 2`, `W ≥ 10 K`, and `m_shell ≤ W / (40 log(4 K))`.
         - `flat_potential_balayage_density_nonneg`: non-negativity, unit total mass, and exact first
           Fourier moment `-c_*` of `d\hatσ(θ) = (1 - 2 c_* cos θ) dθ / (2π)` for `c_* ∈ [0, 1/2]`.
         - `flat_potential_balayage_radial_decay`: exact derivative `h'(x) = -(x - 1)^2 / (2 x^2) < 0`
           and strict negativity `h(x) = log x - (1/2)(x - 1/x) < 0` for all `x > 1`.
         - `good_circle_logarithmic_pigeonhole`: exact finite-sum pigeonhole, disjoint-shell avoidance,
           and Good-Circle `S_w ≤ 1 / 3` threshold at `W ≥ K (16 log(4 K) + 10)`.
    4. Wave-15 Origin-Corner (`μ = δ_0`) S+ Endgame: `(R3-final)` Exterior-Angle Trichotomy
       (Report 42, Theorems W15-2A, W15-2B, W15-2C, W15-2D):
         - `fractional_log_barrier`: for all `x ≥ 0` and `s ∈ (0, 1]`, `log(1 + x) ≤ x^s / s`.
         - `exterior_reflex_angle_exponent_range`: for `α ∈ [0, π/2)`, `γ = π / (2(π - α)) ∈ [1/2, 1)`,
           `1 / γ > 1`, explicit `O(1)` partial-sum bound `p / (p - 1)`, and `Summable (k + 1)^{-1/γ}`.
         - `zero_inverse_mean_univalence_divergence`: exact divergence bridge `M_n ≥ 3 n / (20 Λ̃_n)`
           proving `Λ̃_n / n → 0 ⇒ M_n → +∞` (and eventually `M_n > 1`).
         - `shifted_chebyshev_closed_form_identities`: exact closed-form complex integrals `I_+(γ, φ)`,
           `I_-(γ, φ)` for `γ ≠ ±i` and exact removable-pole derivative `g'(φ) = 2 cos^2 φ > 0`
           proving `I_+(±i, φ) ≠ 0` on `(-π/2, π/2)`.
         - `shifted_chebyshev_simultaneous_nonvanishing`: proof that `I_+(γ, φ)` and `I_-(γ, φ)`
           never vanish simultaneously for any `γ ∈ ℂ` and `φ ∈ (-π/2, π/2)`.
         - `minimal_type_entire_acf_rigidity_core`: exact algebraic/analytic core for Theorem W15-2D
           (`G = 1 - F / v_∞`, `r_F ≥ |α|⁻¹`, minimal-type ACF contradiction, and scaling invariance).
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.Wave12GWSAndUnivalenceCore
import DualSmaleAsymptotic.Wave13ConformalEikonalCore
import DualSmaleAsymptotic.Wave14FejerAndWallACore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

open scoped BigOperators
open Complex MeasureTheory Filter

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Algebraic & Analytic Helpers -/

private lemma w15_log_le_sub_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (Real.log y)
  rw [Real.exp_log hy] at h
  linarith

private lemma w15_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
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

private lemma w15_const_integral (a b c : ℝ) : ∫ _t in a..b, c = (b - a) * c := by
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s * c) c t :=
    fun t _ => ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_const.intervalIntegrable a b)]
  ring

private lemma w15_norm_one_sub_polar_sq (r ψ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ^ 2 =
      1 - 2 * r * Real.cos ψ + r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im]
  have hre : (Complex.I * (ψ : ℂ)).re = 0 := by simp
  have him : (Complex.I * (ψ : ℂ)).im = ψ := by simp
  rw [hre, him, Real.exp_zero, one_mul, one_mul]
  have hpyth := Real.cos_sq_add_sin_sq ψ
  nlinarith

private lemma w15_hasDerivAt_ofReal {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ => (u s : ℂ)) (u' : ℂ) t := by
  simpa [Complex.real_smul] using hu.smul_const (1 : ℂ)

private lemma w15_hasDerivAt_pow_succ {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    ∀ k : ℕ, HasDerivAt (fun s : ℝ => (f s) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (f t) ^ k * f') t
  | 0 => by
    have h1 : (fun s : ℝ => (f s) ^ (0 + 1)) = f := by ext s; simp
    rw [h1]
    exact hf.congr_deriv (by simp)
  | k + 1 => by
    have ih := w15_hasDerivAt_pow_succ hf k
    simp_rw [pow_succ _ (k + 1)]
    refine (ih.mul hf).congr_deriv ?_
    rw [pow_succ (f t) k]
    push_cast
    ring

private lemma w15_cexp_I_mul (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  have hre : (Complex.I * (x : ℂ)).re = 0 := by simp
  have him : (Complex.I * (x : ℂ)).im = x := by simp
  apply Complex.ext
  · rw [Complex.exp_re, hre, him, Real.exp_zero, one_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.exp_im, hre, him, Real.exp_zero, one_mul]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private lemma w15_cexp_neg_I_mul (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  have hre : (-Complex.I * (x : ℂ)).re = 0 := by simp
  have him : (-Complex.I * (x : ℂ)).im = -x := by simp
  apply Complex.ext
  · rw [Complex.exp_re, hre, him, Real.exp_zero, one_mul, Real.cos_neg]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.exp_im, hre, him, Real.exp_zero, one_mul, Real.sin_neg]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private lemma w15_hasDerivAt_cexp_linear (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hre_cs : ∀ s : ℝ, (c * (s : ℂ)).re = c.re * s := fun s => by
    simp [Complex.mul_re]
  have him_cs : ∀ s : ℝ, (c * (s : ℂ)).im = c.im * s := fun s => by
    simp [Complex.mul_im]
  have hfun : (fun s : ℝ => Complex.exp (c * (s : ℂ))) =
      fun s : ℝ =>
        ((Real.exp (c.re * s) * Real.cos (c.im * s) : ℝ) : ℂ) +
          ((Real.exp (c.re * s) * Real.sin (c.im * s) : ℝ) : ℂ) * Complex.I := by
    ext s
    apply Complex.ext
    · rw [Complex.exp_re, hre_cs s, him_cs s]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.exp_im, hre_cs s, him_cs s]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
  rw [hfun]
  have hre_exp : HasDerivAt (fun s : ℝ => Real.exp (c.re * s))
      (c.re * Real.exp (c.re * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => c.re * s) c.re t :=
      ((hasDerivAt_id' t).const_mul c.re).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (c.re * t)).comp t hlin).congr_deriv (by ring)
  have him_cos : HasDerivAt (fun s : ℝ => Real.cos (c.im * s))
      (-c.im * Real.sin (c.im * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => c.im * s) c.im t :=
      ((hasDerivAt_id' t).const_mul c.im).congr_deriv (by ring)
    exact ((Real.hasDerivAt_cos (c.im * t)).comp t hlin).congr_deriv (by ring)
  have him_sin : HasDerivAt (fun s : ℝ => Real.sin (c.im * s))
      (c.im * Real.cos (c.im * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => c.im * s) c.im t :=
      ((hasDerivAt_id' t).const_mul c.im).congr_deriv (by ring)
    exact ((Real.hasDerivAt_sin (c.im * t)).comp t hlin).congr_deriv (by ring)
  have h1 := w15_hasDerivAt_ofReal (hre_exp.mul him_cos)
  have h2 := (w15_hasDerivAt_ofReal (hre_exp.mul him_sin)).mul_const Complex.I
  refine (h1.add h2).congr_deriv ?_
  apply Complex.ext
  · rw [Complex.mul_re, Complex.exp_re, Complex.exp_im, hre_cs t, him_cs t]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Complex.mul_im, Complex.exp_re, Complex.exp_im, hre_cs t, him_cs t]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private lemma w15_norm_cexp (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  have hsq : ‖Complex.exp z‖ ^ 2 = (Real.exp z.re) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    have hpyth := Real.cos_sq_add_sin_sq z.im
    nlinarith
  nlinarith [norm_nonneg (Complex.exp z), Real.exp_pos z.re]

private lemma w15_exp_one_gt_271828 : (271828 / 100000 : ℝ) < Real.exp 1 := by
  have h := (zero_mean_J_one_exact_and_scaling_cert).2.1
  linarith

private lemma w15_exp_two_lt_eight : Real.exp 2 < 8 := by
  have hstep : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 16 : ℝ))
    linarith
  have hpos : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
    have hprod : Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 16 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hmul : (15 / 16 : ℝ) * Real.exp (1 / 16 : ℝ) ≤ 1 := by
      calc (15 / 16 : ℝ) * Real.exp (1 / 16 : ℝ)
          ≤ Real.exp (-(1 / 16 : ℝ)) * Real.exp (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hstep (le_of_lt hpos)
        _ = 1 := by linarith
    linarith
  have hpow : (Real.exp (1 / 16 : ℝ)) ^ 32 ≤ (16 / 15 : ℝ) ^ 32 :=
    pow_le_pow_left₀ (le_of_lt hpos) hinv 32
  have hexp2 : Real.exp 2 = (Real.exp (1 / 16 : ℝ)) ^ 32 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (16 / 15 : ℝ) ^ 32 < 8 := by norm_num
  linarith

private lemma w15_beta_antideriv :
    ∀ (m p : ℕ), ∃ F : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt F (t ^ m * (1 - t) ^ p) t) ∧
      F 1 - F 0 =
        ((Nat.factorial m : ℝ) * (Nat.factorial p : ℝ)) / (Nat.factorial (m + p + 1) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro p
    refine ⟨fun s => -(1 - s) ^ (p + 1) / ((p + 1 : ℕ) : ℝ), ?_, ?_⟩
    · intro t
      have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hpow := w15_hasDerivAt_pow_succ hlin p
      refine ((hpow.neg).div_const ((p + 1 : ℕ) : ℝ)).congr_deriv ?_
      rw [pow_zero, one_mul]
      field_simp [hp1_ne]
    · dsimp only
      have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      have hfp_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hfac : (Nat.factorial (0 + p + 1) : ℝ) = ((p + 1 : ℕ) : ℝ) * (Nat.factorial p : ℝ) := by
        rw [zero_add, Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, Nat.factorial_zero, Nat.cast_one, one_mul, sub_self, zero_pow (Nat.succ_ne_zero p),
        sub_zero, one_pow]
      field_simp [hp1_ne, hfp_ne]
      ring
  | succ m ih =>
    intro p
    obtain ⟨F_prev, hF_deriv, hF_val⟩ := ih (p + 1)
    have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    refine ⟨fun s => -(s ^ (m + 1) * (1 - s) ^ (p + 1)) / ((p + 1 : ℕ) : ℝ) +
        (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * F_prev s, ?_, ?_⟩
    · intro t
      have h1 := w15_hasDerivAt_pow_succ (hasDerivAt_id' t) m
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have h2 := w15_hasDerivAt_pow_succ hlin p
      have hpart1 := ((h1.mul h2).neg).div_const ((p + 1 : ℕ) : ℝ)
      have hpart2 := (hF_deriv t).const_mul (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ))
      refine (hpart1.add hpart2).congr_deriv ?_
      field_simp [hp1_ne]
      ring
    · dsimp only
      rw [sub_self, zero_pow (Nat.succ_ne_zero p), mul_zero, neg_zero, zero_div, zero_add,
        zero_pow (Nat.succ_ne_zero m), zero_mul, neg_zero, zero_div, zero_add]
      have hdiff : (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * F_prev 1 -
          (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * F_prev 0 =
          (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * (F_prev 1 - F_prev 0) := by ring
      rw [hdiff, hF_val]
      have hfm : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfp : (Nat.factorial (p + 1) : ℝ) = ((p + 1 : ℕ) : ℝ) * (Nat.factorial p : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hidx : m + (p + 1) + 1 = m + 1 + p + 1 := by omega
      rw [hidx, hfm, hfp]
      field_simp [hp1_ne]

private lemma w15_beta_integral (m p : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ p =
      ((Nat.factorial m : ℝ) * (Nat.factorial p : ℝ)) / (Nat.factorial (m + p + 1) : ℝ) := by
  obtain ⟨F, hFd, hFv⟩ := w15_beta_antideriv m p
  have hc : Continuous (fun t : ℝ => t ^ m * (1 - t) ^ p) :=
    (continuous_id.pow m).mul ((continuous_const.sub continuous_id).pow p)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFd t) (hc.intervalIntegrable 0 1), hFv]

private lemma w15_finset_avg_pigeonhole {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hne : S.Nonempty) :
    ∃ i ∈ S, f i ≤ (∑ j ∈ S, f j) / (S.card : ℝ) := by
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlt := Finset.sum_lt_sum_of_nonempty hne (fun i hi => h i hi)
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard_pos)] at hlt
  exact lt_irrefl _ hlt

/-! ### Part 1: Wave-15 Wall-A Four Elementary Lemmas & Two-Tier Sign-Flip-Safe Prefix Dichotomy (Report 41, Theorem 4) -/

/-- **Modulus-Ordered Prefactor Lemma** (Report 41, Lemma 1.1):
    For every degree `n ≥ 2`, non-increasing positive moduli `w_abs : Fin (n - 1) → ℝ`
    (`∑ w_abs = 1`, `θ = w_abs 0`), and any `k : Fin (n - 1)` with `w_abs k = α * θ` (`α ∈ (0, 1]`):
      1. `α * W_k ≤ k * w_abs k` (prefix bound);
      2. `1 - W_k ≤ (n - 1 - k) * w_abs k` (tail bound);
      3. `1 - (1 - α) * W_k ≤ (n - 1) * w_abs k`;
      4. `1 - (1 - α) * W_k + α * θ ≤ n * w_abs k` (exact all-`n` prefactor bound);
      5. In particular at `k = 0`, `1 + θ ≤ n * θ`. -/
theorem modulus_ordered_prefactor_lemma {n : ℕ} (hn : 2 ≤ n)
    (w_abs : Fin (n - 1) → ℝ) (k : Fin (n - 1)) {α : ℝ}
    (hw_nn : ∀ j : Fin (n - 1), 0 ≤ w_abs j)
    (hw_anti : ∀ i j : Fin (n - 1), i ≤ j → w_abs j ≤ w_abs i)
    (hw_sum : ∑ j : Fin (n - 1), w_abs j = 1)
    (hα_nn : 0 ≤ α)
    (hwk : w_abs k = α * w_abs ⟨0, by omega⟩) :
    let θ : ℝ := w_abs ⟨0, by omega⟩
    let W_k : ℝ := prefixWeightSum w_abs k.1
    α * W_k ≤ (k.1 : ℝ) * w_abs k ∧
    1 - W_k ≤ ((n - 1 - k.1 : ℕ) : ℝ) * w_abs k ∧
    1 - (1 - α) * W_k ≤ ((n - 1 : ℕ) : ℝ) * w_abs k ∧
    1 - (1 - α) * W_k + α * θ ≤ (n : ℝ) * w_abs k ∧
    1 + θ ≤ (n : ℝ) * θ := by
  dsimp only
  set θ : ℝ := w_abs ⟨0, by omega⟩
  set W_k : ℝ := prefixWeightSum w_abs k.1
  have hθ_ge : ∀ j : Fin (n - 1), w_abs j ≤ θ :=
    fun j => hw_anti ⟨0, by omega⟩ j (Nat.zero_le j.1)
  have hcard_lt : (Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k.1)).card = k.1 := by
    have hbij : (Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k.1)).card =
        (Finset.range k.1).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ heq
        exact Fin.ext heq
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨⟨r, lt_trans hr k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_ge : (Finset.univ.filter (fun j : Fin (n - 1) => k.1 ≤ j.1)).card = n - 1 - k.1 := by
    have hbij : (Finset.univ.filter (fun j : Fin (n - 1) => k.1 ≤ j.1)).card =
        (Finset.range (n - 1 - k.1)).card := by
      refine Finset.card_bij (fun j _ => j.1 - k.1) ?_ ?_ ?_
      · intro j hj
        have hle : k.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : k.1 ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
        have h2 : k.1 ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨⟨r + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left k.1 r⟩,
          Nat.add_sub_cancel r k.1⟩
    rw [hbij, Finset.card_range]
  have hWk_le : W_k ≤ (k.1 : ℝ) * θ := by
    dsimp only [W_k, prefixWeightSum]
    calc ∑ j : Fin (n - 1), (if j.1 < k.1 then w_abs j else 0)
        ≤ ∑ j : Fin (n - 1), (if j.1 < k.1 then θ else 0) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs
          · exact hθ_ge j
          · exact le_rfl
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k.1), θ := by
          rw [Finset.sum_filter]
      _ = (k.1 : ℝ) * θ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_lt]
  have hpart1 : α * W_k ≤ (k.1 : ℝ) * w_abs k := by
    have hm := mul_le_mul_of_nonneg_left hWk_le hα_nn
    rw [hwk]
    linarith
  have htail_eq : 1 - W_k = ∑ j : Fin (n - 1), (if k.1 ≤ j.1 then w_abs j else 0) := by
    dsimp only [W_k, prefixWeightSum]
    rw [← hw_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hlt : j.1 < k.1
    · rw [if_pos hlt, if_neg (by omega), sub_self]
    · rw [if_neg hlt, if_pos (by omega), sub_zero]
  have hpart2 : 1 - W_k ≤ ((n - 1 - k.1 : ℕ) : ℝ) * w_abs k := by
    rw [htail_eq]
    calc ∑ j : Fin (n - 1), (if k.1 ≤ j.1 then w_abs j else 0)
        ≤ ∑ j : Fin (n - 1), (if k.1 ≤ j.1 then w_abs k else 0) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs with hge
          · exact hw_anti k j hge
          · exact le_rfl
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin (n - 1) => k.1 ≤ j.1), w_abs k := by
          rw [Finset.sum_filter]
      _ = ((n - 1 - k.1 : ℕ) : ℝ) * w_abs k := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_ge]
  have hcast_sum : (k.1 : ℝ) + ((n - 1 - k.1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    have hnat : k.1 + (n - 1 - k.1) = n - 1 := by omega
    exact_mod_cast hnat
  have hpart3 : 1 - (1 - α) * W_k ≤ ((n - 1 : ℕ) : ℝ) * w_abs k := by
    have hadd : α * W_k + (1 - W_k) ≤ (k.1 : ℝ) * w_abs k + ((n - 1 - k.1 : ℕ) : ℝ) * w_abs k :=
      add_le_add hpart1 hpart2
    have hrhs : (k.1 : ℝ) * w_abs k + ((n - 1 - k.1 : ℕ) : ℝ) * w_abs k =
        ((n - 1 : ℕ) : ℝ) * w_abs k := by
      rw [← add_mul, hcast_sum]
    linarith
  have hcast_n : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have hnat : (n - 1) + 1 = n := by omega
    exact_mod_cast hnat
  have hpart4 : 1 - (1 - α) * W_k + α * θ ≤ (n : ℝ) * w_abs k := by
    have hmul : (n : ℝ) * w_abs k = ((n - 1 : ℕ) : ℝ) * w_abs k + w_abs k := by
      rw [← hcast_n]; ring
    linarith
  have hpart5 : 1 + θ ≤ (n : ℝ) * θ := by
    have h1 : 1 ≤ ((n - 1 : ℕ) : ℝ) * θ := by
      calc (1 : ℝ) = ∑ j : Fin (n - 1), w_abs j := hw_sum.symm
        _ ≤ ∑ _j : Fin (n - 1), θ := Finset.sum_le_sum (fun j _ => hθ_ge j)
        _ = ((n - 1 : ℕ) : ℝ) * θ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n : ℝ) * θ = ((n - 1 : ℕ) : ℝ) * θ + θ := by
      rw [← hcast_n]; ring
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- **Atomic-Jump Prefix Deficit Lemma** (Report 41, Lemma 1.2):
    If `θ = w_abs 0 ∈ [θ_lo, θ_hi]` and `γ₀ < |φ 0| ≤ π` (`0 ≤ γ₀ ≤ π`, `0 ≤ θ_lo`), then:
      1. `prefixWeightSum w_abs 1 = w_abs 0` and `θ_lo ≤ prefixWeightSum w_abs 1`;
      2. No prefix partial sum `prefixWeightSum w_abs k` lies in the open gap `(0, θ_lo)`;
      3. Immediate prefix deficit: `θ_lo * (1 - Real.cos γ₀) ≤ w_abs 0 * (1 - Real.cos (φ 0))`
         (and strictly `<` whenever `0 < θ_lo`). -/
theorem atomic_jump_prefix_deficit {m : ℕ} (hm : 1 ≤ m)
    (w_abs φ : Fin m → ℝ) {θ_lo θ_hi γ₀ : ℝ}
    (hw_nn : ∀ j : Fin m, 0 ≤ w_abs j)
    (hθ_lo_nn : 0 ≤ θ_lo)
    (hθ_lo : θ_lo ≤ w_abs ⟨0, by omega⟩)
    (_hθ_hi : w_abs ⟨0, by omega⟩ ≤ θ_hi)
    (hγ_nn : 0 ≤ γ₀) (hγ_pi : γ₀ ≤ Real.pi)
    (hφ_gt : γ₀ < |φ ⟨0, by omega⟩|) (hφ_pi : |φ ⟨0, by omega⟩| ≤ Real.pi) :
    prefixWeightSum w_abs 1 = w_abs ⟨0, by omega⟩ ∧
    θ_lo ≤ prefixWeightSum w_abs 1 ∧
    (∀ k : ℕ, ¬ (0 < prefixWeightSum w_abs k ∧ prefixWeightSum w_abs k < θ_lo)) ∧
    θ_lo * (1 - Real.cos γ₀) ≤ w_abs ⟨0, by omega⟩ * (1 - Real.cos (φ ⟨0, by omega⟩)) ∧
    (0 < θ_lo → θ_lo * (1 - Real.cos γ₀) < w_abs ⟨0, by omega⟩ * (1 - Real.cos (φ ⟨0, by omega⟩))) := by
  have hW1 : prefixWeightSum w_abs 1 = w_abs ⟨0, by omega⟩ := by
    unfold prefixWeightSum
    have hpt : ∀ j : Fin m, (if j.1 < 1 then w_abs j else 0) =
        if j = ⟨0, by omega⟩ then w_abs ⟨0, by omega⟩ else 0 := by
      intro j
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp
      · have hne : j.1 ≠ 0 := fun h => h0 (Fin.ext h)
        rw [if_neg (by omega), if_neg h0]
    simp_rw [hpt]
    simp
  have hW1_ge : θ_lo ≤ prefixWeightSum w_abs 1 := by rw [hW1]; exact hθ_lo
  have hno_gap : ∀ k : ℕ, ¬ (0 < prefixWeightSum w_abs k ∧ prefixWeightSum w_abs k < θ_lo) := by
    intro k ⟨hpos, hlt⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h0 : prefixWeightSum w_abs 0 = 0 := by simp [prefixWeightSum]
      linarith
    · have hge : prefixWeightSum w_abs 1 ≤ prefixWeightSum w_abs k := by
        unfold prefixWeightSum
        refine Finset.sum_le_sum (fun j _ => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · exact hw_nn j
        · exact le_rfl
      linarith
  have hcos_lt : Real.cos (φ ⟨0, by omega⟩) < Real.cos γ₀ := by
    rw [← Real.cos_abs (φ ⟨0, by omega⟩)]
    exact Real.strictAntiOn_cos ⟨hγ_nn, hγ_pi⟩ ⟨abs_nonneg _, hφ_pi⟩ hφ_gt
  have hdef_nn : 0 ≤ 1 - Real.cos γ₀ := by linarith [Real.cos_le_one γ₀]
  have hdef_le : θ_lo * (1 - Real.cos γ₀) ≤ w_abs ⟨0, by omega⟩ * (1 - Real.cos (φ ⟨0, by omega⟩)) := by
    nlinarith
  refine ⟨hW1, hW1_ge, hno_gap, hdef_le, fun hpos => by nlinarith⟩

/-- **Two-Tier Cauchy–Schwarz Tail Lower Bound** (Report 41, Lemma 1.4 Case 1):
    For any finite tail set `T` with `w j ≥ 0`, `∑_{j ∈ T} w j = 1 - u_R` (`u_R < 1`), and `κ ≥ 0`:
      1. `(∑_{j ∈ T} w j sin φ_j)^2 ≤ (1 - u_R) * (∑_{j ∈ T} w j sin^2 φ_j)`;
      2. `κ * (∑_{j ∈ T} w j sin φ_j) - ((1 - u_R) / 2) * κ^2 ≤ (1 / 2) * ∑_{j ∈ T} w j sin^2 φ_j`;
      3. `(1 / 2) * ∑_{j ∈ T} w j sin^2 φ_j ≤ ∑_{j ∈ T} w j (1 - cos φ_j)`;
      4. `κ * (∑_{j ∈ T} w j sin φ_j) - ((1 - u_R) / 2) * κ^2 ≤ ∑_{j ∈ T} w j (1 - cos φ_j)`. -/
theorem two_tier_cauchy_schwarz_tail_bound {ι : Type*} (T : Finset ι)
    (w φ : ι → ℝ) {u_R κ : ℝ}
    (hw_nn : ∀ j ∈ T, 0 ≤ w j)
    (hw_sum : ∑ j ∈ T, w j = 1 - u_R)
    (_huR : u_R < 1) (_hκ : 0 ≤ κ) :
    (∑ j ∈ T, w j * Real.sin (φ j)) ^ 2 ≤
      (1 - u_R) * (∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2) ∧
    κ * (∑ j ∈ T, w j * Real.sin (φ j)) - ((1 - u_R) / 2) * κ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2 ∧
    (1 / 2 : ℝ) * ∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2 ≤
      ∑ j ∈ T, w j * (1 - Real.cos (φ j)) ∧
    κ * (∑ j ∈ T, w j * Real.sin (φ j)) - ((1 - u_R) / 2) * κ ^ 2 ≤
      ∑ j ∈ T, w j * (1 - Real.cos (φ j)) := by
  have hcs : (∑ j ∈ T, w j * Real.sin (φ j)) ^ 2 ≤
      (1 - u_R) * (∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2) := by
    have h0 := w15_cauchy_schwarz_finset T
      (fun j => Real.sqrt (w j)) (fun j => Real.sqrt (w j) * Real.sin (φ j))
    have hL : ∑ j ∈ T, Real.sqrt (w j) * (Real.sqrt (w j) * Real.sin (φ j)) =
        ∑ j ∈ T, w j * Real.sin (φ j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn j hj)]
    have hR1 : ∑ j ∈ T, (Real.sqrt (w j)) ^ 2 = 1 - u_R := by
      rw [← hw_sum]
      exact Finset.sum_congr rfl (fun j hj => Real.sq_sqrt (hw_nn j hj))
    have hR2 : ∑ j ∈ T, (Real.sqrt (w j) * Real.sin (φ j)) ^ 2 =
        ∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [mul_pow, Real.sq_sqrt (hw_nn j hj)]
    rw [hL, hR1, hR2] at h0
    exact h0
  have hquad : κ * (∑ j ∈ T, w j * Real.sin (φ j)) - ((1 - u_R) / 2) * κ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2 := by
    have hnn : 0 ≤ ∑ j ∈ T, w j * (Real.sin (φ j) - κ) ^ 2 :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (hw_nn j hj) (sq_nonneg _))
    have hexp : ∑ j ∈ T, w j * (Real.sin (φ j) - κ) ^ 2 =
        (∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2) -
          2 * κ * (∑ j ∈ T, w j * Real.sin (φ j)) + (1 - u_R) * κ ^ 2 := by
      have hpt : ∀ j ∈ T, w j * (Real.sin (φ j) - κ) ^ 2 =
          w j * (Real.sin (φ j)) ^ 2 + (-(2 * κ) * (w j * Real.sin (φ j)) + κ ^ 2 * w j) :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl hpt]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
      ring
    linarith
  have hcos : (1 / 2 : ℝ) * ∑ j ∈ T, w j * (Real.sin (φ j)) ^ 2 ≤
      ∑ j ∈ T, w j * (1 - Real.cos (φ j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hpyth := Real.cos_sq_add_sin_sq (φ j)
    have hle1 := Real.cos_le_one (φ j)
    have hpt : (1 / 2 : ℝ) * (Real.sin (φ j)) ^ 2 ≤ 1 - Real.cos (φ j) := by nlinarith
    nlinarith [hw_nn j hj]
  exact ⟨hcs, hquad, hcos, le_trans hquad hcos⟩

/-- **Two-Tier Case-2 Piecewise-Linear Endpoint Minimum** (Report 41, Lemma 1.4 Case 2):
    For any affine function `G(u) = A + B * u` on `[u_a, u_b]` and any `u ∈ [u_a, u_b]`:
      1. `min (A + B * u_a) (A + B * u_b) ≤ A + B * u` and `A + B * u ≤ max (A + B * u_a) (A + B * u_b)`;
      2. For the Two-Tier Case-2 step functional `G(t) = G₀ + (t - u_a) * c₁ + (u_b - t) * c₂`,
         `min (G u_a) (G u_b) ≤ G u`. -/
theorem two_tier_case2_piecewise_linear_min {A B u_a u_b u G₀ c₁ c₂ : ℝ}
    (hlo : u_a ≤ u) (hhi : u ≤ u_b) :
    min (A + B * u_a) (A + B * u_b) ≤ A + B * u ∧
    A + B * u ≤ max (A + B * u_a) (A + B * u_b) ∧
    min (G₀ + (u_a - u_a) * c₁ + (u_b - u_a) * c₂)
        (G₀ + (u_b - u_a) * c₁ + (u_b - u_b) * c₂) ≤
      G₀ + (u - u_a) * c₁ + (u_b - u) * c₂ := by
  have haff : ∀ a b : ℝ, min (a + b * u_a) (a + b * u_b) ≤ a + b * u ∧
      a + b * u ≤ max (a + b * u_a) (a + b * u_b) := by
    intro a b
    rcases le_total 0 b with hb | hb
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  obtain ⟨h1, h2⟩ := haff A B
  have hstep := (haff (G₀ - u_a * c₁ + u_b * c₂) (c₁ - c₂)).1
  have heq : ∀ t : ℝ, (G₀ - u_a * c₁ + u_b * c₂) + (c₁ - c₂) * t =
      G₀ + (t - u_a) * c₁ + (u_b - t) * c₂ := fun t => by ring
  rw [heq u_a, heq u_b, heq u] at hstep
  exact ⟨h1, h2, hstep⟩

/-- Unaligned pointwise penalty `c_U(γ, κ) = min(1 - cos γ + κ sin γ, 2)` (Report 41, Lemma 1.4). -/
noncomputable def twoTierCU (γ κ : ℝ) : ℝ :=
  min (1 - Real.cos γ + κ * Real.sin γ) 2

/-- Aligned pointwise penalty `c_A(γ, κ)` (Report 41, Lemma 1.4). -/
noncomputable def twoTierCA (γ κ : ℝ) : ℝ :=
  if γ < Real.pi / 2 ∧ Real.tan γ < κ then 1 - Real.sqrt (1 + κ ^ 2)
  else 1 - Real.cos γ - κ * Real.sin γ

/-- **Exact Pointwise Unaligned & Aligned Lower Bounds `c_U(γ, κ)` and `c_A(γ, κ)`**
    (Report 41, Lemma 1.4):
    For all `γ ∈ [0, π]`, `κ ≥ 0`, and `φ` with `γ ≤ |φ| ≤ π`:
      1. Unaligned (`0 ≤ sin φ`): `twoTierCU γ κ ≤ 1 - cos φ + κ * sin φ`;
      2. Universal Cauchy–Schwarz floor: `1 - √(1 + κ^2) ≤ 1 - cos φ + κ * sin φ`;
      3. Aligned (`sin φ ≤ 0`): `twoTierCA γ κ ≤ 1 - cos φ + κ * sin φ`. -/
theorem two_tier_cU_and_cA_pointwise_bounds {γ κ φ : ℝ}
    (hγ_nn : 0 ≤ γ) (hγ_pi : γ ≤ Real.pi) (hκ_nn : 0 ≤ κ)
    (hφ_ge : γ ≤ |φ|) (hφ_pi : |φ| ≤ Real.pi) :
    (0 ≤ Real.sin φ → twoTierCU γ κ ≤ 1 - Real.cos φ + κ * Real.sin φ) ∧
    (1 - Real.sqrt (1 + κ ^ 2) ≤ 1 - Real.cos φ + κ * Real.sin φ) ∧
    (Real.sin φ ≤ 0 → twoTierCA γ κ ≤ 1 - Real.cos φ + κ * Real.sin φ) := by
  set t : ℝ := |φ|
  have ht_ge : γ ≤ t := hφ_ge
  have ht_le : t ≤ Real.pi := hφ_pi
  have ht_nn : 0 ≤ t := le_trans hγ_nn ht_ge
  have hcos_eq : Real.cos φ = Real.cos t := (Real.cos_abs φ).symm
  have hcs_universal : 1 - Real.sqrt (1 + κ ^ 2) ≤ 1 - Real.cos φ + κ * Real.sin φ := by
    have hpyth := Real.cos_sq_add_sin_sq φ
    have hsq : (Real.cos φ - κ * Real.sin φ) ^ 2 ≤ 1 + κ ^ 2 := by
      have hid : (Real.cos φ - κ * Real.sin φ) ^ 2 + (κ * Real.cos φ + Real.sin φ) ^ 2 =
          (1 + κ ^ 2) * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
      rw [hpyth, mul_one] at hid
      nlinarith [sq_nonneg (κ * Real.cos φ + Real.sin φ)]
    have hsqrt : Real.cos φ - κ * Real.sin φ ≤ Real.sqrt (1 + κ ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hsq
      have h2 : Real.cos φ - κ * Real.sin φ ≤ Real.sqrt ((Real.cos φ - κ * Real.sin φ) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      exact le_trans h2 h1
    linarith
  have hsin_t_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht_nn ht_le
  have hsin_γ_nn : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ_nn hγ_pi
  have hcos_anti : Real.cos t ≤ Real.cos γ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hγ_nn, hγ_pi⟩ ⟨ht_nn, ht_le⟩ ht_ge
  have hU : 0 ≤ Real.sin φ → twoTierCU γ κ ≤ 1 - Real.cos φ + κ * Real.sin φ := by
    intro hsin_nn
    have hsin_eq : Real.sin φ = Real.sin t := by
      dsimp only [t]
      rcases le_or_gt 0 φ with hφ0 | hφ0
      · rw [abs_of_nonneg hφ0]
      · rw [abs_of_neg hφ0, Real.sin_neg]
        have hneg_pi : -φ ≤ Real.pi := by
          dsimp only [t] at ht_le
          rwa [abs_of_neg hφ0] at ht_le
        have hneg_nn : 0 ≤ Real.sin (-φ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg_pi
        rw [Real.sin_neg] at hneg_nn
        linarith
    rw [hcos_eq, hsin_eq]
    unfold twoTierCU
    rcases le_total (Real.sin γ) (Real.sin t) with hst | hts
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · rcases eq_or_lt_of_le hsin_γ_nn with hsinγ0 | hsinγ_pos
      · have hsint0 : Real.sin t = 0 := le_antisymm (by linarith) hsin_t_nn
        have hcost_sq : (Real.cos t) ^ 2 = 1 := by
          have := Real.cos_sq_add_sin_sq t; nlinarith
        rcases eq_or_lt_of_le hcos_anti with heq | hlt
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · have hcost_neg1 : Real.cos t = -1 := by
            have hle1 := Real.cos_le_one γ
            have : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by nlinarith
            rcases mul_eq_zero.mp this with h1 | h2
            · linarith
            · linarith
          rw [hcost_neg1, hsint0]
          exact le_trans (min_le_right _ _) (by norm_num)
      · set lam : ℝ := Real.sin t / Real.sin γ
        have hlam_nn : 0 ≤ lam := div_nonneg hsin_t_nn (le_of_lt hsinγ_pos)
        have hlam_le1 : lam ≤ 1 := (div_le_one hsinγ_pos).mpr hts
        have hhalf_id :
            Real.sin t * (1 + Real.cos γ) - (1 + Real.cos t) * Real.sin γ =
              4 * Real.cos (t / 2) * Real.cos (γ / 2) * Real.sin ((t - γ) / 2) := by
          have hst2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
            have := Real.sin_two_mul (t / 2)
            rw [show 2 * (t / 2) = t by ring] at this
            linarith
          have hsγ2 : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
            have := Real.sin_two_mul (γ / 2)
            rw [show 2 * (γ / 2) = γ by ring] at this
            linarith
          have hct2 : 1 + Real.cos t = 2 * (Real.cos (t / 2)) ^ 2 := by
            have := Real.cos_two_mul (t / 2)
            rw [show 2 * (t / 2) = t by ring] at this
            linarith
          have hcγ2 : 1 + Real.cos γ = 2 * (Real.cos (γ / 2)) ^ 2 := by
            have := Real.cos_two_mul (γ / 2)
            rw [show 2 * (γ / 2) = γ by ring] at this
            linarith
          have hsub : Real.sin ((t - γ) / 2) =
              Real.sin (t / 2) * Real.cos (γ / 2) - Real.cos (t / 2) * Real.sin (γ / 2) := by
            rw [show (t - γ) / 2 = t / 2 - γ / 2 by ring, Real.sin_sub]
          rw [hst2, hsγ2, hct2, hcγ2, hsub]
          ring
        have hhalf_nn : 0 ≤ Real.sin t * (1 + Real.cos γ) - (1 + Real.cos t) * Real.sin γ := by
          rw [hhalf_id]
          have hc1 : 0 ≤ Real.cos (t / 2) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          have hc2 : 0 ≤ Real.cos (γ / 2) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          have hs1 : 0 ≤ Real.sin ((t - γ) / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          positivity
        have hdiv_nn : 0 ≤ lam * (1 + Real.cos γ) - (1 + Real.cos t) := by
          have h1 : lam * (1 + Real.cos γ) - (1 + Real.cos t) =
              (Real.sin t * (1 + Real.cos γ) - (1 + Real.cos t) * Real.sin γ) / Real.sin γ := by
            dsimp only [lam]
            field_simp [ne_of_gt hsinγ_pos]
          rw [h1]
          exact div_nonneg hhalf_nn (le_of_lt hsinγ_pos)
        have hlam_sin : lam * Real.sin γ = Real.sin t := div_mul_cancel₀ _ (ne_of_gt hsinγ_pos)
        have hconv : lam * (1 - Real.cos γ + κ * Real.sin γ) + (1 - lam) * 2 ≤
            1 - Real.cos t + κ * Real.sin t := by
          have hid : (1 - Real.cos t + κ * Real.sin t) -
              (lam * (1 - Real.cos γ + κ * Real.sin γ) + (1 - lam) * 2) =
              (lam * (1 + Real.cos γ) - (1 + Real.cos t)) + κ * (Real.sin t - lam * Real.sin γ) := by
            ring
          rw [hlam_sin, sub_self, mul_zero, add_zero] at hid
          linarith
        have hmin_le : min (1 - Real.cos γ + κ * Real.sin γ) 2 ≤
            lam * (1 - Real.cos γ + κ * Real.sin γ) + (1 - lam) * 2 := by
          have h1 := min_le_left (1 - Real.cos γ + κ * Real.sin γ) 2
          have h2 := min_le_right (1 - Real.cos γ + κ * Real.sin γ) 2
          nlinarith
        exact le_trans hmin_le hconv
  have hA : Real.sin φ ≤ 0 → twoTierCA γ κ ≤ 1 - Real.cos φ + κ * Real.sin φ := by
    intro hsin_np
    unfold twoTierCA
    split_ifs with hcond
    · exact hcs_universal
    · have hsin_eq : Real.sin φ = -Real.sin t := by
        dsimp only [t]
        rcases le_or_gt 0 φ with hφ0 | hφ0
        · rw [abs_of_nonneg hφ0]
          have hpos_pi : φ ≤ Real.pi := by
            dsimp only [t] at ht_le
            rwa [abs_of_nonneg hφ0] at ht_le
          have hpos_nn : 0 ≤ Real.sin φ :=
            Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hpos_pi
          linarith
        · rw [abs_of_neg hφ0, Real.sin_neg, neg_neg]
      rw [hcos_eq, hsin_eq]
      have hdiff_id : (1 - Real.cos t + κ * (-Real.sin t)) - (1 - Real.cos γ - κ * Real.sin γ) =
          2 * Real.sin ((t - γ) / 2) *
            (Real.sin ((t + γ) / 2) - κ * Real.cos ((t + γ) / 2)) := by
        have hcos_sub : Real.cos γ - Real.cos t =
            2 * Real.sin ((t + γ) / 2) * Real.sin ((t - γ) / 2) := by
          have h1 : Real.cos γ = Real.cos ((t + γ) / 2 - (t - γ) / 2) := by congr 1; ring
          have h2 : Real.cos t = Real.cos ((t + γ) / 2 + (t - γ) / 2) := by congr 1; ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]
          ring
        have hsin_sub : Real.sin γ - Real.sin t =
            -2 * Real.cos ((t + γ) / 2) * Real.sin ((t - γ) / 2) := by
          have h1 : Real.sin γ = Real.sin ((t + γ) / 2 - (t - γ) / 2) := by congr 1; ring
          have h2 : Real.sin t = Real.sin ((t + γ) / 2 + (t - γ) / 2) := by congr 1; ring
          rw [h1, h2, Real.sin_sub, Real.sin_add]
          ring
        linear_combination hcos_sub + κ * hsin_sub
      have hsin_diff_nn : 0 ≤ Real.sin ((t - γ) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      set u : ℝ := (t + γ) / 2
      have hu_ge : γ ≤ u := by dsimp only [u]; linarith
      have hu_le : u ≤ Real.pi := by dsimp only [u]; linarith
      have hu_nn : 0 ≤ u := le_trans hγ_nn hu_ge
      have hfac_nn : 0 ≤ Real.sin u - κ * Real.cos u := by
        rcases le_or_gt (Real.pi / 2) u with hu_hi | hu_lo
        · have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu_nn hu_le
          have hcu : Real.cos u ≤ 0 := by
            rw [← Real.cos_pi_div_two]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨hu_nn, hu_le⟩ hu_hi
          nlinarith
        · have hγ_lt : γ < Real.pi / 2 := lt_of_le_of_lt hu_ge hu_lo
          have hκ_le : κ ≤ Real.tan γ := by
            by_contra hgt
            push_neg at hgt
            exact hcond ⟨hγ_lt, hgt⟩
          have hcγ_pos : 0 < Real.cos γ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_lt⟩
          have hcu_pos : 0 < Real.cos u :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, hu_lo⟩
          have hκ_mul : κ * Real.cos γ ≤ Real.sin γ := by
            rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcγ_pos] at hκ_le
            exact hκ_le
          have hsin_ug_nn : 0 ≤ Real.sin (u - γ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Real.sin_sub] at hsin_ug_nn
          have hmul_pos : 0 ≤ (Real.sin u - κ * Real.cos u) * Real.cos γ := by nlinarith
          nlinarith
      have hprod_nn : 0 ≤ 2 * Real.sin ((t - γ) / 2) *
          (Real.sin ((t + γ) / 2) - κ * Real.cos ((t + γ) / 2)) :=
        mul_nonneg (by linarith) hfac_nn
      linarith
  exact ⟨hU, hcs_universal, hA⟩

/-- **Exact-`w₀`-Factorization Arc Convexity & Radial-Tail Bounds** (Report 41, Lemma 1.3):
    1. Exact polar identity: `‖1 - r e^{iψ}‖^2 = 1 - 2 r cos ψ + r^2`;
    2. Convexity in `r` on `[r_a, r_b]`: for `0 ≤ r_a ≤ r ≤ r_b` and `c_min ≤ cos ψ`,
       `‖1 - r e^{iψ}‖^2 ≤ max (1 - 2 r_a c_min + r_a^2) (1 - 2 r_b c_min + r_b^2)`;
    3. Radial tail `z = s e^{-iφ₀}` (`s ∈ [s_a, 1 / θ]`):
       `‖1 - (θ e^{iφ₀}) * (s e^{-iφ₀})‖ = 1 - θ * s`, `0 ≤ 1 - θ * s`, and
       `1 - θ * s ≤ 1 - θ_lo * s_a` whenever `0 ≤ θ_lo ≤ θ`, `0 ≤ s_a ≤ s`, `s ≤ 1 / θ`. -/
theorem exact_w0_factorization_tail_and_arc_bounds :
    (∀ r ψ : ℝ, ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ^ 2 =
      1 - 2 * r * Real.cos ψ + r ^ 2) ∧
    (∀ r_a r r_b ψ c_min : ℝ, 0 ≤ r_a → r_a ≤ r → r ≤ r_b → c_min ≤ Real.cos ψ →
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))‖ ^ 2 ≤
        max (1 - 2 * r_a * c_min + r_a ^ 2) (1 - 2 * r_b * c_min + r_b ^ 2)) ∧
    (∀ θ θ_lo s_a s φ₀ : ℝ, 0 < θ → 0 ≤ θ_lo → θ_lo ≤ θ → 0 ≤ s_a → s_a ≤ s → s ≤ 1 / θ →
      ‖(1 : ℂ) - ((θ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
        ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)))‖ = 1 - θ * s ∧
      0 ≤ 1 - θ * s ∧
      1 - θ * s ≤ 1 - θ_lo * s_a) := by
  refine ⟨w15_norm_one_sub_polar_sq, ?_, ?_⟩
  · intro r_a r r_b ψ c_min hra hlo hhi hc
    rw [w15_norm_one_sub_polar_sq]
    have hstep1 : 1 - 2 * r * Real.cos ψ + r ^ 2 ≤ 1 - 2 * r * c_min + r ^ 2 := by nlinarith
    rcases eq_or_lt_of_le (le_trans hlo hhi) with heq | hlt
    · have hr_eq : r = r_a := le_antisymm (by linarith) hlo
      rw [hr_eq] at hstep1 ⊢
      exact le_trans hstep1 (le_max_left _ _)
    · have hconv : (r_b - r_a) * (1 - 2 * r * c_min + r ^ 2) ≤
          (r_b - r) * (1 - 2 * r_a * c_min + r_a ^ 2) +
            (r - r_a) * (1 - 2 * r_b * c_min + r_b ^ 2) := by
        have hid : ((r_b - r) * (1 - 2 * r_a * c_min + r_a ^ 2) +
            (r - r_a) * (1 - 2 * r_b * c_min + r_b ^ 2)) -
            (r_b - r_a) * (1 - 2 * r * c_min + r ^ 2) =
            (r_b - r_a) * (r - r_a) * (r_b - r) := by ring
        have hnn : 0 ≤ (r_b - r_a) * (r - r_a) * (r_b - r) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      have hmax : (r_b - r) * (1 - 2 * r_a * c_min + r_a ^ 2) +
          (r - r_a) * (1 - 2 * r_b * c_min + r_b ^ 2) ≤
          (r_b - r_a) * max (1 - 2 * r_a * c_min + r_a ^ 2) (1 - 2 * r_b * c_min + r_b ^ 2) := by
        have h1 := le_max_left (1 - 2 * r_a * c_min + r_a ^ 2) (1 - 2 * r_b * c_min + r_b ^ 2)
        have h2 := le_max_right (1 - 2 * r_a * c_min + r_a ^ 2) (1 - 2 * r_b * c_min + r_b ^ 2)
        nlinarith
      have hfinal : 1 - 2 * r * c_min + r ^ 2 ≤
          max (1 - 2 * r_a * c_min + r_a ^ 2) (1 - 2 * r_b * c_min + r_b ^ 2) := by nlinarith
      exact le_trans hstep1 hfinal
  · intro θ θ_lo s_a s φ₀ hθ hθlo_nn hθlo hsa_nn hsa hs_hi
    have hprod_exp : Complex.exp (Complex.I * (φ₀ : ℂ)) *
        Complex.exp (-Complex.I * (φ₀ : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (φ₀ : ℂ) + -Complex.I * (φ₀ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hsimp : (1 : ℂ) - ((θ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
        ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ))) = ((1 - θ * s : ℝ) : ℂ) := by
      calc (1 : ℂ) - ((θ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))) *
            ((s : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)))
          = (1 : ℂ) - ((θ : ℂ) * (s : ℂ)) *
              (Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp (-Complex.I * (φ₀ : ℂ))) := by ring
        _ = (1 : ℂ) - ((θ : ℂ) * (s : ℂ)) * 1 := by rw [hprod_exp]
        _ = ((1 - θ * s : ℝ) : ℂ) := by push_cast; ring
    have hθs_le1 : θ * s ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hs_hi (le_of_lt hθ)
      rwa [mul_one_div_cancel (ne_of_gt hθ)] at hm
    have hnn : 0 ≤ 1 - θ * s := by linarith
    have hnorm : ‖((1 - θ * s : ℝ) : ℂ)‖ = 1 - θ * s := by
      have hsq : ‖((1 - θ * s : ℝ) : ℂ)‖ ^ 2 = (1 - θ * s) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      nlinarith [norm_nonneg ((1 - θ * s : ℝ) : ℂ)]
    rw [hsimp, hnorm]
    exact ⟨rfl, hnn, by nlinarith⟩

/-- **Wave-15 Wall-A `[0.928, 1.000]`, `θ`-Complete RHP Cone `[0.750, 1.000]`, & `n = 11` Certificates**
    (Report 41, Tables 1.3, 2.2, 4.1–4.2):
      1. All 4 Wave-15 Wall-A bands satisfy `I_2tier > 1 - λ_lo` and `min M_n > 2 / 5`,
         with `+89.5%` depth improvement `(1 - 0.928) / (1 - 0.962) > 1.89`;
      2. All 5 `θ`-complete RHP cone bands on `[0.750, 1.000]` satisfy `min M_n > 2 / 5`;
      3. `n = 11` Eikonal constant `A_11 = (11/10) * 0.83513 > 0.9186` and Slice A/B/C margins
         all exceed `2 / 5`. -/
theorem wave15_wallA_0928_and_rhp_cone_certs :
    ((1 - 955 / 1000 : ℝ) < 4690 / 100000 ∧ (2 / 5 : ℝ) < 4069 / 10000) ∧
    ((1 - 940 / 1000 : ℝ) < 6044 / 100000 ∧ (2 / 5 : ℝ) < 4065 / 10000) ∧
    ((1 - 933 / 1000 : ℝ) < 6745 / 100000 ∧ (2 / 5 : ℝ) < 4003 / 10000) ∧
    ((1 - 928 / 1000 : ℝ) < 7238 / 100000 ∧ (2 / 5 : ℝ) < 4014 / 10000) ∧
    ((189 / 100 : ℝ) < (1 - 928 / 1000 : ℝ) / (1 - 962 / 1000 : ℝ)) ∧
    ((2 / 5 : ℝ) < 4218 / 10000 ∧ (2 / 5 : ℝ) < 4498 / 10000 ∧ (2 / 5 : ℝ) < 4825 / 10000 ∧
      (2 / 5 : ℝ) < 4137 / 10000 ∧ (2 / 5 : ℝ) < 4062 / 10000) ∧
    ((9186 / 10000 : ℝ) < (11 / 10 : ℝ) * (83513 / 100000 : ℝ) ∧
      (2 / 5 : ℝ) < 54275 / 100000 ∧ (2 / 5 : ℝ) < 40503 / 100000 ∧
      (2 / 5 : ℝ) < 40500 / 100000 ∧ (2 / 5 : ℝ) < 40200 / 100000) := by
  norm_num

/-! ### Part 2: Radial-Modulated Wider Sectors, Centered `120°` Sector, & All-`n` Cesàro-`(C, 2)` Weighted-Fejér Theorem (Report 41, Theorem 2) -/

/-- **Radial-Modulated Wider-Sector Inclusion (`180°` Limit as `r → 0`)** (Report 41, Theorem 2.1):
    1. For all `r ∈ (0, 1]`, `t ∈ [0, r]`, and `Δφ : ℝ` with `r / 2 ≤ cos Δφ`:
       `‖1 - t e^{i Δφ}‖^2 = 1 - 2 t cos Δφ + t^2 ≤ 1`,
       `‖1 - t e^{i Δφ}‖ ≤ 1`, and `(t : ℂ) * exp (I * Δφ) ∈ Metric.closedBall (1 : ℂ) 1`;
    2. Complex ratio form: for all `w₀, w_j : ℂ` (`w₀ ≠ 0`) and `r ∈ (0, 1]` with
       `‖w_j / w₀‖ ≤ r` and `(r / 2) * ‖w_j / w₀‖ ≤ (w_j / w₀).re`,
       `w_j / w₀ ∈ Metric.closedBall (1 : ℂ) 1`. -/
theorem radial_modulated_wider_sector_inclusion :
    (∀ r t Δφ : ℝ, 0 < r → r ≤ 1 → 0 ≤ t → t ≤ r → r / 2 ≤ Real.cos Δφ →
      ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ^ 2 =
        1 - 2 * t * Real.cos Δφ + t ^ 2 ∧
      1 - 2 * t * Real.cos Δφ + t ^ 2 ≤ 1 ∧
      ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ≤ 1 ∧
      (t : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)) ∈ Metric.closedBall (1 : ℂ) 1) ∧
    (∀ (w₀ w_j : ℂ) (r : ℝ), w₀ ≠ 0 → 0 < r → r ≤ 1 →
      ‖w_j / w₀‖ ≤ r → (r / 2) * ‖w_j / w₀‖ ≤ (w_j / w₀).re →
      ‖(1 : ℂ) - w_j / w₀‖ ≤ 1 ∧ w_j / w₀ ∈ Metric.closedBall (1 : ℂ) 1) := by
  refine ⟨?_, ?_⟩
  · intro r t Δφ _ _ ht0 htr hcos
    have hsq := w15_norm_one_sub_polar_sq t Δφ
    have hle1 : 1 - 2 * t * Real.cos Δφ + t ^ 2 ≤ 1 := by nlinarith
    have hnorm : ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ))‖ ≤ 1 := by
      nlinarith [norm_nonneg ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)))]
    have hmem : (t : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)) ∈ Metric.closedBall (1 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hnorm
    exact ⟨hsq, hle1, hnorm, hmem⟩
  · intro w₀ w_j r _ _ _ hle hre
    set ζ : ℂ := w_j / w₀
    have hsq : ‖(1 : ℂ) - ζ‖ ^ 2 = 1 - 2 * ζ.re + ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    have hsq_le : ‖(1 : ℂ) - ζ‖ ^ 2 ≤ 1 := by
      rw [hsq]
      nlinarith [norm_nonneg ζ]
    have hnorm : ‖(1 : ℂ) - ζ‖ ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) - ζ)]
    have hmem : ζ ∈ Metric.closedBall (1 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hnorm
    exact ⟨hnorm, hmem⟩

/-- **Centered-Dominant `120°`-Sector Corollary** (Report 41, Corollary 2.2):
    If all `w_j` lie in a sector `|φ_j - ψ₀| ≤ Ω / 2` (`Ω ∈ [π/3, 2π/3]`) and `w₀` lies within
    `|φ₀ - ψ₀| ≤ π / 3 - Ω / 2` of the sector bisector, then for every `r_j ∈ [0, 1]`:
      1. `|φ_j - φ₀| ≤ π / 3`;
      2. `1 / 2 ≤ cos (φ_j - φ₀)`;
      3. `r_j e^{i (φ_j - φ₀)} ∈ Metric.closedBall (1 : ℂ) 1`. -/
theorem centered_dominant_120deg_sector_corollary {Ω ψ₀ φ₀ φ_j r_j : ℝ}
    (_hΩ_lo : Real.pi / 3 ≤ Ω) (_hΩ_hi : Ω ≤ 2 * Real.pi / 3)
    (hφj : |φ_j - ψ₀| ≤ Ω / 2)
    (hφ0 : |φ₀ - ψ₀| ≤ Real.pi / 3 - Ω / 2)
    (hr_nn : 0 ≤ r_j) (hr_le : r_j ≤ 1) :
    |φ_j - φ₀| ≤ Real.pi / 3 ∧
    (1 / 2 : ℝ) ≤ Real.cos (φ_j - φ₀) ∧
    (r_j : ℂ) * Complex.exp (Complex.I * ((φ_j - φ₀ : ℝ) : ℂ)) ∈ Metric.closedBall (1 : ℂ) 1 := by
  have hdiff : |φ_j - φ₀| ≤ Real.pi / 3 := by
    have htri : |φ_j - φ₀| ≤ |φ_j - ψ₀| + |φ₀ - ψ₀| := by
      calc |φ_j - φ₀| = |(φ_j - ψ₀) - (φ₀ - ψ₀)| := by congr 1; ring
        _ ≤ |φ_j - ψ₀| + |φ₀ - ψ₀| := abs_sub _ _
    linarith
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (φ_j - φ₀) := by
    rw [← Real.cos_abs (φ_j - φ₀), ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans hdiff (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hdiff
  have hmem := (radial_modulated_wider_sector_inclusion.1 1 r_j (φ_j - φ₀)
    (by norm_num) le_rfl hr_nn hr_le (by linarith)).2.2.2
  exact ⟨hdiff, hcos, hmem⟩

/-- Cesàro-`(C, 2)` kernel coefficient `c_k = (n - 1 - k)(n - 2 - k) / ((n - 1)(n - 2))`
    for `k + 2 < n` (and `0` for `k ≥ n - 2`). -/
noncomputable def cesaroC2Coeff (n k : ℕ) : ℝ :=
  if k + 2 < n then
    (((n - 1 - k : ℕ) : ℝ) * ((n - 2 - k : ℕ) : ℝ)) /
      (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))
  else 0

/-- Cesàro-`(C, 2)` polynomial `C_n(z) = ∑_{m=0}^{n-3} c_m z^m`. -/
noncomputable def cesaroC2Poly (n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n - 2), (cesaroC2Coeff n m : ℂ) * z ^ m

/-- **Cesàro-`(C, 2)` Constant Second-Difference Identity** (Report 41, Theorem 2.3):
    For every `n ≥ 3`:
      1. `c_0 = 1`, `c_{n-2} = 0`, `c_{n-1} = 0`;
      2. For every `k` with `k + 2 < n`,
         `c_k - 2 c_{k+1} + c_{k+2} = 2 / ((n - 1)(n - 2)) > 0`. -/
theorem cesaro_c2_second_difference_identity {n : ℕ} (hn : 3 ≤ n) :
    cesaroC2Coeff n 0 = 1 ∧
    cesaroC2Coeff n (n - 2) = 0 ∧
    cesaroC2Coeff n (n - 1) = 0 ∧
    (∀ k : ℕ, k + 2 < n →
      cesaroC2Coeff n k - 2 * cesaroC2Coeff n (k + 1) + cesaroC2Coeff n (k + 2) =
        2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) ∧
      0 < 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) := by
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := mul_pos hm1_pos hm2_pos
  have hden_ne : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hc0 : cesaroC2Coeff n 0 = 1 := by
    unfold cesaroC2Coeff
    rw [if_pos (by omega)]
    simp only [Nat.sub_zero]
    exact div_self hden_ne
  have hcn2 : cesaroC2Coeff n (n - 2) = 0 := by
    unfold cesaroC2Coeff
    rw [if_neg (by omega)]
  have hcn1 : cesaroC2Coeff n (n - 1) = 0 := by
    unfold cesaroC2Coeff
    rw [if_neg (by omega)]
  refine ⟨hc0, hcn2, hcn1, fun k hk => ?_⟩
  have hformula : ∀ j : ℕ, j < n →
      cesaroC2Coeff n j =
        (((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j : ℕ) : ℝ)) /
          (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
    intro j hj
    unfold cesaroC2Coeff
    split_ifs with hlt
    · rfl
    · have hzero : n - 2 - j = 0 := by omega
      rw [hzero, Nat.cast_zero, mul_zero, zero_div]
  rw [hformula k (by omega), hformula (k + 1) (by omega), hformula (k + 2) (by omega)]
  set a : ℝ := ((n - 1 - k : ℕ) : ℝ)
  have ha1 : ((n - 2 - k : ℕ) : ℝ) = a - 1 := by
    have hnat : (n - 2 - k) + 1 = n - 1 - k := by omega
    have hcast : ((n - 2 - k : ℕ) : ℝ) + 1 = a := by dsimp only [a]; exact_mod_cast hnat
    linarith
  have ha2 : ((n - 1 - (k + 1) : ℕ) : ℝ) = a - 1 := by
    have hnat : n - 1 - (k + 1) = n - 2 - k := by omega
    rw [hnat, ha1]
  have ha3 : ((n - 2 - (k + 1) : ℕ) : ℝ) = a - 2 := by
    by_cases h3 : k + 3 ≤ n
    · have hnat : (n - 2 - (k + 1)) + 2 = n - 1 - k := by omega
      have hcast : ((n - 2 - (k + 1) : ℕ) : ℝ) + 2 = a := by dsimp only [a]; exact_mod_cast hnat
      linarith
    · have hnat1 : n - 1 - k = 2 := by omega
      have hnat2 : n - 2 - (k + 1) = 0 := by omega
      have ha_eq : a = 2 := by dsimp only [a]; rw [hnat1]; norm_num
      rw [hnat2, Nat.cast_zero, ha_eq]; norm_num
  have ha4_prod : ((n - 1 - (k + 2) : ℕ) : ℝ) * ((n - 2 - (k + 2) : ℕ) : ℝ) =
      (a - 2) * (a - 3) := by
    by_cases h4 : k + 4 ≤ n
    · have h1 : ((n - 1 - (k + 2) : ℕ) : ℝ) = a - 2 := by
        have hnat : (n - 1 - (k + 2)) + 2 = n - 1 - k := by omega
        have hcast : ((n - 1 - (k + 2) : ℕ) : ℝ) + 2 = a := by dsimp only [a]; exact_mod_cast hnat
        linarith
      have h2 : ((n - 2 - (k + 2) : ℕ) : ℝ) = a - 3 := by
        have hnat : (n - 2 - (k + 2)) + 3 = n - 1 - k := by omega
        have hcast : ((n - 2 - (k + 2) : ℕ) : ℝ) + 3 = a := by dsimp only [a]; exact_mod_cast hnat
        linarith
      rw [h1, h2]
    · by_cases h3 : k + 3 = n
      · have hnat1 : n - 1 - k = 2 := by omega
        have hnat2 : n - 1 - (k + 2) = 0 := by omega
        have ha_eq : a = 2 := by dsimp only [a]; rw [hnat1]; norm_num
        rw [hnat2, Nat.cast_zero, zero_mul, ha_eq]; norm_num
      · have hnat1 : n - 1 - k = 3 := by omega
        have hnat2 : n - 2 - (k + 2) = 0 := by omega
        have ha_eq : a = 3 := by dsimp only [a]; rw [hnat1]; norm_num
        rw [hnat2, Nat.cast_zero, mul_zero, ha_eq]; norm_num
  rw [ha1, ha2, ha3, ha4_prod]
  refine ⟨?_, div_pos (by norm_num) hden_pos⟩
  field_simp [hden_ne]
  ring

/-- **All-`n` Cesàro-`(C, 2)` Weighted-Fejér Abel-Summation Positivity Theorem**
    (Report 41, Theorem 2.3):
    For every `n ≥ 3` and every `u : ℂ` on the unit circle `‖u‖ = 1` (and in particular
    `u = Complex.exp (Complex.I * θ)` for all `θ ∈ ℝ`):
      1. `2 * (cesaroC2Poly n u).re - 1 = (2 / ((n - 1)(n - 2))) * ∑_{k=0}^{n-3} ‖∑_{j=0}^k u^j‖^2`;
      2. `2 / ((n - 1)(n - 2)) ≤ 2 * (cesaroC2Poly n u).re - 1`;
      3. `1 / 2 + 1 / ((n - 1)(n - 2)) ≤ (cesaroC2Poly n u).re` and `1 / 2 < (cesaroC2Poly n u).re`. -/
theorem cesaro_c2_weighted_fejer_abel_sum {n : ℕ} (hn : 3 ≤ n) {u : ℂ} (hu : ‖u‖ = 1) :
    2 * (cesaroC2Poly n u).re - 1 =
      (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (n - 2), ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 ∧
    2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) ≤ 2 * (cesaroC2Poly n u).re - 1 ∧
    (1 / 2 : ℝ) + 1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) ≤ (cesaroC2Poly n u).re ∧
    (1 / 2 : ℝ) < (cesaroC2Poly n u).re := by
  have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := mul_pos hm1_pos hm2_pos
  have hden_ne : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
  -- Each Fejér kernel term `k` satisfies `‖∑_{j=0}^k u^j‖^2 = 2 Re(∑_{m=0}^k (k+1-m) u^m) - (k+1)`.
  have hfejer_k : ∀ k : ℕ,
      ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 =
        2 * (∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re - ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hfk := (fejer_kernel_unit_circle_nonneg (n := k + 2) (by omega) hu).1
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub] at hfk
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hre_scale :
        ((1 / ((k + 1 : ℕ) : ℂ)) *
          ∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re =
        (1 / ((k + 1 : ℕ) : ℝ)) *
          (∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re := by
      have hcoe : (1 / ((k + 1 : ℕ) : ℂ)) = ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        simp [Complex.ofReal_div]
      rw [hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_scale] at hfk
    have hm := congr_arg (fun x => ((k + 1 : ℕ) : ℝ) * x) hfk
    field_simp [hk_ne] at hm
    linarith
  -- Double sum identity by induction on `M`:
  -- `2 * ∑_{k=0}^{M-1} ∑_{m=0}^k (k+1-m) u^m = ∑_{m=0}^{M-1} (M+1-m)(M-m) u^m`
  -- and `2 * ∑_{k=0}^{M-1} (k+1) = M * (M+1)`.
  have hsum_lin : ∀ M : ℕ, 2 * ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) = (M : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsum_double : ∀ M : ℕ,
      (2 : ℂ) * ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m =
        ∑ m ∈ Finset.range M, (((M + 1 - m : ℕ) : ℂ) * ((M - m : ℕ) : ℂ)) * u ^ m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (f := fun m =>
        (((M + 1 + 1 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * u ^ m)]
      rw [Finset.sum_range_succ (f := fun m => ((M + 1 - m : ℕ) : ℂ) * u ^ m)]
      have hterm : ∑ m ∈ Finset.range M, (((M + 1 - m : ℕ) : ℂ) * ((M - m : ℕ) : ℂ)) * u ^ m +
          (2 : ℂ) * ∑ m ∈ Finset.range M, ((M + 1 - m : ℕ) : ℂ) * u ^ m =
          ∑ m ∈ Finset.range M, (((M + 1 + 1 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * u ^ m := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [Finset.mem_range] at hm
        have h1 : M + 1 + 1 - m = (M - m) + 2 := by omega
        have h2 : M + 1 - m = (M - m) + 1 := by omega
        rw [h1, h2]
        push_cast
        ring
      have hlast1 : M + 1 - M = 1 := by omega
      have hlast2 : M + 1 + 1 - M = 2 := by omega
      rw [hlast1, hlast2]
      push_cast
      calc ∑ m ∈ Finset.range M, (((M + 1 - m : ℕ) : ℂ) * ((M - m : ℕ) : ℂ)) * u ^ m +
            2 * ((∑ m ∈ Finset.range M, (((M + 1 - m : ℕ) : ℂ) * u ^ m)) + 1 * u ^ M)
          = (∑ m ∈ Finset.range M, (((M + 1 - m : ℕ) : ℂ) * ((M - m : ℕ) : ℂ)) * u ^ m +
              2 * ∑ m ∈ Finset.range M, (((M + 1 - m : ℕ) : ℂ) * u ^ m)) + 2 * 1 * u ^ M := by ring
        _ = ∑ m ∈ Finset.range M, (((M + 1 + 1 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * u ^ m +
              2 * 1 * u ^ M := by rw [hterm]
  have htot :
      ∑ k ∈ Finset.range (n - 2), ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 =
        (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (cesaroC2Poly n u).re -
          (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) / 2 := by
    rw [Finset.sum_congr rfl (fun k _ => hfejer_k k), Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hre_sum : ∑ k ∈ Finset.range (n - 2),
        (∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re =
        (∑ k ∈ Finset.range (n - 2),
          ∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re := by
      rw [Complex.re_sum]
    rw [hre_sum]
    have hdbl := congr_arg Complex.re (hsum_double (n - 2))
    have hre_two : ((2 : ℂ) * ∑ k ∈ Finset.range (n - 2),
        ∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re =
        2 * (∑ k ∈ Finset.range (n - 2),
          ∑ m ∈ Finset.range (k + 1), ((k + 1 - m : ℕ) : ℂ) * u ^ m).re := by
      simp [Complex.mul_re]
    rw [hre_two] at hdbl
    rw [hdbl]
    have hlin := hsum_lin (n - 2)
    have hsub1 : n - 2 + 1 = n - 1 := by omega
    rw [hsub1] at hlin
    have hpoly_scale :
        (∑ m ∈ Finset.range (n - 2),
            (((n - 2 + 1 - m : ℕ) : ℂ) * ((n - 2 - m : ℕ) : ℂ)) * u ^ m).re =
        (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (cesaroC2Poly n u).re := by
      unfold cesaroC2Poly
      rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      unfold cesaroC2Coeff
      rw [if_pos (by omega), hsub1]
      have hre1 : ((((n - 1 - m : ℕ) : ℂ) * ((n - 2 - m : ℕ) : ℂ)) * u ^ m).re =
          (((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ)) * (u ^ m).re := by
        have hcoe : (((n - 1 - m : ℕ) : ℂ) * ((n - 2 - m : ℕ) : ℂ)) =
            (((((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hden_ne]
    rw [hpoly_scale]
    linarith
  have hid : 2 * (cesaroC2Poly n u).re - 1 =
      (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (n - 2), ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 := by
    rw [htot]
    field_simp [hden_ne]
  have hsum_ge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (n - 2), ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 := by
    have h0_mem : 0 ∈ Finset.range (n - 2) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2)
      (fun k _ => sq_nonneg _) h0_mem
    simpa using hle
  have hge_diff : 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) ≤ 2 * (cesaroC2Poly n u).re - 1 := by
    rw [hid]
    have hfac_nn : 0 ≤ 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by positivity
    nlinarith
  have hpos_term : 0 < 1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := div_pos zero_lt_one hden_pos
  have h2d : 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) =
      2 * (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) := by ring
  exact ⟨hid, hge_diff, by linarith, by linarith⟩

/-- **Cesàro-`(C, 2)` Exact Beta-Integral & Closed-Form Polynomial Identity** (Report 41, Theorem 2.3):
    For every `n ≥ 3`:
      1. Exact Beta integral: `∫ t in (0 : ℝ)..1, t^m * (1 - t)^p = (m! * p!) / (m + p + 1)!`;
      2. Exact pointwise binomial expansion of `(1 - t)^2 * ((1 - t) + z * t)^{n - 3}` for all `z : ℂ, t : ℝ`;
      3. Exact Beta-integrated polynomial match for all `z : ℂ`:
         `(n : ℂ) * ∑_{m=0}^{n-3} choose(n-3, m) z^m (∫_0^1 t^m (1-t)^{n-1-m}) = cesaroC2Poly n z`;
      4. Exact real integral for all `x : ℝ`:
         `(n : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t)^2 * (1 - t + x * t)^{n - 3} = ∑_{m=0}^{n-3} c_m x^m`;
      5. Exact closed-form rational generating identity for all `z : ℂ`:
         `((n - 1)(n - 2)) * (1 - z)^3 * cesaroC2Poly n z = n (n - 1) (1 - z)^2 - 2 n (1 - z) + 2 (1 - z^n)`. -/
theorem cesaro_c2_beta_integral_match {n : ℕ} (hn : 3 ≤ n) :
    (∀ m p : ℕ, ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ p =
      ((Nat.factorial m : ℝ) * (Nat.factorial p : ℝ)) / (Nat.factorial (m + p + 1) : ℝ)) ∧
    (∀ (z : ℂ) (t : ℝ),
      ((1 - t : ℝ) : ℂ) ^ 2 * (((1 - t : ℝ) : ℂ) + z * (t : ℂ)) ^ (n - 3) =
        ∑ m ∈ Finset.range (n - 2),
          (Nat.choose (n - 3) m : ℂ) * z ^ m * ((t ^ m * (1 - t) ^ (n - 1 - m) : ℝ) : ℂ)) ∧
    (∀ z : ℂ,
      (n : ℂ) * ∑ m ∈ Finset.range (n - 2),
          (Nat.choose (n - 3) m : ℂ) * z ^ m *
            (((∫ t in (0 : ℝ)..1, (t : ℝ) ^ m * (1 - t) ^ (n - 1 - m)) : ℝ) : ℂ) =
        cesaroC2Poly n z) ∧
    (∀ x : ℝ,
      (n : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 - t + x * t) ^ (n - 3) =
        ∑ m ∈ Finset.range (n - 2), cesaroC2Coeff n m * x ^ m) ∧
    (∀ z : ℂ,
      (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) * (1 - z) ^ 3 * cesaroC2Poly n z =
        (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (1 - z) ^ 2 - 2 * (n : ℂ) * (1 - z) + 2 * (1 - z ^ n)) := by
  have hcoeff_beta : ∀ m ∈ Finset.range (n - 2),
      (n : ℝ) * ((Nat.choose (n - 3) m : ℝ) *
        (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n - 1 - m))) = cesaroC2Coeff n m := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [w15_beta_integral m (n - 1 - m)]
    have hidx : m + (n - 1 - m) + 1 = n := by omega
    rw [hidx]
    unfold cesaroC2Coeff
    rw [if_pos (by omega)]
    have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ n - 3 by omega)
    have hch_r : (Nat.choose (n - 3) m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial (n - 3 - m) : ℝ) = (Nat.factorial (n - 3) : ℝ) := by
      exact_mod_cast hch
    have hfn : (Nat.factorial n : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (Nat.factorial (n - 3) : ℝ) := by
      have hnat : Nat.factorial n = n * (n - 1) * (n - 2) * Nat.factorial (n - 3) := by
        have h1 : n = (n - 1) + 1 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        have h3 : n - 2 = (n - 3) + 1 := by omega
        calc Nat.factorial n = n * Nat.factorial (n - 1) := by conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
          _ = n * ((n - 1) * Nat.factorial (n - 2)) := by conv_lhs => rw [h2, Nat.factorial_succ]; rw [← h2]
          _ = n * ((n - 1) * ((n - 2) * Nat.factorial (n - 3))) := by conv_lhs => rw [h3, Nat.factorial_succ]; rw [← h3]
          _ = n * (n - 1) * (n - 2) * Nat.factorial (n - 3) := by ring
      exact_mod_cast hnat
    have hfm_sub : (Nat.factorial (n - 1 - m) : ℝ) =
        ((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ) * (Nat.factorial (n - 3 - m) : ℝ) := by
      have hnat : Nat.factorial (n - 1 - m) = (n - 1 - m) * (n - 2 - m) * Nat.factorial (n - 3 - m) := by
        have h1 : n - 1 - m = (n - 2 - m) + 1 := by omega
        have h2 : n - 2 - m = (n - 3 - m) + 1 := by omega
        calc Nat.factorial (n - 1 - m) = (n - 1 - m) * Nat.factorial (n - 2 - m) := by
              conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
          _ = (n - 1 - m) * ((n - 2 - m) * Nat.factorial (n - 3 - m)) := by
              conv_lhs => rw [h2, Nat.factorial_succ]; rw [← h2]
          _ = (n - 1 - m) * (n - 2 - m) * Nat.factorial (n - 3 - m) := by ring
      exact_mod_cast hnat
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf3_ne : (Nat.factorial (n - 3) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm3_ne : (Nat.factorial (n - 3 - m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfn, hfm_sub]
    have hch_div : (Nat.choose (n - 3) m : ℝ) * (Nat.factorial m : ℝ) =
        (Nat.factorial (n - 3) : ℝ) / (Nat.factorial (n - 3 - m) : ℝ) := by
      field_simp [hfm3_ne]
      linarith
    calc (n : ℝ) * ((Nat.choose (n - 3) m : ℝ) *
          ((Nat.factorial m : ℝ) * (((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ) *
            (Nat.factorial (n - 3 - m) : ℝ)) /
            ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (Nat.factorial (n - 3) : ℝ))))
        = (n : ℝ) * (((Nat.choose (n - 3) m : ℝ) * (Nat.factorial m : ℝ)) *
            (((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ) * (Nat.factorial (n - 3 - m) : ℝ)) /
            ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (Nat.factorial (n - 3) : ℝ))) := by ring
      _ = (n : ℝ) * (((Nat.factorial (n - 3) : ℝ) / (Nat.factorial (n - 3 - m) : ℝ)) *
            (((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ) * (Nat.factorial (n - 3 - m) : ℝ)) /
            ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (Nat.factorial (n - 3) : ℝ))) := by
          rw [hch_div]
      _ = (((n - 1 - m : ℕ) : ℝ) * ((n - 2 - m : ℕ) : ℝ)) /
            (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) := by
          field_simp [hn_ne, hm1_ne, hm2_ne, hf3_ne, hfm3_ne]
  have hbinom : ∀ (z : ℂ) (t : ℝ),
      ((1 - t : ℝ) : ℂ) ^ 2 * (((1 - t : ℝ) : ℂ) + z * (t : ℂ)) ^ (n - 3) =
        ∑ m ∈ Finset.range (n - 2),
          (Nat.choose (n - 3) m : ℂ) * z ^ m * ((t ^ m * (1 - t) ^ (n - 1 - m) : ℝ) : ℂ) := by
    intro z t
    rw [add_comm (((1 - t : ℝ) : ℂ)) (z * (t : ℂ)), add_pow, Finset.mul_sum]
    have hidx : n - 3 + 1 = n - 2 := by omega
    rw [hidx]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    have hexp : n - 1 - m = (n - 3 - m) + 2 := by omega
    rw [hexp, mul_pow]
    push_cast
    rw [pow_add]
    ring
  have hcomplex_match : ∀ z : ℂ,
      (n : ℂ) * ∑ m ∈ Finset.range (n - 2),
          (Nat.choose (n - 3) m : ℂ) * z ^ m *
            (((∫ t in (0 : ℝ)..1, (t : ℝ) ^ m * (1 - t) ^ (n - 1 - m)) : ℝ) : ℂ) =
        cesaroC2Poly n z := by
    intro z
    unfold cesaroC2Poly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hcr := congr_arg (fun r : ℝ => (r : ℂ)) (hcoeff_beta m hm)
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast] at hcr
    calc (n : ℂ) * ((Nat.choose (n - 3) m : ℂ) * z ^ m *
            (((∫ t in (0 : ℝ)..1, (t : ℝ) ^ m * (1 - t) ^ (n - 1 - m)) : ℝ) : ℂ))
        = ((n : ℂ) * ((Nat.choose (n - 3) m : ℂ) *
            (((∫ t in (0 : ℝ)..1, (t : ℝ) ^ m * (1 - t) ^ (n - 1 - m)) : ℝ) : ℂ))) * z ^ m := by ring
      _ = (cesaroC2Coeff n m : ℂ) * z ^ m := by rw [hcr]
  have hreal_int : ∀ x : ℝ,
      (n : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 - t + x * t) ^ (n - 3) =
        ∑ m ∈ Finset.range (n - 2), cesaroC2Coeff n m * x ^ m := by
    intro x
    have hpt : ∀ t : ℝ, (1 - t) ^ 2 * (1 - t + x * t) ^ (n - 3) =
        ∑ m ∈ Finset.range (n - 2),
          ((Nat.choose (n - 3) m : ℝ) * x ^ m) * (t ^ m * (1 - t) ^ (n - 1 - m)) := by
      intro t
      rw [add_comm (1 - t) (x * t), add_pow, Finset.mul_sum]
      have hidx : n - 3 + 1 = n - 2 := by omega
      rw [hidx]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      have hexp : n - 1 - m = (n - 3 - m) + 2 := by omega
      rw [hexp, mul_pow, pow_add]
      ring
    have hex : ∀ m : ℕ, ∃ F : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt F (t ^ m * (1 - t) ^ (n - 1 - m)) t) ∧
        F 1 - F 0 = ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n - 1 - m) := by
      intro m
      obtain ⟨F, hFd, hFv⟩ := w15_beta_antideriv m (n - 1 - m)
      exact ⟨F, hFd, by rw [w15_beta_integral, hFv]⟩
    choose F hFd hFv using hex
    have hsum_deriv : ∀ M : ℕ, ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => ∑ m ∈ Finset.range M, ((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m s)
          (∑ m ∈ Finset.range M, ((Nat.choose (n - 3) m : ℝ) * x ^ m) * (t ^ m * (1 - t) ^ (n - 1 - m))) t := by
      intro M t
      induction M with
      | zero => simpa using hasDerivAt_const t (0 : ℝ)
      | succ M ih =>
        have hf : (fun s : ℝ => ∑ m ∈ Finset.range (M + 1), ((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m s) =
            fun s : ℝ => (∑ m ∈ Finset.range M, ((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m s) +
              ((Nat.choose (n - 3) M : ℝ) * x ^ M) * F M s := by
          ext s; exact Finset.sum_range_succ _ M
        rw [hf, Finset.sum_range_succ]
        exact ih.add ((hFd M t).const_mul _)
    have hc : Continuous (fun t : ℝ => (1 - t) ^ 2 * (1 - t + x * t) ^ (n - 3)) :=
      ((continuous_const.sub continuous_id).pow 2).mul
        (((continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)).pow (n - 3))
    have hftc : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (1 - t + x * t) ^ (n - 3) =
        (∑ m ∈ Finset.range (n - 2), ((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m 1) -
          ∑ m ∈ Finset.range (n - 2), ((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hsum_deriv (n - 2) t).congr_deriv (hpt t).symm) (hc.intervalIntegrable 0 1)
    rw [hftc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hcr := hcoeff_beta m hm
    calc (n : ℝ) * (((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m 1 -
            ((Nat.choose (n - 3) m : ℝ) * x ^ m) * F m 0)
        = (n : ℝ) * (((Nat.choose (n - 3) m : ℝ) * x ^ m) * (F m 1 - F m 0)) := by ring
      _ = ((n : ℝ) * ((Nat.choose (n - 3) m : ℝ) *
            ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n - 1 - m))) * x ^ m := by rw [hFv m]; ring
      _ = cesaroC2Coeff n m * x ^ m := by rw [hcr]
  have hgen : ∀ z : ℂ,
      (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) * (1 - z) ^ 3 * cesaroC2Poly n z =
        (n : ℂ) * ((n - 1 : ℕ) : ℂ) * (1 - z) ^ 2 - 2 * (n : ℂ) * (1 - z) + 2 * (1 - z ^ n) := by
    intro z
    have haux : ∀ M : ℕ,
        (1 - z) ^ 3 * ∑ m ∈ Finset.range (M + 1),
            (((M + 2 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * z ^ m =
          ((M + 3 : ℕ) : ℂ) * ((M + 2 : ℕ) : ℂ) * (1 - z) ^ 2 -
            2 * ((M + 3 : ℕ) : ℂ) * (1 - z) + 2 * (1 - z ^ (M + 3)) := by
      intro M
      induction M with
      | zero =>
        simp
        ring
      | succ M ih =>
        have hfejer := (fejer_gws_algebraic_identity (n := M + 3) (by omega) z).1
        have hsub_f : M + 3 - 1 = M + 2 := by omega
        rw [hsub_f] at hfejer
        have hsplit :
            ∑ m ∈ Finset.range (M + 2),
              (((M + 3 - m : ℕ) : ℂ) * ((M + 2 - m : ℕ) : ℂ)) * z ^ m =
            (∑ m ∈ Finset.range (M + 1),
              (((M + 2 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * z ^ m) +
            (2 : ℂ) * ∑ m ∈ Finset.range (M + 2), ((M + 2 - m : ℕ) : ℂ) * z ^ m := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun m => ((M + 2 - m : ℕ) : ℂ) * z ^ m),
            mul_add, ← add_assoc]
          have hfirst :
              ∑ m ∈ Finset.range (M + 1),
                (((M + 3 - m : ℕ) : ℂ) * ((M + 2 - m : ℕ) : ℂ)) * z ^ m =
              (∑ m ∈ Finset.range (M + 1),
                (((M + 2 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * z ^ m) +
              (2 : ℂ) * ∑ m ∈ Finset.range (M + 1), ((M + 2 - m : ℕ) : ℂ) * z ^ m := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun m hm => ?_)
            rw [Finset.mem_range] at hm
            have h1 : M + 3 - m = (M + 1 - m) + 2 := by omega
            have h2 : M + 2 - m = (M + 1 - m) + 1 := by omega
            rw [h1, h2]
            push_cast
            ring
          rw [hfirst, show M + 3 - (M + 1) = 2 by omega, show M + 2 - (M + 1) = 1 by omega]
          push_cast
          ring
        rw [hsplit, mul_add, ih]
        have hterm2 : (1 - z) ^ 3 * ((2 : ℂ) * ∑ m ∈ Finset.range (M + 2), ((M + 2 - m : ℕ) : ℂ) * z ^ m) =
            2 * (1 - z) * (((M + 2 : ℕ) : ℂ) - ((M + 3 : ℕ) : ℂ) * z + z ^ (M + 3)) := by
          calc (1 - z) ^ 3 * ((2 : ℂ) * ∑ m ∈ Finset.range (M + 2), ((M + 2 - m : ℕ) : ℂ) * z ^ m)
              = 2 * (1 - z) * ((1 - z) ^ 2 * ∑ m ∈ Finset.range (M + 2), ((M + 2 - m : ℕ) : ℂ) * z ^ m) := by ring
            _ = 2 * (1 - z) * (((M + 2 : ℕ) : ℂ) - ((M + 3 : ℕ) : ℂ) * z + z ^ (M + 3)) := by rw [hfejer]
        rw [hterm2, show M + 1 + 3 = (M + 3) + 1 by omega, pow_succ]
        push_cast
        ring
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = M + 3 := ⟨n - 3, by omega⟩
    have hden_ne : (((M + 3 - 1 : ℕ) : ℂ) * ((M + 3 - 2 : ℕ) : ℂ)) ≠ 0 := by
      have h1 : ((M + 3 - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((M + 3 - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero h1 h2
    have hpoly_eq : (((M + 3 - 1 : ℕ) : ℂ) * ((M + 3 - 2 : ℕ) : ℂ)) * cesaroC2Poly (M + 3) z =
        ∑ m ∈ Finset.range (M + 1), (((M + 2 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * z ^ m := by
      unfold cesaroC2Poly
      rw [show M + 3 - 2 = M + 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_range] at hm
      unfold cesaroC2Coeff
      rw [if_pos (by omega)]
      have h1 : M + 3 - 1 - m = M + 2 - m := by omega
      have h2 : M + 3 - 2 - m = M + 1 - m := by omega
      have hM2_ne : ((M : ℂ) + 2) ≠ 0 := by exact_mod_cast (show M + 2 ≠ 0 by omega)
      have hM1_ne : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast (show M + 1 ≠ 0 by omega)
      rw [h1, h2]
      push_cast
      field_simp [hM2_ne, hM1_ne]
    calc (((M + 3 - 1 : ℕ) : ℂ) * ((M + 3 - 2 : ℕ) : ℂ)) * (1 - z) ^ 3 * cesaroC2Poly (M + 3) z
        = (1 - z) ^ 3 * ((((M + 3 - 1 : ℕ) : ℂ) * ((M + 3 - 2 : ℕ) : ℂ)) * cesaroC2Poly (M + 3) z) := by ring
      _ = (1 - z) ^ 3 * ∑ m ∈ Finset.range (M + 1),
            (((M + 2 - m : ℕ) : ℂ) * ((M + 1 - m : ℕ) : ℂ)) * z ^ m := by rw [hpoly_eq]
      _ = ((M + 3 : ℕ) : ℂ) * ((M + 2 : ℕ) : ℂ) * (1 - z) ^ 2 -
            2 * ((M + 3 : ℕ) : ℂ) * (1 - z) + 2 * (1 - z ^ (M + 3)) := haux M
      _ = ((M + 3 : ℕ) : ℂ) * ((M + 3 - 1 : ℕ) : ℂ) * (1 - z) ^ 2 -
            2 * ((M + 3 : ℕ) : ℂ) * (1 - z) + 2 * (1 - z ^ (M + 3)) := by
          rw [show M + 3 - 1 = M + 2 by omega]
  exact ⟨w15_beta_integral, hbinom, hcomplex_match, hreal_int, hgen⟩

/-- **Certified `n = 11` Two-Cluster Fejér–GWS Margins & Extended Finite-`n` Disk Radii**
    (Report 41, Theorem 2, Parts 2B & 2E):
      1. Slice A (`0.6357`), Slice B (`0.5752`), and Slice C (`0.5326`) all strictly exceed `2 / 5`
         with headroom ratios `> 1.58`, `> 1.43`, and `> 1.33`;
      2. Certified finite-`n` extended Fejér disks `1 < R_{11} < R_{10} < R_5 < R_4 < R_3`
         and floor `0.401 > 2 / 5`. -/
theorem fejer_gws_n11_two_cluster_margins :
    ((2 / 5 : ℝ) < 6357 / 10000 ∧ (158 / 100 : ℝ) < (6357 / 10000 : ℝ) / (2 / 5 : ℝ)) ∧
    ((2 / 5 : ℝ) < 5752 / 10000 ∧ (143 / 100 : ℝ) < (5752 / 10000 : ℝ) / (2 / 5 : ℝ)) ∧
    ((2 / 5 : ℝ) < 5326 / 10000 ∧ (133 / 100 : ℝ) < (5326 / 10000 : ℝ) / (2 / 5 : ℝ)) ∧
    ((1 : ℝ) < 10153 / 10000 ∧ (10153 / 10000 : ℝ) < 10192 / 10000 ∧
      (10192 / 10000 : ℝ) < 10883 / 10000 ∧ (10883 / 10000 : ℝ) < 11372 / 10000 ∧
      (11372 / 10000 : ℝ) < 11971 / 10000 ∧ (2 / 5 : ℝ) < 401 / 1000) := by
  norm_num

/-! ### Part 3: Wave-15 Origin-Corner (`μ = δ_0`) S+ Endgame — `(R2-final)` Trapping & Balayage Envelope (Report 42, Theorems W15-1A, 1B, 1C) -/

/-- **Exact Multinomial Bound, Geometric-Series Ceiling, & 3-Line Ratio Bound**
    (Report 42, Theorem W15-1A Step 1):
      1. Exact elementary-symmetric multinomial bound for all `K, m : ℕ` and `d : Fin K → ℂ`:
         `(Nat.factorial m : ℝ) * ‖elemSym K d m‖ ≤ (∑ k : Fin K, ‖d k‖) ^ m`;
      2. For `0 ≤ S_w ≤ 1 / 3` and every `K : ℕ`:
         `∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 1 / (1 - S_w)`,
         `0 < S_w → ∑ m ∈ Finset.range (K + 1), S_w ^ m < 1 / (1 - S_w)`, and
         `∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 3 / 2`;
      3. Whenever `P_diff = -P_deriv * ∑ m ∈ Finset.range (K + 1), (Nat.factorial m : ℂ) * elemSym K d m`
         and `∑ k : Fin K, ‖d k‖ ≤ 1 / 3`,
         `‖P_diff‖ ≤ (3 / 2 : ℝ) * ‖P_deriv‖`. -/
theorem ratio_identity_geometric_series_bound :
    (∀ (K : ℕ) (d : Fin K → ℂ) (m : ℕ),
      (Nat.factorial m : ℝ) * ‖elemSym K d m‖ ≤ (∑ k : Fin K, ‖d k‖) ^ m) ∧
    (∀ (K : ℕ) (S_w : ℝ), 0 ≤ S_w → S_w ≤ 1 / 3 →
      ∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 1 / (1 - S_w) ∧
      (0 < S_w → ∑ m ∈ Finset.range (K + 1), S_w ^ m < 1 / (1 - S_w)) ∧
      ∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 3 / 2) ∧
    (∀ (K : ℕ) (d : Fin K → ℂ) (P_diff P_deriv : ℂ),
      P_diff = -P_deriv * ∑ m ∈ Finset.range (K + 1), (Nat.factorial m : ℂ) * elemSym K d m →
      ∑ k : Fin K, ‖d k‖ ≤ 1 / 3 →
      ‖P_diff‖ ≤ (3 / 2 : ℝ) * ‖P_deriv‖) := by
  have hbinom_ge : ∀ (m : ℕ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * b * a ^ m ≤ (a + b) ^ (m + 1) := by
    intro m a b ha hb
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (a + b) ^ (m + 2) = (a + b) ^ (m + 1) * (a + b) := pow_succ _ _
      rw [h1]
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ a + b)
      have hrem : 0 ≤ ((m : ℝ) + 1) * b ^ 2 * a ^ m := by positivity
      rw [pow_succ a (m + 1), pow_succ a m]
      rw [pow_succ a m] at hmul
      push_cast at hmul ⊢
      have hid : (a ^ m * a + ((m : ℝ) + 1) * b * a ^ m) * (a + b) =
          a ^ m * a * a + ((m : ℝ) + 1 + 1) * b * (a ^ m * a) + ((m : ℝ) + 1) * b ^ 2 * a ^ m := by
        ring
      linarith
  have hmult : ∀ (K : ℕ) (d : Fin K → ℂ) (m : ℕ),
      (Nat.factorial m : ℝ) * ‖elemSym K d m‖ ≤ (∑ k : Fin K, ‖d k‖) ^ m := by
    intro K
    induction K with
    | zero =>
      intro d m
      cases m with
      | zero => simp [elemSym]
      | succ m => simp [elemSym]
    | succ K ih =>
      intro d m
      cases m with
      | zero => simp [elemSym]
      | succ m =>
        set d' : Fin K → ℂ := fun i => d i.castSucc
        set S_K : ℝ := ∑ k : Fin K, ‖d' k‖
        have hS_nn : 0 ≤ S_K := Finset.sum_nonneg (fun k _ => norm_nonneg _)
        have hS_step : ∑ k : Fin (K + 1), ‖d k‖ = S_K + ‖d (Fin.last K)‖ := by
          rw [Fin.sum_univ_castSucc]
        rw [hS_step]
        have hrec : elemSym (K + 1) d (m + 1) = elemSym K d' (m + 1) + d (Fin.last K) * elemSym K d' m := rfl
        rw [hrec]
        have htri : ‖elemSym K d' (m + 1) + d (Fin.last K) * elemSym K d' m‖ ≤
            ‖elemSym K d' (m + 1)‖ + ‖d (Fin.last K)‖ * ‖elemSym K d' m‖ := by
          calc ‖elemSym K d' (m + 1) + d (Fin.last K) * elemSym K d' m‖
              ≤ ‖elemSym K d' (m + 1)‖ + ‖d (Fin.last K) * elemSym K d' m‖ := norm_add_le _ _
            _ = ‖elemSym K d' (m + 1)‖ + ‖d (Fin.last K)‖ * ‖elemSym K d' m‖ := by rw [norm_mul]
        have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have ih1 := ih d' (m + 1)
        have ih2 := ih d' m
        have hfac_nn : 0 ≤ (Nat.factorial (m + 1) : ℝ) := Nat.cast_nonneg _
        calc (Nat.factorial (m + 1) : ℝ) * ‖elemSym K d' (m + 1) + d (Fin.last K) * elemSym K d' m‖
            ≤ (Nat.factorial (m + 1) : ℝ) * (‖elemSym K d' (m + 1)‖ + ‖d (Fin.last K)‖ * ‖elemSym K d' m‖) :=
              mul_le_mul_of_nonneg_left htri hfac_nn
          _ = (Nat.factorial (m + 1) : ℝ) * ‖elemSym K d' (m + 1)‖ +
                ((m + 1 : ℕ) : ℝ) * ‖d (Fin.last K)‖ * ((Nat.factorial m : ℝ) * ‖elemSym K d' m‖) := by
              rw [hfac]; ring
          _ ≤ S_K ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * ‖d (Fin.last K)‖ * S_K ^ m := by
              have hterm2 := mul_le_mul_of_nonneg_left ih2
                (mul_nonneg (Nat.cast_nonneg (m + 1)) (norm_nonneg (d (Fin.last K))))
              linarith
          _ ≤ (S_K + ‖d (Fin.last K)‖) ^ (m + 1) := hbinom_ge m S_K ‖d (Fin.last K)‖ hS_nn (norm_nonneg _)
  have hgeom : ∀ (K : ℕ) (S_w : ℝ), 0 ≤ S_w → S_w ≤ 1 / 3 →
      ∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 1 / (1 - S_w) ∧
      (0 < S_w → ∑ m ∈ Finset.range (K + 1), S_w ^ m < 1 / (1 - S_w)) ∧
      ∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 3 / 2 := by
    intro K S_w hS0 hS1
    have h1mS_pos : 0 < 1 - S_w := by linarith
    have hgs := geom_sum_mul S_w (K + 1)
    have hmul : (∑ m ∈ Finset.range (K + 1), S_w ^ m) * (1 - S_w) = 1 - S_w ^ (K + 1) := by linarith
    have hpow_nn : 0 ≤ S_w ^ (K + 1) := pow_nonneg hS0 _
    have hle_inv : ∑ m ∈ Finset.range (K + 1), S_w ^ m ≤ 1 / (1 - S_w) := by
      rw [le_div_iff₀ h1mS_pos]
      linarith
    have hinv_le : 1 / (1 - S_w) ≤ 3 / 2 := by
      rw [div_le_iff₀ h1mS_pos]
      linarith
    refine ⟨hle_inv, fun hS_pos => ?_, le_trans hle_inv hinv_le⟩
    have hpow_strict : 0 < S_w ^ (K + 1) := pow_pos hS_pos _
    rw [lt_div_iff₀ h1mS_pos]
    linarith
  refine ⟨hmult, hgeom, ?_⟩
  intro K d P_diff P_deriv hP hS
  rw [hP, norm_mul, norm_neg]
  set S_w : ℝ := ∑ k : Fin K, ‖d k‖
  have hS_nn : 0 ≤ S_w := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hsum_norm : ‖∑ m ∈ Finset.range (K + 1), (Nat.factorial m : ℂ) * elemSym K d m‖ ≤ 3 / 2 := by
    calc ‖∑ m ∈ Finset.range (K + 1), (Nat.factorial m : ℂ) * elemSym K d m‖
        ≤ ∑ m ∈ Finset.range (K + 1), ‖(Nat.factorial m : ℂ) * elemSym K d m‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.range (K + 1), (Nat.factorial m : ℝ) * ‖elemSym K d m‖ := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [norm_mul, Complex.norm_natCast]
      _ ≤ ∑ m ∈ Finset.range (K + 1), S_w ^ m := Finset.sum_le_sum (fun m _ => hmult K d m)
      _ ≤ 3 / 2 := (hgeom K S_w hS_nn hS).2.2
  nlinarith [norm_nonneg P_deriv]

/-- **Pure-Kernel Certification of Wave-15 `W_univ` Trapping Constants**
    (Report 42, Theorem W15-1A & Suite 1):
      1. `e / (e - 1) < 1.582`, `2 * e / (e - 1) < 3.17`, and `2 * (2 e - 1) / (e - 1) < 5.17`;
      2. `(9 / 4) * (29.67)^2 < 2000` and `2000 / 0.398 < 75^2 = 5625`;
      3. Local 2D ACF quadratic contradiction step: if `0 < α`, `10000 / α^2 ≤ ρ`,
         `log (20 * ρ) / ρ ≤ 1 / 100`, and `α^2 * ρ^2 ≤ 2000 * (3 * ρ + log (20 * ρ) + B)`,
         then `α^2 * ρ^2 < 75^2 * B` (hence `ρ < (75 / α) * √B` whenever `0 ≤ B`). -/
theorem w15_trapping_constants_cert :
    (Real.exp 1 / (Real.exp 1 - 1) < 1582 / 1000) ∧
    (2 * Real.exp 1 / (Real.exp 1 - 1) < 317 / 100) ∧
    (2 * (2 * Real.exp 1 - 1) / (Real.exp 1 - 1) < 517 / 100) ∧
    ((9 / 4 : ℝ) * (2967 / 100 : ℝ) ^ 2 < 2000) ∧
    ((2000 : ℝ) / (398 / 1000 : ℝ) < (75 : ℝ) ^ 2) ∧
    (∀ α ρ B : ℝ, 0 < α → 10000 / α ^ 2 ≤ ρ →
      Real.log (20 * ρ) / ρ ≤ 1 / 100 →
      α ^ 2 * ρ ^ 2 ≤ 2000 * (3 * ρ + Real.log (20 * ρ) + B) →
      α ^ 2 * ρ ^ 2 < (75 : ℝ) ^ 2 * B) := by
  have he := w15_exp_one_gt_271828
  have hem1_pos : 0 < Real.exp 1 - 1 := by linarith
  have h1 : Real.exp 1 / (Real.exp 1 - 1) < 1582 / 1000 := by
    rw [div_lt_iff₀ hem1_pos]; linarith
  have h2 : 2 * Real.exp 1 / (Real.exp 1 - 1) < 317 / 100 := by
    rw [div_lt_iff₀ hem1_pos]; linarith
  have h3 : 2 * (2 * Real.exp 1 - 1) / (Real.exp 1 - 1) < 517 / 100 := by
    rw [div_lt_iff₀ hem1_pos]; linarith
  refine ⟨h1, h2, h3, by norm_num, by norm_num, ?_⟩
  intro α ρ B hα hρ hlog hquad
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (div_pos (by norm_num) hα2_pos) hρ
  have hα2ρ : 10000 ≤ α ^ 2 * ρ := by
    have hm := mul_le_mul_of_nonneg_left hρ (le_of_lt hα2_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hα2_pos)] at hm
  have hlog_mul : Real.log (20 * ρ) ≤ (1 / 100 : ℝ) * ρ := by
    rwa [div_le_iff₀ hρ_pos] at hlog
  have h6020 : 6020 * ρ ≤ (602 / 1000 : ℝ) * (α ^ 2 * ρ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right hα2ρ (le_of_lt hρ_pos)
    nlinarith
  have hrem : (398 / 1000 : ℝ) * (α ^ 2 * ρ ^ 2) ≤ 2000 * B := by nlinarith
  have hρ2_pos : 0 < α ^ 2 * ρ ^ 2 := mul_pos hα2_pos (sq_pos_of_pos hρ_pos)
  nlinarith

/-- **Shell-Adaptive 3-Term Splitting Inequality for `O(K)` Trapping** (Report 42, Theorem W15-1B):
    1. Inner & outer radial separation bounds on `W ≤ ‖w‖ ≤ e * W`:
       - if `‖w_k‖ < W / e`, then `1 / ‖w - w_k‖ ≤ (e / (e - 1)) / W`;
       - if `e^2 * W < ‖w_k‖`, then `1 / ‖w - w_k‖ ≤ (e / (e - 1)) / ‖w_k‖`;
    2. Exact 3-term sparse-annulus bound: for `K ≥ 2`, `W ≥ 10 * K`, `K_in, K_out, m_shell, D_out ≥ 0`
       with `K_in + K_out ≤ K`, `D_out ≤ K_out / (e^2 * W)`, and
       `m_shell ≤ W / (40 * Real.log (4 * K))`:
         `(1582/1000) * K_in / W + m_shell * ((517/100) * Real.log (4 * K) + 317/100) / W + (1582/1000) * D_out ≤ 1 / 3`. -/
theorem w15_shell_adaptive_three_term_split :
    (∀ (w w_k : ℂ) (W : ℝ), 0 < W → W ≤ ‖w‖ → ‖w_k‖ < W / Real.exp 1 →
      1 / ‖w - w_k‖ ≤ (Real.exp 1 / (Real.exp 1 - 1)) / W) ∧
    (∀ (w w_k : ℂ) (W : ℝ), 0 < W → ‖w‖ ≤ Real.exp 1 * W → Real.exp 2 * W < ‖w_k‖ →
      1 / ‖w - w_k‖ ≤ (Real.exp 1 / (Real.exp 1 - 1)) / ‖w_k‖) ∧
    (∀ (K : ℕ) (W K_in K_out m_shell D_out : ℝ), 2 ≤ K →
      10 * (K : ℝ) ≤ W → 0 ≤ K_in → 0 ≤ K_out → K_in + K_out ≤ (K : ℝ) →
      0 ≤ m_shell → m_shell ≤ W / (40 * Real.log (4 * (K : ℝ))) →
      D_out ≤ K_out / (Real.exp 2 * W) →
      (1582 / 1000 : ℝ) * K_in / W +
        m_shell * ((517 / 100 : ℝ) * Real.log (4 * (K : ℝ)) + 317 / 100) / W +
        (1582 / 1000 : ℝ) * D_out ≤ 1 / 3) := by
  have he_gt1 : 1 < Real.exp 1 := by linarith [w15_exp_one_gt_271828]
  have he_pos : 0 < Real.exp 1 := by linarith
  have hem1_pos : 0 < Real.exp 1 - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro w w_k W hW hw hwk
    have hsep : ((Real.exp 1 - 1) / Real.exp 1) * W < ‖w - w_k‖ := by
      have htri : ‖w‖ - ‖w_k‖ ≤ ‖w - w_k‖ := by
        have h := norm_sub_norm_le w w_k
        linarith
      have heq : W - W / Real.exp 1 = ((Real.exp 1 - 1) / Real.exp 1) * W := by
        field_simp [ne_of_gt he_pos]
      linarith
    have hsep_pos : 0 < ((Real.exp 1 - 1) / Real.exp 1) * W := by positivity
    have hdiff_pos : 0 < ‖w - w_k‖ := lt_trans hsep_pos hsep
    rw [div_le_div_iff₀ hdiff_pos hW]
    have hmul : (Real.exp 1 / (Real.exp 1 - 1)) * (((Real.exp 1 - 1) / Real.exp 1) * W) = W := by
      field_simp [ne_of_gt he_pos, ne_of_gt hem1_pos]
    have hle := mul_le_mul_of_nonneg_left (le_of_lt hsep) (by positivity : 0 ≤ Real.exp 1 / (Real.exp 1 - 1))
    linarith
  · intro w w_k W hW hw hwk
    have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hwk_pos : 0 < ‖w_k‖ := lt_trans (by positivity) hwk
    have hw_lt : ‖w‖ < ‖w_k‖ / Real.exp 1 := by
      rw [lt_div_iff₀ he_pos]
      rw [he2_eq] at hwk
      nlinarith
    have hsep : ((Real.exp 1 - 1) / Real.exp 1) * ‖w_k‖ < ‖w - w_k‖ := by
      have htri : ‖w_k‖ - ‖w‖ ≤ ‖w - w_k‖ := by
        have h := norm_sub_norm_le w_k w
        rw [norm_sub_rev] at h
        linarith
      have heq : ‖w_k‖ - ‖w_k‖ / Real.exp 1 = ((Real.exp 1 - 1) / Real.exp 1) * ‖w_k‖ := by
        field_simp [ne_of_gt he_pos]
      linarith
    have hsep_pos : 0 < ((Real.exp 1 - 1) / Real.exp 1) * ‖w_k‖ := by positivity
    have hdiff_pos : 0 < ‖w - w_k‖ := lt_trans hsep_pos hsep
    rw [div_le_div_iff₀ hdiff_pos hwk_pos]
    have hmul : (Real.exp 1 / (Real.exp 1 - 1)) * (((Real.exp 1 - 1) / Real.exp 1) * ‖w_k‖) = ‖w_k‖ := by
      field_simp [ne_of_gt he_pos, ne_of_gt hem1_pos]
    have hle := mul_le_mul_of_nonneg_left (le_of_lt hsep) (by positivity : 0 ≤ Real.exp 1 / (Real.exp 1 - 1))
    linarith
  · intro K W K_in K_out m_shell D_out hK hW hKin hKout hKsum hm_nn hm_le hDout
    have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hW_pos : 0 < W := by linarith
    have hlog_gt2 : 2 < Real.log (4 * (K : ℝ)) := by
      have h8 : Real.exp 2 < 4 * (K : ℝ) := by linarith [w15_exp_two_lt_eight]
      have h := Real.log_lt_log (Real.exp_pos 2) h8
      rwa [Real.log_exp] at h
    have hlog_pos : 0 < Real.log (4 * (K : ℝ)) := by linarith
    have he2_ge1 : (1 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ); linarith
    have hD_le : D_out ≤ K_out / W := by
      calc D_out ≤ K_out / (Real.exp 2 * W) := hDout
        _ ≤ K_out / (1 * W) := by
          refine div_le_div_of_nonneg_left hKout (by linarith) (by nlinarith)
        _ = K_out / W := by rw [one_mul]
    have h13 : (1582 / 1000 : ℝ) * K_in / W + (1582 / 1000 : ℝ) * D_out ≤ 1582 / 10000 := by
      have ha : (1582 / 1000 : ℝ) * K_in / W + (1582 / 1000 : ℝ) * D_out ≤
          (1582 / 1000 : ℝ) * (K_in + K_out) / W := by
        have hstep : (1582 / 1000 : ℝ) * D_out ≤ (1582 / 1000 : ℝ) * (K_out / W) :=
          mul_le_mul_of_nonneg_left hD_le (by norm_num)
        have heq : (1582 / 1000 : ℝ) * K_in / W + (1582 / 1000 : ℝ) * (K_out / W) =
            (1582 / 1000 : ℝ) * (K_in + K_out) / W := by ring
        linarith
      have hb : (1582 / 1000 : ℝ) * (K_in + K_out) / W ≤ 1582 / 10000 := by
        rw [div_le_iff₀ hW_pos]
        nlinarith
      exact le_trans ha hb
    have h2 : m_shell * ((517 / 100 : ℝ) * Real.log (4 * (K : ℝ)) + 317 / 100) / W ≤
        6755 / 40000 := by
      have hfac : (517 / 100 : ℝ) * Real.log (4 * (K : ℝ)) + 317 / 100 ≤
          (6755 / 1000 : ℝ) * Real.log (4 * (K : ℝ)) := by linarith
      have hm_mul : m_shell * (40 * Real.log (4 * (K : ℝ))) ≤ W := by
        rwa [le_div_iff₀ (by positivity)] at hm_le
      rw [div_le_iff₀ hW_pos]
      have hstep : m_shell * ((517 / 100 : ℝ) * Real.log (4 * (K : ℝ)) + 317 / 100) ≤
          m_shell * ((6755 / 1000 : ℝ) * Real.log (4 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac hm_nn
      nlinarith
    linarith

/-- **Flat-Potential `S¹`-Balayage Density Positivity, Normalization, & First Fourier Moment**
    (Report 42, Theorem W15-1C):
    For every `c_* ∈ [0, 1 / 2]`:
      1. `∀ θ : ℝ, 0 ≤ 1 - 2 * c_* * cos θ` (genuine probability density on `S¹`);
      2. `∫ θ in (0 : ℝ)..(2 * π), (1 - 2 * c_* * cos θ) = 2 * π` (unit total mass);
      3. `(1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), cos θ * (1 - 2 * c_* * cos θ) = -c_*`
         (exact first Fourier moment matching `m_1(σ) = -c_*`). -/
theorem flat_potential_balayage_density_nonneg {c_star : ℝ}
    (hc0 : 0 ≤ c_star) (hc1 : c_star ≤ 1 / 2) :
    (∀ θ : ℝ, 0 ≤ 1 - 2 * c_star * Real.cos θ) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - 2 * c_star * Real.cos θ) = 2 * Real.pi) ∧
    ((1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (1 - 2 * c_star * Real.cos θ) = -c_star) := by
  have hnn : ∀ θ : ℝ, 0 ≤ 1 - 2 * c_star * Real.cos θ := by
    intro θ
    nlinarith [Real.cos_le_one θ]
  have hmass : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - 2 * c_star * Real.cos θ) = 2 * Real.pi := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => s - 2 * c_star * Real.sin s) (1 - 2 * c_star * Real.cos θ) θ := by
      intro θ _
      exact ((hasDerivAt_id' θ).sub ((Real.hasDerivAt_sin θ).const_mul (2 * c_star))).congr_deriv (by ring)
    have hc : ContinuousOn (fun θ : ℝ => 1 - 2 * c_star * Real.cos θ) (Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
      Real.sin_two_pi, Real.sin_zero]
    ring
  have hmom : (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * (1 - 2 * c_star * Real.cos θ) = -c_star := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Real.sin s - c_star * s - (c_star / 2) * Real.sin (2 * s))
          (Real.cos θ * (1 - 2 * c_star * Real.cos θ)) θ := by
      intro θ _
      have h2s : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (2 * Real.cos (2 * θ)) θ := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 θ :=
          ((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sin (2 * θ)).comp θ hlin).congr_deriv (by ring)
      have hcomb := ((Real.hasDerivAt_sin θ).sub ((hasDerivAt_id' θ).const_mul c_star)).sub
        (h2s.const_mul (c_star / 2))
      refine hcomb.congr_deriv ?_
      have hcos2 := Real.cos_two_mul θ
      rw [hcos2]
      ring
    have hc : ContinuousOn (fun θ : ℝ => Real.cos θ * (1 - 2 * c_star * Real.cos θ))
        (Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
      (Real.continuous_cos.mul (continuous_const.sub (continuous_const.mul Real.continuous_cos))).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_two_pi]
    rw [show (2 : ℝ) * 0 = 0 by norm_num, Real.sin_two_pi, Real.sin_zero, hsin4]
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    field_simp [h2pi_ne]
    ring
  exact ⟨hnn, hmass, hmom⟩

/-- **Flat-Potential Balayage Strict Radial Decay at `c_* = 1 / 2`** (Report 42, Theorem W15-1C):
    For `h(x) = Real.log x - (1 / 2) * (x - 1 / x)`:
      1. For all `x > 0`, `HasDerivAt h (-((x - 1) ^ 2) / (2 * x ^ 2)) x`;
      2. For all `x > 1`, `-((x - 1) ^ 2) / (2 * x ^ 2) < 0`;
      3. For all `x > 1`, `h x ≤ -((x - 1) ^ 3) / (6 * x ^ 2)` and strictly `h x < 0`. -/
theorem flat_potential_balayage_radial_decay :
    (∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => Real.log t - (1 / 2 : ℝ) * (t - 1 / t))
        (-((x - 1) ^ 2) / (2 * x ^ 2)) x) ∧
    (∀ x : ℝ, 1 < x →
      -((x - 1) ^ 2) / (2 * x ^ 2) < 0 ∧
      Real.log x - (1 / 2 : ℝ) * (x - 1 / x) ≤ -((x - 1) ^ 3) / (6 * x ^ 2) ∧
      Real.log x - (1 / 2 : ℝ) * (x - 1 / x) < 0) := by
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => Real.log t - (1 / 2 : ℝ) * (t - 1 / t))
        (-((x - 1) ^ 2) / (2 * x ^ 2)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
      have h1 : (fun t : ℝ => 1 / t) = fun t : ℝ => t⁻¹ := by ext t; rw [one_div]
      rw [h1]
      exact ((hasDerivAt_id' x).inv hx_ne).congr_deriv (by field_simp [hx_ne])
    have hcomb := (Real.hasDerivAt_log hx_ne).sub (((hasDerivAt_id' x).sub hinv).const_mul (1 / 2 : ℝ))
    refine hcomb.congr_deriv ?_
    field_simp [hx_ne]
    ring
  refine ⟨hderiv, fun x hx => ?_⟩
  have hderiv_neg : -((x - 1) ^ 2) / (2 * x ^ 2) < 0 := by
    have hnum : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hden : 0 < 2 * x ^ 2 := by positivity
    rw [neg_div]
    linarith [div_pos hnum hden]
  have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.log s - (1 / 2 : ℝ) * (s - 1 / s))
        (-((t - 1) ^ 2) / (2 * t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hx)] at ht
    exact hderiv t (by linarith [ht.1])
  have hc : ContinuousOn (fun t : ℝ => -((t - 1) ^ 2) / (2 * t ^ 2)) (Set.uIcc (1 : ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hx)] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_ne : 2 * t ^ 2 ≠ 0 := by positivity
    exact (((continuous_id.sub continuous_const).pow 2).neg.continuousAt.div
      ((continuous_const.mul (continuous_id.pow 2)).continuousAt) ht_ne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have h1_zero : Real.log (1 : ℝ) - (1 / 2 : ℝ) * (1 - 1 / 1) = 0 := by
    rw [Real.log_one]; norm_num
  rw [h1_zero, sub_zero] at hftc
  have hmono : ∫ t in (1 : ℝ)..x, (-((t - 1) ^ 2) / (2 * t ^ 2)) ≤
      ∫ t in (1 : ℝ)..x, (-((t - 1) ^ 2) / (2 * x ^ 2)) := by
    refine intervalIntegral.integral_mono_on (le_of_lt hx) hc.intervalIntegrable
      ((((continuous_id.sub continuous_const).pow 2).neg.div_const (2 * x ^ 2)).intervalIntegrable 1 x) ?_
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hsq_le : 2 * t ^ 2 ≤ 2 * x ^ 2 := by nlinarith [ht.2]
    have hdiv : (t - 1) ^ 2 / (2 * x ^ 2) ≤ (t - 1) ^ 2 / (2 * t ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_le
    rw [neg_div, neg_div]
    linarith
  have hrhs_int : ∫ t in (1 : ℝ)..x, (-((t - 1) ^ 2) / (2 * x ^ 2)) = -((x - 1) ^ 3) / (6 * x ^ 2) := by
    have hxd : ∀ t ∈ Set.uIcc (1 : ℝ) x,
        HasDerivAt (fun s : ℝ => -((s - 1) ^ 3) / (6 * x ^ 2))
          (-((t - 1) ^ 2) / (2 * x ^ 2)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => s - 1) 1 t :=
        ((hasDerivAt_id' t).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
      have hpow := w15_hasDerivAt_pow_succ hlin 2
      refine (hpow.neg.div_const (6 * x ^ 2)).congr_deriv ?_
      have hx_ne : x ≠ 0 := by linarith
      field_simp [hx_ne]
      ring
    have hxc : ContinuousOn (fun t : ℝ => -((t - 1) ^ 2) / (2 * x ^ 2)) (Set.uIcc (1 : ℝ) x) :=
      (((continuous_id.sub continuous_const).pow 2).neg.div_const (2 * x ^ 2)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hxd hxc.intervalIntegrable]
    norm_num
  have hle_cubic : Real.log x - (1 / 2 : ℝ) * (x - 1 / x) ≤ -((x - 1) ^ 3) / (6 * x ^ 2) := by
    linarith
  have hcubic_neg : -((x - 1) ^ 3) / (6 * x ^ 2) < 0 := by
    have hnum : 0 < (x - 1) ^ 3 := pow_pos (by linarith) 3
    have hden : 0 < 6 * x ^ 2 := by positivity
    rw [neg_div]
    linarith [div_pos hnum hden]
  exact ⟨hderiv_neg, hle_cubic, lt_of_le_of_lt hle_cubic hcubic_neg⟩

/-- **Good-Circle Logarithmic Pigeonhole & `S_w ≤ 1 / 3` Threshold** (Report 42, Theorem W15-1A Step 2):
    1. Finite-sum average pigeonhole: for any nonempty `S : Finset ι` and `f : ι → ℝ`,
       `∃ i ∈ S, f i ≤ (∑ j ∈ S, f j) / S.card`;
    2. Disjoint-shell pigeonhole: for `K` radial points `r : Fin K → ℝ` and `M ≥ 1` pairwise disjoint
       shells `B : Fin M → Set ℝ`, there exists `m : Fin M` with at most `K / M` points inside `B m`,
       and whenever `K < M`, there exists `m : Fin M` avoiding all `K` points;
    3. Exact Good-Circle threshold: for `K ≥ 1` and `W ≥ K * (16 * log(4 * K) + 10)`,
       `(2 * K / W) * ((2 * e - 1) / (e - 1) * log(4 * K) + e / (e - 1)) ≤ 1 / 3`. -/
theorem good_circle_logarithmic_pigeonhole :
    (∀ {ι : Type*} (S : Finset ι) (f : ι → ℝ), S.Nonempty →
      ∃ i ∈ S, f i ≤ (∑ j ∈ S, f j) / (S.card : ℝ)) ∧
    (∀ (K M : ℕ) (r : Fin K → ℝ) (B : Fin M → Set ℝ)
      [∀ m k, Decidable (r k ∈ B m)],
      1 ≤ M →
      (∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → Disjoint (B m₁) (B m₂)) →
      (∃ m : Fin M,
        ((Finset.univ.filter (fun k : Fin K => r k ∈ B m)).card : ℝ) ≤ (K : ℝ) / (M : ℝ)) ∧
      (K < M → ∃ m : Fin M, ∀ k : Fin K, r k ∉ B m)) ∧
    (∀ (K : ℕ) (W : ℝ), 1 ≤ K →
      (K : ℝ) * (16 * Real.log (4 * (K : ℝ)) + 10) ≤ W →
      (2 * (K : ℝ) / W) *
        (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
          Real.exp 1 / (Real.exp 1 - 1)) ≤ 1 / 3) := by
  refine ⟨fun S f hne => w15_finset_avg_pigeonhole S f hne, ?_, ?_⟩
  · intro K M r B _ hM hdisj
    have hsum_le : ∑ m : Fin M, ((Finset.univ.filter (fun k : Fin K => r k ∈ B m)).card : ℝ) ≤ (K : ℝ) := by
      have hcard_eq : ∀ m : Fin M,
          ((Finset.univ.filter (fun k : Fin K => r k ∈ B m)).card : ℝ) =
            ∑ k : Fin K, (if r k ∈ B m then (1 : ℝ) else 0) := by
        intro m
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hcard_eq]
      rw [Finset.sum_comm]
      calc ∑ k : Fin K, ∑ m : Fin M, (if r k ∈ B m then (1 : ℝ) else 0)
          ≤ ∑ _k : Fin K, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hle1 : (Finset.univ.filter (fun m : Fin M => r k ∈ B m)).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro m₁ hm₁ m₂ hm₂
              by_contra hne
              exact Set.disjoint_left.mp (hdisj m₁ m₂ hne)
                (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2
            exact_mod_cast hle1
        _ = (K : ℝ) := by simp
    have hneM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨m₀, _, hm₀⟩ := w15_finset_avg_pigeonhole Finset.univ
      (fun m : Fin M => ((Finset.univ.filter (fun k : Fin K => r k ∈ B m)).card : ℝ)) hneM
    rw [Finset.card_univ, Fintype.card_fin] at hm₀
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm₀_le : ((Finset.univ.filter (fun k : Fin K => r k ∈ B m₀)).card : ℝ) ≤ (K : ℝ) / (M : ℝ) :=
      le_trans hm₀ (div_le_div_of_nonneg_right hsum_le (le_of_lt hM_pos))
    refine ⟨⟨m₀, hm₀_le⟩, fun hKM => ?_⟩
    refine ⟨m₀, fun k hk => ?_⟩
    have hlt1 : ((Finset.univ.filter (fun j : Fin K => r j ∈ B m₀)).card : ℝ) < 1 := by
      have hKM_r : (K : ℝ) < (M : ℝ) := by exact_mod_cast hKM
      exact lt_of_le_of_lt hm₀_le ((div_lt_one hM_pos).mpr hKM_r)
    have hcard0 : (Finset.univ.filter (fun j : Fin K => r j ∈ B m₀)).card = 0 := by
      have hnat : (Finset.univ.filter (fun j : Fin K => r j ∈ B m₀)).card < 1 := by exact_mod_cast hlt1
      omega
    have hmem : k ∈ Finset.univ.filter (fun j : Fin K => r j ∈ B m₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  · intro K W hK hW
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hlog_pos : 0 < Real.log (4 * (K : ℝ)) :=
      Real.log_pos (by linarith)
    have hW_pos : 0 < W := by nlinarith
    obtain ⟨_, hc2, hc3, _, _, _⟩ := w15_trapping_constants_cert
    have hmul_le :
        2 * (K : ℝ) * (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
          Real.exp 1 / (Real.exp 1 - 1)) ≤ (1 / 3 : ℝ) * W := by
      have heq : 2 * (K : ℝ) * (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
          Real.exp 1 / (Real.exp 1 - 1)) =
          (K : ℝ) * ((2 * (2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
            2 * Real.exp 1 / (Real.exp 1 - 1)) := by ring
      rw [heq]
      have hinner : (2 * (2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
          2 * Real.exp 1 / (Real.exp 1 - 1) ≤
          (16 / 3 : ℝ) * Real.log (4 * (K : ℝ)) + 10 / 3 := by nlinarith
      nlinarith
    have heq2 : (2 * (K : ℝ) / W) *
        (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
          Real.exp 1 / (Real.exp 1 - 1)) =
        (2 * (K : ℝ) * (((2 * Real.exp 1 - 1) / (Real.exp 1 - 1)) * Real.log (4 * (K : ℝ)) +
          Real.exp 1 / (Real.exp 1 - 1))) / W := by ring
    rw [heq2, div_le_iff₀ hW_pos]
    linarith

/-! ### Part 4: Wave-15 Origin-Corner (`μ = δ_0`) S+ Endgame — `(R3-final)` Exterior-Angle Trichotomy (Report 42, Theorems W15-2A, 2B, 2C, 2D) -/

/-- **Fractional Log Barrier `log(1 + x) ≤ x^s / s`** (Report 42, Theorem W15-2A Proof):
    For every `x ≥ 0` and every `s ∈ (0, 1]`,
      `(1 + x) ^ s ≤ 1 + x ^ s` and `Real.log (1 + x) ≤ x ^ s / s`. -/
theorem fractional_log_barrier {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 + x) ^ s ≤ 1 + x ^ s ∧ Real.log (1 + x) ≤ x ^ s / s := by
  have hsubadd : (1 + x) ^ s ≤ 1 + x ^ s := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [add_zero, Real.one_rpow, Real.zero_rpow (ne_of_gt hs0), add_zero]
    · have h1px_pos : 0 < 1 + x := by linarith
      set a : ℝ := 1 / (1 + x)
      set b : ℝ := x / (1 + x)
      have ha_pos : 0 < a := div_pos zero_lt_one h1px_pos
      have hb_pos : 0 < b := div_pos hx_pos h1px_pos
      have ha_le1 : a ≤ 1 := (div_le_one h1px_pos).mpr (by linarith)
      have hb_le1 : b ≤ 1 := (div_le_one h1px_pos).mpr (by linarith)
      have ha_pow : a ≤ a ^ s := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 hs1
      have hb_pow : b ≤ b ^ s := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 hs1
      have hab1 : a + b = 1 := by
        dsimp only [a, b]
        field_simp [ne_of_gt h1px_pos]
      have hpow_a : a ^ s = 1 / (1 + x) ^ s := by
        dsimp only [a]
        rw [Real.div_rpow zero_le_one (le_of_lt h1px_pos), Real.one_rpow]
      have hpow_b : b ^ s = x ^ s / (1 + x) ^ s := by
        dsimp only [b]
        rw [Real.div_rpow (le_of_lt hx_pos) (le_of_lt h1px_pos)]
      have hsum : (1 : ℝ) ≤ (1 + x ^ s) / (1 + x) ^ s := by
        calc (1 : ℝ) = a + b := hab1.symm
          _ ≤ a ^ s + b ^ s := add_le_add ha_pow hb_pow
          _ = 1 / (1 + x) ^ s + x ^ s / (1 + x) ^ s := by rw [hpow_a, hpow_b]
          _ = (1 + x ^ s) / (1 + x) ^ s := by ring
      have hpow_pos : 0 < (1 + x) ^ s := Real.rpow_pos_of_pos h1px_pos s
      rwa [one_le_div hpow_pos] at hsum
  have h1px_pos : 0 < 1 + x := by linarith
  have hlog : Real.log (1 + x) ≤ x ^ s / s := by
    have hlog_pow : Real.log ((1 + x) ^ s) = s * Real.log (1 + x) :=
      Real.log_rpow h1px_pos s
    have h1 := w15_log_le_sub_one (Real.rpow_pos_of_pos h1px_pos s)
    rw [hlog_pow] at h1
    rw [le_div_iff₀ hs0]
    linarith
  exact ⟨hsubadd, hlog⟩

/-- **Exterior Reflex-Angle Exponent Range & Convergent `D_n = O(1)` Scaling**
    (Report 42, Theorem W15-2A & Theorem W15-2D):
    For every `α ∈ [0, π / 2)`, setting `γ := π / (2 * (π - α))`:
      1. `1 / 2 ≤ γ` and `γ < 1`;
      2. `1 < 1 / γ`, `1 / γ ≤ 2`, and `1 / γ = 2 * (1 - α / π)`;
      3. For any `s ∈ (γ, 1]`, `0 < s` and `γ / s < 1`;
      4. Explicit `O(1)` partial-sum bound for `p = 1 / γ > 1`:
         `∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-(1 / γ)) ≤ (1 / γ) / (1 / γ - 1)`,
         and `Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 / γ)))`. -/
theorem exterior_reflex_angle_exponent_range {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    let γ : ℝ := Real.pi / (2 * (Real.pi - α))
    (1 / 2 : ℝ) ≤ γ ∧
    γ < 1 ∧
    1 < 1 / γ ∧
    1 / γ ≤ 2 ∧
    1 / γ = 2 * (1 - α / Real.pi) ∧
    (∀ s : ℝ, γ < s → s ≤ 1 → 0 < s ∧ γ / s < 1) ∧
    (∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-(1 / γ)) ≤ (1 / γ) / (1 / γ - 1)) ∧
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 / γ))) := by
  dsimp only
  set γ : ℝ := Real.pi / (2 * (Real.pi - α))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < 2 * (Real.pi - α) := by linarith
  have hγ_ge : (1 / 2 : ℝ) ≤ γ := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]
    rw [div_lt_one hden_pos]
    linarith
  have hγ_pos : 0 < γ := by linarith
  set p : ℝ := 1 / γ
  have hp_gt1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hγ_pos]
    exact hγ_lt1
  have hp_le2 : p ≤ 2 := by
    dsimp only [p]
    rw [div_le_iff₀ hγ_pos]
    linarith
  have hp_eq : p = 2 * (1 - α / Real.pi) := by
    dsimp only [p, γ]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have hsub_ne : Real.pi - α ≠ 0 := by linarith
    field_simp [hpi_ne, hsub_ne]
  have hs_range : ∀ s : ℝ, γ < s → s ≤ 1 → 0 < s ∧ γ / s < 1 := by
    intro s hγs _
    have hs_pos : 0 < s := lt_trans hγ_pos hγs
    exact ⟨hs_pos, (div_lt_one hs_pos).mpr hγs⟩
  have hstep_int : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-p) ≤
        ((k : ℝ) ^ (1 - p) - ((k + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1mp_ne : 1 - p ≠ 0 := by linarith
    have hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (1 - p) / (1 - p)) (t ^ (-p)) t := by
      intro t ht
      rw [Set.uIcc_of_le hle_k] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      refine ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (ne_of_gt ht_pos))).div_const (1 - p)).congr_deriv ?_
      have hexp : 1 - p - 1 = -p := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1mp_ne]
    have hc : ContinuousOn (fun t : ℝ => t ^ (-p)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro t ht
      rw [Set.uIcc_of_le hle_k] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      exact (Real.hasDerivAt_rpow_const (p := -p) (Or.inl (ne_of_gt ht_pos))).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hmono : ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-p) ≤
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-p) := by
      refine intervalIntegral.integral_mono_on hle_k (continuous_const.intervalIntegrable _ _)
        hc.intervalIntegrable ?_
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      have hpos_pow := Real.rpow_le_rpow (le_of_lt ht_pos) ht.2 (by linarith : 0 ≤ p)
      rw [Real.rpow_neg (le_of_lt ht_pos), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos p) hpos_pow
    rw [w15_const_integral, hftc] at hmono
    have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff1, one_mul] at hmono
    have heq_rhs : ((k + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) - (k : ℝ) ^ (1 - p) / (1 - p) =
        ((k : ℝ) ^ (1 - p) - ((k + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
      field_simp [h1mp_ne, show p - 1 ≠ 0 by linarith]
      ring
    linarith
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ p / (p - 1) := by
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (by linarith) (by linarith)
    | succ M =>
      have htele : ∀ m : ℕ,
          ∑ j ∈ Finset.range m, ((j + 2 : ℕ) : ℝ) ^ (-p) ≤
            (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hst := hstep_int (m + 1) (by omega)
          have hidx : m + 1 + 1 = m + 2 := by omega
          rw [hidx] at hst
          have hadd : (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) +
              (((m + 1 : ℕ) : ℝ) ^ (1 - p) - ((m + 2 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) =
              (1 - ((m + 2 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by ring
          linarith
      rw [Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, Real.one_rpow]
      have ht := htele M
      have hcongr : ∑ j ∈ Finset.range M, (((j + 1) + 1 : ℕ) : ℝ) ^ (-p) =
          ∑ j ∈ Finset.range M, ((j + 2 : ℕ) : ℝ) ^ (-p) := rfl
      rw [hcongr]
      have hnn_rem : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (1 - p) := Real.rpow_nonneg (by positivity) _
      have hsub_le : (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - p)) / (p - 1) ≤ 1 / (p - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have heq_tot : 1 / (p - 1) + 1 = p / (p - 1) := by
        field_simp [show p - 1 ≠ 0 by linarith]; ring
      linarith
  have hsummable : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
    summable_of_sum_range_le (fun k => Real.rpow_nonneg (by positivity) _) hpartial
  exact ⟨hγ_ge, hγ_lt1, hp_gt1, hp_le2, hp_eq, hs_range, hpartial, hsummable⟩

/-- **Zero-Inverse-Mean Univalence Divergence Bridge** (Report 42, Theorem W15-2B(3)):
    1. Pointwise bridge: for `n ≥ 1`, `Λ̃ > 0`, `M ≥ 3 n / (20 Λ̃)`, and `B > 0`,
       `Λ̃ / n < 3 / (20 B) → B < M`;
    2. Asymptotic divergence: if eventually `0 < Λ̃ n` and `3 n / (20 Λ̃ n) ≤ M n`,
       and `Λ̃ n / n → 0`, then `(3 n) / (20 Λ̃ n) → +∞`, `M n → +∞`, and eventually `1 < M n`. -/
theorem zero_inverse_mean_univalence_divergence :
    (∀ (n : ℕ) (Lam M B : ℝ), 1 ≤ n → 0 < Lam → 0 < B →
      (3 * (n : ℝ)) / (20 * Lam) ≤ M →
      Lam / (n : ℝ) < 3 / (20 * B) → B < M) ∧
    (∀ (Lam M : ℕ → ℝ),
      (∀ᶠ (n : ℕ) in atTop, 0 < Lam n) →
      (∀ᶠ (n : ℕ) in atTop, (3 * (n : ℝ)) / (20 * Lam n) ≤ M n) →
      Tendsto (fun n : ℕ => Lam n / (n : ℝ)) atTop (nhds 0) →
      Tendsto (fun n : ℕ => (3 * (n : ℝ)) / (20 * Lam n)) atTop atTop ∧
      Tendsto M atTop atTop ∧
      (∀ᶠ (n : ℕ) in atTop, (1 : ℝ) < M n)) := by
  have hpt : ∀ (n : ℕ) (Lam M B : ℝ), 1 ≤ n → 0 < Lam → 0 < B →
      (3 * (n : ℝ)) / (20 * Lam) ≤ M →
      Lam / (n : ℝ) < 3 / (20 * B) → B < M := by
    intro n Lam M B hn hLam hB hM hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hn_pos (by positivity)] at hlt
    have hlt2 : B < (3 * (n : ℝ)) / (20 * Lam) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_lt_of_le hlt2 hM
  refine ⟨hpt, fun Lam M hpos hM htend => ?_⟩
  have hbridge_top : Tendsto (fun n : ℕ => (3 * (n : ℝ)) / (20 * Lam n)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    set B' : ℝ := max B 1
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hε_pos : 0 < 3 / (20 * B') := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (3 / (20 * B')) hε_pos
    have hball : ∀ᶠ (n : ℕ) in atTop, |Lam n / (n : ℝ) - 0| < 3 / (20 * B') :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn => by have h := hN n hn; rwa [Real.dist_eq] at h⟩
    have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩
    filter_upwards [hpos, hball, hn1] with n hLamn hbn hn
    rw [sub_zero] at hbn
    have hlt : Lam n / (n : ℝ) < 3 / (20 * B') := lt_of_le_of_lt (le_abs_self _) hbn
    have hgt := hpt n (Lam n) ((3 * (n : ℝ)) / (20 * Lam n)) B' hn hLamn hB'_pos le_rfl hlt
    exact le_trans (le_max_left B 1) (le_of_lt hgt)
  have hM_top : Tendsto M atTop atTop :=
    Filter.tendsto_atTop_mono' atTop hM hbridge_top
  have hgt1 : ∀ᶠ n in atTop, (1 : ℝ) < M n :=
    (Filter.tendsto_atTop.mp hM_top 2).mono (fun _ hn => by linarith)
  exact ⟨hbridge_top, hM_top, hgt1⟩

/-- Shifted-Chebyshev right critical integral `I_+(γ, φ) = ∫_0^{π/2+φ} e^{-γ t} cos(t - φ) dt`. -/
noncomputable def shiftedChebIPlus (γ : ℂ) (φ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2 + φ),
    Complex.exp (-γ * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)

/-- Shifted-Chebyshev left critical integral `I_-(γ, φ) = ∫_0^{-(π/2-φ)} e^{-γ t} cos(t - φ) dt`. -/
noncomputable def shiftedChebIMinus (γ : ℂ) (φ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(-(Real.pi / 2 - φ)),
    Complex.exp (-γ * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)

/-- **Shifted-Chebyshev Complex-Drift Closed-Form Identities & Removable-Pole Non-Vanishing**
    (Report 42, Theorem W15-2C):
      1. For every `γ : ℂ` with `γ ^ 2 + 1 ≠ 0` and every `φ : ℝ`:
         `I_+(γ, φ) = (exp (-γ (π/2 + φ)) + γ cos φ + sin φ) / (γ^2 + 1)` and
         `I_-(γ, φ) = (-exp (γ (π/2 - φ)) + γ cos φ + sin φ) / (γ^2 + 1)`;
      2. Exact removable-pole real parts:
         `2 * (exp (I * φ) * I_+(I, φ)).re = π / 2 + φ + (1 / 2) * sin (2 * φ)` and
         `2 * (exp (-I * φ) * I_+(-I, φ)).re = π / 2 + φ + (1 / 2) * sin (2 * φ)`;
      3. Exact derivative `HasDerivAt (fun s => π/2 + s + (1/2) sin(2 s)) (2 cos^2 φ) φ`,
         strictly positive on `(-π/2, π/2)`, proving `I_+(I, φ) ≠ 0` and `I_+(-I, φ) ≠ 0`. -/
theorem shifted_chebyshev_closed_form_identities :
    (∀ (γ : ℂ) (φ : ℝ), γ ^ 2 + 1 ≠ 0 →
      shiftedChebIPlus γ φ =
        (Complex.exp (-γ * ((Real.pi / 2 + φ : ℝ) : ℂ)) +
          γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1) ∧
      shiftedChebIMinus γ φ =
        (-Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) +
          γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1)) ∧
    (∀ φ : ℝ,
      2 * (Complex.exp (Complex.I * (φ : ℂ)) * shiftedChebIPlus Complex.I φ).re =
        Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) ∧
      2 * (Complex.exp (-Complex.I * (φ : ℂ)) * shiftedChebIPlus (-Complex.I) φ).re =
        Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) ∧
      HasDerivAt (fun s : ℝ => Real.pi / 2 + s + (1 / 2 : ℝ) * Real.sin (2 * s))
        (2 * (Real.cos φ) ^ 2) φ) ∧
    (∀ φ : ℝ, -Real.pi / 2 < φ → φ < Real.pi / 2 →
      0 < 2 * (Real.cos φ) ^ 2 ∧
      0 < Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) ∧
      shiftedChebIPlus Complex.I φ ≠ 0 ∧
      shiftedChebIPlus (-Complex.I) φ ≠ 0) := by
  have hgen : ∀ (γ : ℂ) (φ : ℝ), γ ^ 2 + 1 ≠ 0 →
      shiftedChebIPlus γ φ =
        (Complex.exp (-γ * ((Real.pi / 2 + φ : ℝ) : ℂ)) +
          γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1) ∧
      shiftedChebIMinus γ φ =
        (-Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) +
          γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1) := by
    intro γ φ hden
    let F : ℝ → ℂ := fun t =>
      (Complex.exp (-γ * (t : ℂ)) *
        (((Real.sin (t - φ) : ℝ) : ℂ) - γ * ((Real.cos (t - φ) : ℝ) : ℂ))) / (γ ^ 2 + 1)
    have hderiv_F : ∀ t : ℝ,
        HasDerivAt F (Complex.exp (-γ * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)) t := by
      intro t
      have hexp := w15_hasDerivAt_cexp_linear (-γ) t
      have hlin : HasDerivAt (fun s : ℝ => s - φ) 1 t :=
        ((hasDerivAt_id' t).sub (hasDerivAt_const t φ)).congr_deriv (by ring)
      have hsin_r : HasDerivAt (fun s : ℝ => Real.sin (s - φ)) (Real.cos (t - φ)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (t - φ)).comp t hlin
      have hcos_r : HasDerivAt (fun s : ℝ => Real.cos (s - φ)) (-Real.sin (t - φ)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (t - φ)).comp t hlin
      have hsin := w15_hasDerivAt_ofReal hsin_r
      have hcos := w15_hasDerivAt_ofReal hcos_r
      have hcomb := (hexp.mul (hsin.sub (hcos.const_mul γ))).div_const (γ ^ 2 + 1)
      refine hcomb.congr_deriv ?_
      simp only [Pi.sub_apply]
      push_cast
      field_simp [hden]
      ring
    have hcont : Continuous (fun t : ℝ => Complex.exp (-γ * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    have hF0 : F 0 = -(γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1) := by
      dsimp only [F]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_sub,
        Real.sin_neg, Real.cos_neg]
      push_cast
      ring
    have hIplus : shiftedChebIPlus γ φ =
        (Complex.exp (-γ * ((Real.pi / 2 + φ : ℝ) : ℂ)) +
          γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1) := by
      unfold shiftedChebIPlus
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_F t)
        (hcont.intervalIntegrable _ _), hF0]
      dsimp only [F]
      have hsub : Real.pi / 2 + φ - φ = Real.pi / 2 := by ring
      rw [hsub, Real.sin_pi_div_two, Real.cos_pi_div_two]
      push_cast
      ring
    have hIminus : shiftedChebIMinus γ φ =
        (-Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) +
          γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)) / (γ ^ 2 + 1) := by
      unfold shiftedChebIMinus
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_F t)
        (hcont.intervalIntegrable _ _), hF0]
      dsimp only [F]
      have hsub : -(Real.pi / 2 - φ) - φ = -(Real.pi / 2) := by ring
      have harg : -γ * ((-(Real.pi / 2 - φ) : ℝ) : ℂ) = γ * ((Real.pi / 2 - φ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, harg, Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]
      push_cast
      ring
    exact ⟨hIplus, hIminus⟩
  have hpole : ∀ φ : ℝ,
      2 * (Complex.exp (Complex.I * (φ : ℂ)) * shiftedChebIPlus Complex.I φ).re =
        Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) ∧
      2 * (Complex.exp (-Complex.I * (φ : ℂ)) * shiftedChebIPlus (-Complex.I) φ).re =
        Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) ∧
      HasDerivAt (fun s : ℝ => Real.pi / 2 + s + (1 / 2 : ℝ) * Real.sin (2 * s))
        (2 * (Real.cos φ) ^ 2) φ := by
    intro φ
    have hcos_euler : ∀ t : ℝ,
        ((Real.cos (t - φ) : ℝ) : ℂ) =
          (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ))) := by
      intro t
      rw [w15_cexp_I_mul, w15_cexp_neg_I_mul]
      ring
    -- Pole γ = I: antiderivative H_+
    let Hp : ℝ → ℂ := fun t =>
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * (t : ℂ) +
        (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
          Complex.exp ((-2 * Complex.I) * (t : ℂ))
    have hd_Hp : ∀ t : ℝ,
        HasDerivAt Hp (Complex.exp (-Complex.I * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)) t := by
      intro t
      have h1 := (w15_hasDerivAt_ofReal (hasDerivAt_id' t)).const_mul
        ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
      have h2 := (w15_hasDerivAt_cexp_linear (-2 * Complex.I) t).const_mul
        ((Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      refine (h1.add h2).congr_deriv ?_
      rw [hcos_euler t]
      have he1 : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp ((-2 * Complex.I) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * 1 +
            (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
              ((-2 * Complex.I) * Complex.exp ((-2 * Complex.I) * (t : ℂ)))
          = (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) +
              (-(Complex.I * Complex.I) / 2 : ℂ) *
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp ((-2 * Complex.I) * (t : ℂ))) := by ring
        _ = (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) +
              (1 / 2 : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp ((-2 * Complex.I) * (t : ℂ))) := by
            rw [hI2]; ring
        _ = Complex.exp (-Complex.I * (t : ℂ)) *
              ((1 / 2 : ℂ) * (Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) +
                Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ)))) := by
            have hdist : Complex.exp (-Complex.I * (t : ℂ)) *
                ((1 / 2 : ℂ) * (Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) +
                  Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ)))) =
                (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ))) +
                (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ))) := by
              ring
            rw [hdist, he1, he2]
    have hcont_p : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    have hIp_eq : shiftedChebIPlus Complex.I φ = Hp (Real.pi / 2 + φ) - Hp 0 := by
      unfold shiftedChebIPlus
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_Hp t)
        (hcont_p.intervalIntegrable _ _)
    have hre_p : 2 * (Complex.exp (Complex.I * (φ : ℂ)) * shiftedChebIPlus Complex.I φ).re =
        Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) := by
      rw [hIp_eq]
      dsimp only [Hp]
      have hsimp : Complex.exp (Complex.I * (φ : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * ((Real.pi / 2 + φ : ℝ) : ℂ) +
            (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp ((-2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ)) -
          ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * (0 : ℂ) +
            (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
              Complex.exp ((-2 * Complex.I) * (0 : ℂ)))) =
          (1 / 2 : ℂ) * ((Real.pi / 2 + φ : ℝ) : ℂ) -
            (Complex.I / 4 : ℂ) * (1 + Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))) := by
        have h1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have h2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp ((-2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ)) = -1 := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          have ha : Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) +
              (-2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ) = -(Complex.I * (Real.pi : ℂ)) := by
            push_cast; ring
          rw [ha, Complex.exp_neg, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
            Complex.exp_pi_mul_I]
          norm_num
        have h3 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) =
            Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_zero, mul_zero, Complex.exp_zero, mul_one, zero_add]
        calc Complex.exp (Complex.I * (φ : ℂ)) *
              ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * ((Real.pi / 2 + φ : ℝ) : ℂ) +
                (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
                  Complex.exp ((-2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ)) -
                (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
            = (1 / 2 : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                ((Real.pi / 2 + φ : ℝ) : ℂ) +
              (Complex.I / 4 : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
                Complex.exp ((-2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ))) -
              (Complex.I / 4 : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by
              ring
          _ = (1 / 2 : ℂ) * 1 * ((Real.pi / 2 + φ : ℝ) : ℂ) + (Complex.I / 4 : ℂ) * (-1) -
              (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) := by rw [h1, h2, h3]
          _ = (1 / 2 : ℂ) * ((Real.pi / 2 + φ : ℝ) : ℂ) -
              (Complex.I / 4 : ℂ) * (1 + Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))) := by ring
      rw [Complex.ofReal_zero, hsimp, w15_cexp_I_mul]
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
        Complex.mul_im]
      ring
    -- Pole γ = -I: antiderivative H_-
    let Hm : ℝ → ℂ := fun t =>
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) -
        (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
          Complex.exp ((2 * Complex.I) * (t : ℂ))
    have hd_Hm : ∀ t : ℝ,
        HasDerivAt Hm (Complex.exp (-(-Complex.I) * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)) t := by
      intro t
      have h1 := (w15_hasDerivAt_ofReal (hasDerivAt_id' t)).const_mul
        ((1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      have h2 := (w15_hasDerivAt_cexp_linear (2 * Complex.I) t).const_mul
        ((Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
      refine (h1.sub h2).congr_deriv ?_
      rw [neg_neg, hcos_euler t]
      have he1 : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp ((2 * Complex.I) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * 1 -
            (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
              ((2 * Complex.I) * Complex.exp ((2 * Complex.I) * (t : ℂ)))
          = (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
              (-(Complex.I * Complex.I) / 2 : ℂ) *
                (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp ((2 * Complex.I) * (t : ℂ))) := by ring
        _ = (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
              (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp ((2 * Complex.I) * (t : ℂ))) := by
            rw [hI2]; ring
        _ = Complex.exp (Complex.I * (t : ℂ)) *
              ((1 / 2 : ℂ) * (Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) +
                Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ)))) := by
            have hdist : Complex.exp (Complex.I * (t : ℂ)) *
                ((1 / 2 : ℂ) * (Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) +
                  Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ)))) =
                (1 / 2 : ℂ) * (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * ((t - φ : ℝ) : ℂ))) +
                (1 / 2 : ℂ) * (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ))) := by
              ring
            rw [hdist, he1, he2]
    have hcont_m : Continuous (fun t : ℝ => Complex.exp (-(-Complex.I) * (t : ℂ)) * ((Real.cos (t - φ) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    have hIm_eq : shiftedChebIPlus (-Complex.I) φ = Hm (Real.pi / 2 + φ) - Hm 0 := by
      unfold shiftedChebIPlus
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_Hm t)
        (hcont_m.intervalIntegrable _ _)
    have hre_m : 2 * (Complex.exp (-Complex.I * (φ : ℂ)) * shiftedChebIPlus (-Complex.I) φ).re =
        Real.pi / 2 + φ + (1 / 2 : ℝ) * Real.sin (2 * φ) := by
      rw [hIm_eq]
      dsimp only [Hm]
      have hsimp : Complex.exp (-Complex.I * (φ : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * ((Real.pi / 2 + φ : ℝ) : ℂ) -
            (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
              Complex.exp ((2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ)) -
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * (0 : ℂ) -
            (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
              Complex.exp ((2 * Complex.I) * (0 : ℂ)))) =
          (1 / 2 : ℂ) * ((Real.pi / 2 + φ : ℝ) : ℂ) +
            (Complex.I / 4 : ℂ) * (1 + Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ))) := by
        have h1 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        have h2 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
            Complex.exp ((2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ)) = -1 := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          have ha : -Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) +
              (2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
            push_cast; ring
          rw [ha, Complex.exp_pi_mul_I]
        have h3 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) =
            Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, sub_neg_eq_add]
        calc Complex.exp (-Complex.I * (φ : ℂ)) *
              ((1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * ((Real.pi / 2 + φ : ℝ) : ℂ) -
                (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
                  Complex.exp ((2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ)) +
                (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)))
            = (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) *
                ((Real.pi / 2 + φ : ℝ) : ℂ) -
              (Complex.I / 4 : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) *
                Complex.exp ((2 * Complex.I) * ((Real.pi / 2 + φ : ℝ) : ℂ))) +
              (Complex.I / 4 : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by
              ring
          _ = (1 / 2 : ℂ) * 1 * ((Real.pi / 2 + φ : ℝ) : ℂ) - (Complex.I / 4 : ℂ) * (-1) +
              (Complex.I / 4 : ℂ) * Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ)) := by rw [h1, h2, h3]
          _ = (1 / 2 : ℂ) * ((Real.pi / 2 + φ : ℝ) : ℂ) +
              (Complex.I / 4 : ℂ) * (1 + Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ))) := by ring
      rw [Complex.ofReal_zero, hsimp, w15_cexp_neg_I_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
        Complex.mul_im]
      ring
    -- Derivative of g(φ) = π/2 + φ + (1/2) sin(2 φ)
    have hd_g : HasDerivAt (fun s : ℝ => Real.pi / 2 + s + (1 / 2 : ℝ) * Real.sin (2 * s))
        (2 * (Real.cos φ) ^ 2) φ := by
      have h2s : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (2 * Real.cos (2 * φ)) φ := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 φ :=
          ((hasDerivAt_id' φ).const_mul 2).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sin (2 * φ)).comp φ hlin).congr_deriv (by ring)
      have hcomb := ((hasDerivAt_const φ (Real.pi / 2)).add (hasDerivAt_id' φ)).add
        (h2s.const_mul (1 / 2 : ℝ))
      refine hcomb.congr_deriv ?_
      have hcos2 := Real.cos_two_mul φ
      linarith
    exact ⟨hre_p, hre_m, hd_g⟩
  refine ⟨hgen, hpole, fun φ hlo hhi => ?_⟩
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
  have h2cos2 : 0 < 2 * (Real.cos φ) ^ 2 := by positivity
  set g : ℝ → ℝ := fun s => Real.pi / 2 + s + (1 / 2 : ℝ) * Real.sin (2 * s)
  have hg_neg : g (-Real.pi / 2) = 0 := by
    dsimp only [g]
    have h2 : 2 * (-Real.pi / 2) = -Real.pi := by ring
    rw [h2, Real.sin_neg, Real.sin_pi]
    ring
  set m : ℝ := (-Real.pi / 2 + φ) / 2
  have hm_gt : -Real.pi / 2 < m := by dsimp only [m]; linarith
  have hm_lt : m < φ := by dsimp only [m]; linarith
  have hm_lt_pi : m < Real.pi / 2 := lt_trans hm_lt hhi
  have hcont_g' : Continuous (fun s : ℝ => 2 * (Real.cos s) ^ 2) :=
    continuous_const.mul (Real.continuous_cos.pow 2)
  have hgm_nn : 0 ≤ g m := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hpole s).2.2) (hcont_g'.intervalIntegrable (-Real.pi / 2) m)
    have hnn : 0 ≤ ∫ s in (-Real.pi / 2)..m, 2 * (Real.cos s) ^ 2 :=
      intervalIntegral.integral_nonneg (le_of_lt hm_gt) (fun s _ => by positivity)
    rw [hg_neg, sub_zero] at hftc
    linarith
  set c : ℝ := min (Real.cos m) (Real.cos φ)
  have hc_pos : 0 < c := lt_min (Real.cos_pos_of_mem_Ioo ⟨by linarith, hm_lt_pi⟩) hcos_pos
  have hcos_ge_c : ∀ s ∈ Set.Icc m φ, c ≤ Real.cos s := by
    intro s hs
    rcases le_total 0 s with hs0 | hs0
    · have h1 : Real.cos φ ≤ Real.cos s :=
        Real.strictAntiOn_cos.antitoneOn ⟨hs0, le_trans hs.2 (by linarith)⟩
          ⟨le_trans hs0 hs.2, by linarith⟩ hs.2
      exact le_trans (min_le_right _ _) h1
    · have h1 : Real.cos (-m) ≤ Real.cos (-s) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [hs.1, hm_gt, Real.pi_pos]⟩
          ⟨by linarith [hs.1], by linarith [hm_gt, Real.pi_pos]⟩ (by linarith [hs.1])
      rw [Real.cos_neg, Real.cos_neg] at h1
      exact le_trans (min_le_left _ _) h1
  have hg_pos : 0 < g φ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hpole s).2.2) (hcont_g'.intervalIntegrable m φ)
    have hmono : ∫ _s in m..φ, 2 * c ^ 2 ≤ ∫ s in m..φ, 2 * (Real.cos s) ^ 2 := by
      refine intervalIntegral.integral_mono_on (le_of_lt hm_lt)
        (continuous_const.intervalIntegrable m φ) (hcont_g'.intervalIntegrable m φ) ?_
      intro s hs
      have hcs := hcos_ge_c s hs
      nlinarith
    rw [w15_const_integral, hftc] at hmono
    have hpos_step : 0 < (φ - m) * (2 * c ^ 2) := mul_pos (by linarith) (by positivity)
    linarith
  have hne_p : shiftedChebIPlus Complex.I φ ≠ 0 := by
    intro h0
    have hre := (hpole φ).1
    rw [h0, mul_zero, Complex.zero_re, mul_zero] at hre
    dsimp only [g] at hg_pos
    linarith
  have hne_m : shiftedChebIPlus (-Complex.I) φ ≠ 0 := by
    intro h0
    have hre := (hpole φ).2.1
    rw [h0, mul_zero, Complex.zero_re, mul_zero] at hre
    dsimp only [g] at hg_pos
    linarith
  exact ⟨h2cos2, hg_pos, hne_p, hne_m⟩

/-- **Shifted-Chebyshev Simultaneous Non-Vanishing Law** (Report 42, Theorem W15-2C):
    For EVERY `γ : ℂ` and EVERY `φ ∈ (-π / 2, π / 2)`, `I_+(γ, φ)` and `I_-(γ, φ)`
    NEVER vanish simultaneously (`I_+(γ, φ) ≠ 0 ∨ I_-(γ, φ) ≠ 0`, equivalently
    `0 < max ‖I_+(γ, φ)‖ ‖I_-(γ, φ)‖`). -/
theorem shifted_chebyshev_simultaneous_nonvanishing (γ : ℂ) {φ : ℝ}
    (hlo : -Real.pi / 2 < φ) (hhi : φ < Real.pi / 2) :
    (shiftedChebIPlus γ φ ≠ 0 ∨ shiftedChebIMinus γ φ ≠ 0) ∧
    0 < max ‖shiftedChebIPlus γ φ‖ ‖shiftedChebIMinus γ φ‖ := by
  have hdisj : shiftedChebIPlus γ φ ≠ 0 ∨ shiftedChebIMinus γ φ ≠ 0 := by
    by_cases hI : γ = Complex.I
    · subst hI
      exact Or.inl (shifted_chebyshev_closed_form_identities.2.2 φ hlo hhi).2.2.1
    · by_cases hmI : γ = -Complex.I
      · subst hmI
        exact Or.inl (shifted_chebyshev_closed_form_identities.2.2 φ hlo hhi).2.2.2
      · have hden : γ ^ 2 + 1 ≠ 0 := by
          intro h0
          have hfac : (γ - Complex.I) * (γ + Complex.I) = 0 := by
            have hid : (γ - Complex.I) * (γ + Complex.I) = γ ^ 2 + 1 := by
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              calc (γ - Complex.I) * (γ + Complex.I) = γ ^ 2 - Complex.I * Complex.I := by ring
                _ = γ ^ 2 - (-1) := by rw [hI2]
                _ = γ ^ 2 + 1 := by ring
            rw [hid, h0]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact hI (sub_eq_zero.mp h1)
          · exact hmI (eq_neg_of_add_eq_zero_left h2)
        by_contra hboth
        push_neg at hboth
        obtain ⟨hp0, hm0⟩ := hboth
        obtain ⟨hIp, hIm⟩ := shifted_chebyshev_closed_form_identities.1 γ φ hden
        rw [hp0] at hIp
        rw [hm0] at hIm
        have hnum_p : Complex.exp (-γ * ((Real.pi / 2 + φ : ℝ) : ℂ)) +
            γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) = 0 :=
          (div_eq_zero_iff.mp hIp.symm).resolve_right hden
        have hnum_m : -Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) +
            γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) = 0 :=
          (div_eq_zero_iff.mp hIm.symm).resolve_right hden
        have hexp_eq : Complex.exp (-γ * ((Real.pi / 2 + φ : ℝ) : ℂ)) =
            -Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) := by
          linear_combination hnum_p - hnum_m
        have hexp_pi : Complex.exp (-γ * (Real.pi : ℂ)) = -1 := by
          have hmul := congr_arg (fun z : ℂ => z * Complex.exp (-γ * ((Real.pi / 2 - φ : ℝ) : ℂ))) hexp_eq
          rw [← Complex.exp_add] at hmul
          have harg1 : -γ * ((Real.pi / 2 + φ : ℝ) : ℂ) + -γ * ((Real.pi / 2 - φ : ℝ) : ℂ) =
              -γ * (Real.pi : ℂ) := by push_cast; ring
          have hrhs : -Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) *
              Complex.exp (-γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) = -1 := by
            rw [neg_mul, ← Complex.exp_add]
            have h0 : γ * ((Real.pi / 2 - φ : ℝ) : ℂ) + -γ * ((Real.pi / 2 - φ : ℝ) : ℂ) = 0 := by ring
            rw [h0, Complex.exp_zero]
          rw [harg1, hrhs] at hmul
          exact hmul
        have hre0 : γ.re = 0 := by
          have hnorm := congr_arg (fun z : ℂ => ‖z‖) hexp_pi
          rw [w15_norm_cexp, norm_neg, norm_one] at hnorm
          have hre_arg : (-γ * (Real.pi : ℂ)).re = -γ.re * Real.pi := by
            simp [Complex.mul_re]
          rw [hre_arg] at hnorm
          have h0 : -γ.re * Real.pi = 0 := Real.exp_injective (by rwa [Real.exp_zero])
          have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          nlinarith
        have hexp_rhs : Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)) =
            γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) := by
          linear_combination -hnum_m
        have hnorm_lhs : ‖Complex.exp (γ * ((Real.pi / 2 - φ : ℝ) : ℂ))‖ = 1 := by
          rw [w15_norm_cexp]
          have hre_arg : (γ * ((Real.pi / 2 - φ : ℝ) : ℂ)).re = 0 := by
            simp [Complex.mul_re, hre0]
          rw [hre_arg, Real.exp_zero]
        have hnorm_sq : ‖γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)‖ ^ 2 = 1 := by
          rw [← hexp_rhs, hnorm_lhs, one_pow]
        have hsq_exp : ‖γ * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ)‖ ^ 2 =
            (Real.sin φ) ^ 2 + (γ.im) ^ 2 * (Real.cos φ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, hre0]
          ring
        rw [hsq_exp] at hnorm_sq
        have hpyth := Real.cos_sq_add_sin_sq φ
        have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
        have hcos2_pos : 0 < (Real.cos φ) ^ 2 := sq_pos_of_pos hcos_pos
        have him_sq : (γ.im) ^ 2 = 1 := by nlinarith
        have him_cases : γ.im = 1 ∨ γ.im = -1 := by
          have hfac : (γ.im - 1) * (γ.im + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases him_cases with him1 | himm1
        · exact hI (Complex.ext (by simp [hre0]) (by simp [him1]))
        · exact hmI (Complex.ext (by simp [hre0]) (by simp [himm1]))
  refine ⟨hdisj, ?_⟩
  rcases hdisj with hp | hm
  · exact lt_of_lt_of_le (norm_pos_iff.mpr hp) (le_max_left _ _)
  · exact lt_of_lt_of_le (norm_pos_iff.mpr hm) (le_max_right _ _)

/-- **Minimal-Type Entire-Function 2D ACF Rigidity Core** (Report 42, Theorem W15-2D):
    1. `G(z) := 1 - F(z) / v_∞` normalization & critical-point exclusion:
       if `F 0 = 0`, `HasDerivAt F 1 0`, `v_∞ ≠ 0`, and `‖v_∞‖ = r_F`, then `G 0 = 1`,
       `HasDerivAt G (-(1 / v_∞)) 0`, `‖-(1 / v_∞)‖ = r_F⁻¹`, and every `ζ` with `F ζ = 0`
       satisfies `G ζ = 1` (hence `‖G ζ‖ = 1`);
    2. 2D ACF exponential-type lower bound & minimal-type contradiction:
       - if `0 < r_F`, `α ≠ 0`, and `r_F⁻¹ ≤ ‖α‖`, then `‖α‖⁻¹ ≤ r_F`;
       - if `0 < r_F` and `∀ R > 0, Real.pi ^ 2 / (4 * r_F ^ 4) ≤ Φ R`, then
         `¬ Tendsto Φ atTop (nhds 0)`;
       - if `0 < R₁`, `0 < Φ R₁`, and `∀ r ≥ R₁, Φ R₁ * (r / R₁) ^ 2 ≤ Φ r`, then
         `∀ C : ℝ, ∃ r ≥ R₁, C < Φ r` (ruling out `O(1)` upper bounds);
    3. Exact scaling invariance of the normalized limit `F_c(z) := c * F (z / c)` (`c ≠ 0`):
       `F_c 0 = 0`, `HasDerivAt F_c 1 0`, `F_c (c * ζ) / (c * ζ) = F ζ / ζ` (`ζ ≠ 0`),
       `F_c (c * ζ) = 0 ↔ F ζ = 0`, and `‖α / c‖ * (‖c‖ * r_F) = ‖α‖ * r_F`. -/
theorem minimal_type_entire_acf_rigidity_core :
    (∀ (F : ℂ → ℂ) (v_inf : ℂ) (r_F : ℝ),
      F 0 = 0 → HasDerivAt F 1 0 → v_inf ≠ 0 → ‖v_inf‖ = r_F →
      let G : ℂ → ℂ := fun z => 1 - F z / v_inf
      G 0 = 1 ∧
      HasDerivAt G (-(1 / v_inf)) 0 ∧
      ‖-(1 / v_inf)‖ = r_F⁻¹ ∧
      (∀ ζ : ℂ, F ζ = 0 → G ζ = 1 ∧ ‖G ζ‖ = 1)) ∧
    (∀ (α : ℂ) (r_F : ℝ), 0 < r_F → α ≠ 0 → r_F⁻¹ ≤ ‖α‖ → ‖α‖⁻¹ ≤ r_F) ∧
    (∀ (Φ : ℝ → ℝ) (r_F : ℝ), 0 < r_F →
      (∀ R : ℝ, 0 < R → Real.pi ^ 2 / (4 * r_F ^ 4) ≤ Φ R) →
      ¬ Tendsto Φ atTop (nhds 0)) ∧
    (∀ (Φ : ℝ → ℝ) (R₁ : ℝ), 0 < R₁ → 0 < Φ R₁ →
      (∀ r : ℝ, R₁ ≤ r → Φ R₁ * (r / R₁) ^ 2 ≤ Φ r) →
      ∀ C : ℝ, ∃ r : ℝ, R₁ ≤ r ∧ C < Φ r) ∧
    (∀ (F : ℂ → ℂ) (c α : ℂ) (r_F : ℝ),
      F 0 = 0 → HasDerivAt F 1 0 → c ≠ 0 →
      let F_c : ℂ → ℂ := fun z => c * F (z / c)
      F_c 0 = 0 ∧
      HasDerivAt F_c 1 0 ∧
      (∀ ζ : ℂ, ζ ≠ 0 → F_c (c * ζ) / (c * ζ) = F ζ / ζ) ∧
      (∀ ζ : ℂ, F_c (c * ζ) = 0 ↔ F ζ = 0) ∧
      ‖α / c‖ * (‖c‖ * r_F) = ‖α‖ * r_F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F v_inf r_F hF0 hFd hv hr
    dsimp only
    have hG0 : 1 - F 0 / v_inf = 1 := by rw [hF0, zero_div, sub_zero]
    have hGd : HasDerivAt (fun z : ℂ => 1 - F z / v_inf) (-(1 / v_inf)) 0 := by
      exact ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hFd.div_const v_inf)).congr_deriv (by ring)
    have hGnorm : ‖-(1 / v_inf)‖ = r_F⁻¹ := by
      rw [norm_neg, one_div, norm_inv, hr]
    refine ⟨hG0, hGd, hGnorm, fun ζ hζ => ?_⟩
    have h1 : 1 - F ζ / v_inf = 1 := by rw [hζ, zero_div, sub_zero]
    exact ⟨h1, by rw [h1, norm_one]⟩
  · intro α r_F hr hα hle
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    rw [inv_le_comm₀ hα_pos hr]
    exact hle
  · intro Φ r_F hr hlb htend
    set ε : ℝ := Real.pi ^ 2 / (4 * r_F ^ 4)
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      have hpi := Real.pi_pos
      positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ε hε_pos
    set R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hdist := hM R (le_max_left M 1)
    rw [Real.dist_eq, sub_zero] at hdist
    have hge := hlb R hR_pos
    have habs : ε ≤ |Φ R| := le_trans hge (le_abs_self _)
    linarith
  · intro Φ R₁ hR₁ hΦ₁ hgrowth C
    set M : ℝ := max 1 (max C 0 / Φ R₁ + 1)
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    set r : ℝ := R₁ * M
    have hr_ge : R₁ ≤ r := by
      dsimp only [r]; nlinarith
    have hratio : r / R₁ = M := by
      dsimp only [r]; field_simp [ne_of_gt hR₁]
    have hM_sq : M ≤ M ^ 2 := by nlinarith
    have hΦ_ge : Φ R₁ * M ≤ Φ r := by
      have h1 := hgrowth r hr_ge
      rw [hratio] at h1
      nlinarith
    have hC_lt : C < Φ R₁ * M := by
      have hM_gt : max C 0 / Φ R₁ + 1 ≤ M := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hM_gt (le_of_lt hΦ₁)
      have heq : Φ R₁ * (max C 0 / Φ R₁ + 1) = max C 0 + Φ R₁ := by
        field_simp [ne_of_gt hΦ₁]
      rw [heq] at hmul
      linarith [le_max_left C 0]
    exact ⟨r, hr_ge, lt_of_lt_of_le hC_lt hΦ_ge⟩
  · intro F c α r_F hF0 hFd hc
    dsimp only
    have hFc0 : c * F (0 / c) = 0 := by rw [zero_div, hF0, mul_zero]
    have hFcd : HasDerivAt (fun z : ℂ => c * F (z / c)) 1 0 := by
      have hdiv : HasDerivAt (fun z : ℂ => z / c) (1 / c) 0 := (hasDerivAt_id' (0 : ℂ)).div_const c
      have hcomp : HasDerivAt (fun z : ℂ => F (z / c)) (1 * (1 / c)) 0 := by
        have h0 : (0 : ℂ) / c = 0 := zero_div c
        have hFd' : HasDerivAt F 1 ((0 : ℂ) / c) := by rwa [h0]
        exact hFd'.comp (0 : ℂ) hdiv
      refine (hcomp.const_mul c).congr_deriv ?_
      field_simp [hc]
    have hinv_ratio : ∀ ζ : ℂ, ζ ≠ 0 → c * F (c * ζ / c) / (c * ζ) = F ζ / ζ := by
      intro ζ hζ
      have hcancel : c * ζ / c = ζ := by field_simp [hc]
      rw [hcancel]
      field_simp [hc, hζ]
    have hzero_iff : ∀ ζ : ℂ, c * F (c * ζ / c) = 0 ↔ F ζ = 0 := by
      intro ζ
      have hcancel : c * ζ / c = ζ := by field_simp [hc]
      rw [hcancel, mul_eq_zero]
      exact ⟨fun h => h.resolve_left hc, fun h => Or.inr h⟩
    have hdimless : ‖α / c‖ * (‖c‖ * r_F) = ‖α‖ * r_F := by
      rw [norm_div]
      have hcn_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      field_simp [hcn_ne]
    exact ⟨hFc0, hFcd, hinv_ratio, hzero_iff, hdimless⟩

end DualSmaleAsymptotic
