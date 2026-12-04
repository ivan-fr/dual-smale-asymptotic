/-
  DualSmaleAsymptotic/EffectiveLock1Reduction.lean

  Module 29 — Unconditional Step 1 Second-Order Laplace Asymptotic, Universal
  Outer-Tail Monotonicity, and Non-Circular Reduction of Lock 1 for Any Mathlib
  Polynomial `P : Polynomial ℂ`.

  Mathematical Architecture (proved inside the Lean 4 kernel):
    1. Empirical Second Moment & Non-Circular Lock 1 Input:
         - `meanSq m w = (1 / m) * ∑ k, (w k) ^ 2` (empirical second complex moment `m₂`).
         - `m2Plus n w = max 1 (Re (m₂ / m₁ ^ 2))` with `1 ≤ m2Plus n w` and
           `m2Plus n w ≤ (1 / ‖meanW (n - 1) w‖) ^ 2` for `meanW ≠ 0`.
         - `Lock1PotentialAndTailInput`: packages purely the Quantitative Conjecture P1
           modulus margin (`1 + M₂₊ * Δ_tilde ≤ ‖w_{j_*}‖ / ‖m₁‖`) and the outer
           escape-contour tail bound between `starRingEnd ℂ m₁` and `ζ_{j_*}`, without
           referencing `dualSmaleMaxPoly` or `1 < M`.
    2. Cubic Weierstrass Factor Bound, Quadratic Exponential Perturbation, & Gamma Integrals:
         - `cubic_weierstrass_factor_bound`: for `‖z‖ ≤ 1 / 100`,
             `‖(1 - z) * Complex.exp (z + z ^ 2 / 2) - 1‖ ≤ (337 / 1000) * ‖z‖ ^ 3`,
           proved directly via real/imaginary FTC projection without `Complex.log`.
         - `norm_exp_sub_one_sub_le`: for all `w : ℂ`,
             `‖Complex.exp w - 1 - w‖ ≤ (‖w‖ ^ 2 / 2) * Real.exp ‖w‖`.
         - Exact truncated Laplace integrals (`integral_exp_neg_eq`, `integral_sq_mul_exp_neg_eq`)
           and gamma-integral upper bounds (`integral_cube_mul_exp_neg_le`,
           `integral_pow4_mul_exp_neg_le`).
    3. Unconditional Step 1 Second-Order Laplace Asymptotic (`step1_second_order_asymptotic_poly`):
         - Splits `[0, 1 / R] = [0, 1 / (100 * R)] ∪ [1 / (100 * R), 1 / R]`.
         - On `[0, 1 / (100 * R)]`, uses `cubic_weierstrass_factor_bound`,
           `norm_exp_sub_one_sub_le`, and the gamma bounds to control both the truncation
           error (`≤ 1.05 * exp (-S₁ / 2)`) and the remainder integral
           (`≤ (3.08 * R ^ 4 + 2.07 * R ^ 3) / (n - 1) ^ 2`).
         - On `[1 / (100 * R), 1 / R]`, uses Module 2's `amgm_tail_decay_avg` to bound the
           outer segment by `2 * exp (-S₁ / 2)`.
    4. Universal Outer-Tail Monotonicity & Non-Circular Lock 1 Deduction:
         - `quad_exp_tail_antitone`: for `α > 0` and `2 / α ≤ x ≤ y`,
             `y ^ 2 * Real.exp (-α * y) ≤ x ^ 2 * Real.exp (-α * x)`.
         - `lock1_outer_tail_lt_half_half`: extends the Wave-10 fixed-point bound at
           `N = 7.85 × 10^10` to every `n ≥ 78500000000`.
         - `lock1_exceeds_one_of_potential_and_tail_poly`,
           `lock1EffectiveAnalyticHyp_of_potential_and_tail`, and
           `lock1EffectiveAnalyticHyp_of_potential_and_tail_half_half`:
           deduce `1 < dualSmaleMaxPoly P n hP.hn ζ` from `Lock1PotentialAndTailInput`.
         - Non-circular Main Theorem 1 assemblies (`main_theorem_1_noncircular_half_half_poly`
           and `main_theorem_1_noncircular_lemniscate_poly`) combining unconditional Lock 2,
           Lock 3 (`Lock3RoucheAnalyticInput` or `LemniscateConnectedAndCapacity`), and
           `Lock1PotentialAndTailInput`.
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.WeierstrassAndStability
import DualSmaleAsymptotic.N0CrusherCore
import DualSmaleAsymptotic.SuperCrusherCore
import DualSmaleAsymptotic.ValleyBridgeCore
import DualSmaleAsymptotic.MainTheoremAndLock3
import DualSmaleAsymptotic.PrincipalUnivalenceLock3
import DualSmaleAsymptotic.UnconditionalLock2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 0: Empirical Second Moment, `m2Plus`, & Non-Circular Lock 1 Input -/

/-- Empirical second complex moment `m₂ = (1 / m) * ∑ k, (w k) ^ 2`. -/
noncomputable def meanSq (m : ℕ) (w : Fin m → ℂ) : ℂ :=
  ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ k : Fin m, (w k) ^ 2

/-- Rotation-invariant second-moment factor `M₂₊ = max (1, Re (m₂ / m₁ ^ 2))`. -/
noncomputable def m2Plus (n : ℕ) (w : Fin (n - 1) → ℂ) : ℝ :=
  max 1 (((meanW (n - 1) w)⁻¹ ^ 2 * meanSq (n - 1) w).re)

/-- Non-circular potential-theoretic and outer-contour input for Lock 1:
    in the high-variance, non-zero-mean regime `1 / R₀ < ‖meanW‖` and `55 / 100 < V`,
    there exists a critical index `j_star` witnessing both the Quantitative Conjecture P1
    modulus margin and the outer escape-contour tail bound from `starRingEnd ℂ (meanW)`
    to `ζ j_star`. -/
structure Lock1PotentialAndTailInput (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) (R₀ c_star Δ_tilde : ℝ) : Prop where
  witness :
    1 / R₀ < ‖meanW (n - 1) (invCrit ζ)‖ →
    (55 / 100 : ℝ) < (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 * varAbs (n - 1) (invCrit ζ) →
    ∃ j_star : Fin (n - 1),
      1 + m2Plus n (invCrit ζ) * Δ_tilde ≤
        ‖invCrit ζ j_star‖ / ‖meanW (n - 1) (invCrit ζ)‖ ∧
      ‖(n : ℂ) * invCrit ζ j_star *
          (P.eval (ζ j_star) - P.eval (starRingEnd ℂ (meanW (n - 1) (invCrit ζ))))‖ ≤
        (65 / 10 : ℝ) * R₀ * (n : ℝ) ^ 2 *
          Real.exp (-((999 / 1000 : ℝ) * c_star * ((n : ℝ) - 1)))

/-- Lower bound `1 ≤ m2Plus n w`. -/
theorem one_le_m2Plus (n : ℕ) (w : Fin (n - 1) → ℂ) : 1 ≤ m2Plus n w :=
  le_max_left _ _

/-- Scale equivariance of `meanSq`: `meanSq m (fun k => c * w k) = c ^ 2 * meanSq m w`. -/
theorem meanSq_scale (m : ℕ) (w : Fin m → ℂ) (c : ℂ) :
    meanSq m (fun k => c * w k) = c ^ 2 * meanSq m w := by
  unfold meanSq
  have hterm : ∀ k : Fin m, (c * w k) ^ 2 = c ^ 2 * (w k) ^ 2 := fun k => mul_pow c (w k) 2
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

/-- Unit-disk bound `‖meanSq m w‖ ≤ 1` whenever `1 ≤ m` and `∀ k, ‖w k‖ ≤ 1`. -/
theorem norm_meanSq_le_one {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ)
    (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) :
    ‖meanSq m w‖ ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  unfold meanSq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum : ‖∑ k : Fin m, (w k) ^ 2‖ ≤ (m : ℝ) := by
    calc ‖∑ k : Fin m, (w k) ^ 2‖
        ≤ ∑ k : Fin m, ‖(w k) ^ 2‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖w k‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro k _; exact norm_pow (w k) 2
      _ ≤ ∑ _k : Fin m, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro k _
            have h1 := pow_le_pow_left₀ (norm_nonneg (w k)) (hw k) 2
            simpa [one_pow] using h1
      _ = (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc (1 / (m : ℝ)) * ‖∑ k : Fin m, (w k) ^ 2‖
      ≤ (1 / (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hm_ne

/-- Upper bound `m2Plus n w ≤ (1 / ‖meanW (n - 1) w‖) ^ 2` for unit-disk vectors with nonzero mean. -/
theorem m2Plus_le_inv_norm_meanW_sq {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (hw : ∀ k : Fin (n - 1), ‖w k‖ ≤ 1) (hm1 : meanW (n - 1) w ≠ 0) :
    m2Plus n w ≤ (1 / ‖meanW (n - 1) w‖) ^ 2 := by
  have hm : 1 ≤ n - 1 := by omega
  have hnorm_pos : 0 < ‖meanW (n - 1) w‖ := norm_pos_iff.mpr hm1
  have hnorm_le1 : ‖meanW (n - 1) w‖ ≤ 1 := norm_meanW_le_one hm w hw
  have hR_ge1 : 1 ≤ 1 / ‖meanW (n - 1) w‖ := by
    rw [le_div_iff₀ hnorm_pos, one_mul]
    exact hnorm_le1
  have h1_le_R2 : (1 : ℝ) ≤ (1 / ‖meanW (n - 1) w‖) ^ 2 := by
    simpa [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hR_ge1 2
  have hre_le : (((meanW (n - 1) w)⁻¹ ^ 2 * meanSq (n - 1) w).re) ≤
      (1 / ‖meanW (n - 1) w‖) ^ 2 := by
    have hm2_le1 : ‖meanSq (n - 1) w‖ ≤ 1 := norm_meanSq_le_one hm w hw
    calc (((meanW (n - 1) w)⁻¹ ^ 2 * meanSq (n - 1) w).re)
        ≤ ‖(meanW (n - 1) w)⁻¹ ^ 2 * meanSq (n - 1) w‖ := Complex.re_le_norm _
      _ = ‖meanW (n - 1) w‖⁻¹ ^ 2 * ‖meanSq (n - 1) w‖ := by rw [norm_mul, norm_pow, norm_inv]
      _ = (1 / ‖meanW (n - 1) w‖) ^ 2 * ‖meanSq (n - 1) w‖ := by rw [one_div]
      _ ≤ (1 / ‖meanW (n - 1) w‖) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hm2_le1 (sq_nonneg _)
      _ = (1 / ‖meanW (n - 1) w‖) ^ 2 := mul_one _
  exact max_le h1_le_R2 hre_le

/-! ### Part 1: Cubic Weierstrass Factor Bound, Quadratic Exponential Bound, & Gamma Integrals -/

private lemma l1_ofReal_exp (r : ℝ) : ((Real.exp r : ℝ) : ℂ) = Complex.exp (r : ℂ) := by
  apply Complex.ext
  · simp [Complex.exp_re]
  · simp [Complex.exp_im]

private lemma l1_norm_conj (z : ℂ) : ‖starRingEnd ℂ z‖ = ‖z‖ := by
  have hsq : ‖starRingEnd ℂ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [norm_nonneg (starRingEnd ℂ z), norm_nonneg z]

private lemma l1_exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [hcancel] at hmul
  linarith

set_option maxHeartbeats 600000 in
/-- **Exact Cubic Weierstrass Canonical Factor Bound** (without `Complex.log`):
    For every `z : ℂ` with `‖z‖ ≤ 1 / 100`,
      `‖(1 - z) * Complex.exp (z + z ^ 2 / 2) - 1‖ ≤ (337 / 1000) * ‖z‖ ^ 3`. -/
theorem cubic_weierstrass_factor_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 100) :
    ‖(1 - z) * Complex.exp (z + z ^ 2 / 2) - 1‖ ≤ (337 / 1000 : ℝ) * ‖z‖ ^ 3 := by
  set w : ℂ := (1 - z) * Complex.exp (z + z ^ 2 / 2) - 1
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set a : ℝ := w.re / ‖w‖
    set b : ℝ := w.im / ‖w‖
    set x : ℝ := z.re
    set y : ℝ := z.im
    set p : ℝ := (x ^ 2 - y ^ 2) / 2
    set q : ℝ := x * y
    set c3 : ℝ := x ^ 3 - 3 * x * y ^ 2
    set s3 : ℝ := 3 * x ^ 2 * y - y ^ 3
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hz_sq : x ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by
      dsimp only [x, y]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : a * w.re + b * w.im = ‖w‖ := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    let φ : ℝ → ℝ := fun t => t * x + t ^ 2 * p
    let θ : ℝ → ℝ := fun t => t * y + t ^ 2 * q
    let u : ℝ → ℝ := fun t =>
      Real.exp (φ t) * ((1 - t * x) * Real.cos (θ t) + (t * y) * Real.sin (θ t))
    let v : ℝ → ℝ := fun t =>
      Real.exp (φ t) * ((1 - t * x) * Real.sin (θ t) - (t * y) * Real.cos (θ t))
    let u' : ℝ → ℝ := fun t =>
      -(t ^ 2) * Real.exp (φ t) * (c3 * Real.cos (θ t) - s3 * Real.sin (θ t))
    let v' : ℝ → ℝ := fun t =>
      -(t ^ 2) * Real.exp (φ t) * (c3 * Real.sin (θ t) + s3 * Real.cos (θ t))
    have hu0 : u 0 = 1 := by simp [u, φ, θ]
    have hv0 : v 0 = 0 := by simp [v, φ, θ]
    have hphase_re : (z + z ^ 2 / 2).re = φ 1 := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [Complex.add_re, h2, Complex.div_ofReal_re, sq, Complex.mul_re z z]
      dsimp only [φ, x, y, p]
      ring
    have hphase_im : (z + z ^ 2 / 2).im = θ 1 := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [Complex.add_im, h2, Complex.div_ofReal_im, sq, Complex.mul_im z z]
      dsimp only [θ, x, y, q]
      ring
    have hu1 : u 1 = w.re + 1 := by
      dsimp only [u, w]
      rw [Complex.sub_re ((1 - z) * Complex.exp (z + z ^ 2 / 2)) 1, Complex.one_re,
        Complex.mul_re (1 - z) (Complex.exp (z + z ^ 2 / 2)),
        Complex.sub_re 1 z, Complex.sub_im 1 z, Complex.one_re, Complex.one_im,
        Complex.exp_re, Complex.exp_im, hphase_re, hphase_im]
      dsimp only [x, y]
      ring
    have hv1 : v 1 = w.im := by
      dsimp only [v, w]
      rw [Complex.sub_im ((1 - z) * Complex.exp (z + z ^ 2 / 2)) 1, Complex.one_im,
        Complex.mul_im (1 - z) (Complex.exp (z + z ^ 2 / 2)),
        Complex.sub_re 1 z, Complex.sub_im 1 z, Complex.one_re, Complex.one_im,
        Complex.exp_re, Complex.exp_im, hphase_re, hphase_im]
      dsimp only [x, y]
      ring
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (x + 2 * t * p) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const x
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * p) (2 * t * p) t := by
        refine (((hasDerivAt_id' t).pow 2).mul_const p).congr_deriv ?_
        simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
          pow_one, mul_one]
      exact h1.add h2
    have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (y + 2 * t * q) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * q) (2 * t * q) t := by
        refine (((hasDerivAt_id' t).pow 2).mul_const q).congr_deriv ?_
        simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
          pow_one, mul_one]
      exact h1.add h2
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := by
      intro t
      have he := (hφ_deriv t).exp
      have h1x : HasDerivAt (fun s : ℝ => 1 - s * x) (-x) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).mul_const x)
        exact h.congr_deriv (by ring)
      have hy : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      have hcos := (hθ_deriv t).cos
      have hsin := (hθ_deriv t).sin
      refine (he.mul ((h1x.mul hcos).add (hy.mul hsin))).congr_deriv ?_
      dsimp only [u', p, q, c3, s3]
      ring
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
      intro t
      have he := (hφ_deriv t).exp
      have h1x : HasDerivAt (fun s : ℝ => 1 - s * x) (-x) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).mul_const x)
        exact h.congr_deriv (by ring)
      have hy : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      have hcos := (hθ_deriv t).cos
      have hsin := (hθ_deriv t).sin
      refine (he.mul ((h1x.mul hsin).sub (hy.mul hcos))).congr_deriv ?_
      dsimp only [v', p, q, c3, s3]
      ring
    set E0 : ℝ := Real.exp (1005 / 100000 : ℝ)
    let ψ : ℝ → ℝ := fun t => (E0 * ‖z‖ ^ 3 / 3) * t ^ 3 - (a * u t + b * v t)
    let ψ' : ℝ → ℝ := fun t => (E0 * ‖z‖ ^ 3) * t ^ 2 - (a * u' t + b * v' t)
    have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
      intro t
      have hcu : HasDerivAt (fun s : ℝ => (E0 * ‖z‖ ^ 3 / 3) * s ^ 3) ((E0 * ‖z‖ ^ 3) * t ^ 2) t := by
        refine (((hasDerivAt_id' t).pow 3).const_mul (E0 * ‖z‖ ^ 3 / 3)).congr_deriv ?_
        simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
        ring
      exact hcu.sub (((hu t).const_mul a).add ((hv t).const_mul b))
    have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
      intro t ht
      have hcs_trig : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
      have huv'_sq : (u' t) ^ 2 + (v' t) ^ 2 = (t ^ 2 * Real.exp (φ t) * ‖z‖ ^ 3) ^ 2 := by
        dsimp only [u', v']
        have h1 : (c3 * Real.cos (θ t) - s3 * Real.sin (θ t)) ^ 2 +
            (c3 * Real.sin (θ t) + s3 * Real.cos (θ t)) ^ 2 =
            (x ^ 2 + y ^ 2) ^ 3 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by
          dsimp only [c3, s3]; ring
        rw [hcs_trig, mul_one, hz_sq] at h1
        linear_combination (t ^ 2 * Real.exp (φ t)) ^ 2 * h1
      have hdot_le : a * u' t + b * v' t ≤ t ^ 2 * Real.exp (φ t) * ‖z‖ ^ 3 := by
        have hsq : (a * u' t + b * v' t) ^ 2 ≤ (t ^ 2 * Real.exp (φ t) * ‖z‖ ^ 3) ^ 2 := by
          have hid : (a * u' t + b * v' t) ^ 2 + (a * v' t - b * u' t) ^ 2 =
              (a ^ 2 + b ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, huv'_sq] at hid
          linarith only [hid, sq_nonneg (a * v' t - b * u' t)]
        have hrhs_nn : 0 ≤ t ^ 2 * Real.exp (φ t) * ‖z‖ ^ 3 :=
          mul_nonneg (mul_nonneg (sq_nonneg t) (le_of_lt (Real.exp_pos _))) (pow_nonneg (norm_nonneg z) 3)
        exact le_of_sq_le_sq hsq hrhs_nn
      have hφ_le : φ t ≤ 1005 / 100000 := by
        dsimp only [φ]
        have hx_le : x ≤ ‖z‖ := Complex.re_le_norm z
        have htx : t * x ≤ 1 / 100 := by
          calc t * x ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left hx_le ht.1
            _ ≤ 1 * (1 / 100 : ℝ) := mul_le_mul ht.2 hz (norm_nonneg z) (by norm_num)
            _ = 1 / 100 := one_mul _
        have hp_le : p ≤ ‖z‖ ^ 2 / 2 := by
          dsimp only [p]
          linarith only [hz_sq, sq_nonneg y]
        have hz2_le : ‖z‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
        have ht2_le : t ^ 2 ≤ 1 := by
          simpa [one_pow] using pow_le_pow_left₀ ht.1 ht.2 2
        have ht2p : t ^ 2 * p ≤ (1 / 100 : ℝ) ^ 2 / 2 := by
          calc t ^ 2 * p ≤ t ^ 2 * (‖z‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left hp_le (sq_nonneg t)
            _ ≤ 1 * ((1 / 100 : ℝ) ^ 2 / 2) :=
                mul_le_mul ht2_le (by linarith only [hz2_le]) (by positivity) (by norm_num)
            _ = (1 / 100 : ℝ) ^ 2 / 2 := one_mul _
        linarith only [htx, ht2p]
      have hexp_le : Real.exp (φ t) ≤ E0 := Real.exp_le_exp.mpr hφ_le
      have hbound : t ^ 2 * Real.exp (φ t) * ‖z‖ ^ 3 ≤ (E0 * ‖z‖ ^ 3) * t ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg t)) (pow_nonneg (norm_nonneg z) 3)
        have heq : t ^ 2 * E0 * ‖z‖ ^ 3 = (E0 * ‖z‖ ^ 3) * t ^ 2 := by ring
        linarith only [h1, heq]
      exact sub_nonneg.mpr (le_trans hdot_le hbound)
    have hcont : Continuous ψ' := by dsimp only [ψ', u', v', φ, θ]; fun_prop
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ t) (hcont.intervalIntegrable 0 1)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ψ' t :=
      intervalIntegral.integral_nonneg (by norm_num) hψ'_nn
    have hdiff : ψ 1 - ψ 0 = E0 * ‖z‖ ^ 3 / 3 - ‖w‖ := by
      dsimp only [ψ]
      rw [one_pow, zero_pow (by norm_num : 3 ≠ 0), mul_one, mul_zero, hu0, hv0, hu1, hv1]
      linear_combination -hab_dot
    have hw_le : ‖w‖ ≤ (E0 / 3) * ‖z‖ ^ 3 := by
      have heq : E0 * ‖z‖ ^ 3 / 3 = (E0 / 3) * ‖z‖ ^ 3 := by ring
      linarith only [hftc, hnonneg, hdiff, heq]
    have hE0_le : E0 / 3 ≤ 337 / 1000 := by
      have h1 : (98995 / 100000 : ℝ) ≤ Real.exp (-(1005 / 100000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1005 / 100000 : ℝ))]
      have hpos : 0 < E0 := Real.exp_pos _
      have hcancel : Real.exp (-(1005 / 100000 : ℝ)) * E0 = 1 := by
        dsimp only [E0]
        rw [← Real.exp_add]
        norm_num
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      rw [hcancel] at hmul
      linarith only [hmul]
    exact le_trans hw_le (mul_le_mul_of_nonneg_right hE0_le (pow_nonneg (norm_nonneg z) 3))

set_option maxHeartbeats 400000 in
/-- **Quadratic Complex Exponential Perturbation Bound**:
    For every `w : ℂ`, `‖Complex.exp w - 1 - w‖ ≤ (‖w‖ ^ 2 / 2) * Real.exp ‖w‖`. -/
theorem norm_exp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ (‖w‖ ^ 2 / 2) * Real.exp ‖w‖ := by
  set d : ℂ := Complex.exp w - 1 - w
  by_cases hd : d = 0
  · rw [hd, norm_zero]
    positivity
  · have hr_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hr_ne : ‖d‖ ≠ 0 := ne_of_gt hr_pos
    set a : ℝ := d.re / ‖d‖
    set b : ℝ := d.im / ‖d‖
    set x : ℝ := w.re
    set y : ℝ := w.im
    have hd_sq : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hw_sq : x ^ 2 + y ^ 2 = ‖w‖ ^ 2 := by
      dsimp only [x, y]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hd_sq
    have hab_dot : a * d.re + b * d.im = ‖d‖ := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hd_sq
    let u : ℝ → ℝ := fun t => Real.exp (t * x) * Real.cos (t * y) - 1 - t * x
    let v : ℝ → ℝ := fun t => Real.exp (t * x) * Real.sin (t * y) - t * y
    let u' : ℝ → ℝ := fun t =>
      x * (Real.exp (t * x) * Real.cos (t * y) - 1) - y * (Real.exp (t * x) * Real.sin (t * y))
    let v' : ℝ → ℝ := fun t =>
      x * (Real.exp (t * x) * Real.sin (t * y)) + y * (Real.exp (t * x) * Real.cos (t * y) - 1)
    have hu0 : u 0 = 0 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v]
    have hu1 : u 1 = d.re := by
      dsimp only [u, d, x, y]
      rw [Complex.sub_re (Complex.exp w - 1) w, Complex.sub_re (Complex.exp w) 1,
        Complex.one_re, Complex.exp_re]
      ring
    have hv1 : v 1 = d.im := by
      dsimp only [v, d, x, y]
      rw [Complex.sub_im (Complex.exp w - 1) w, Complex.sub_im (Complex.exp w) 1,
        Complex.one_im, Complex.exp_im]
      ring
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * x) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const x).exp
      have hy : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      have hx : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const x
      refine (((he.mul hy.cos).sub (hasDerivAt_const t (1 : ℝ))).sub hx).congr_deriv ?_
      dsimp only [u']; ring
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * x) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const x).exp
      have hy : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      refine ((he.mul hy.sin).sub hy).congr_deriv ?_
      dsimp only [v']; ring
    let ψ : ℝ → ℝ := fun t => (‖w‖ ^ 2 / 2) * Real.exp ‖w‖ * t ^ 2 - (a * u t + b * v t)
    let ψ' : ℝ → ℝ := fun t => (‖w‖ ^ 2 * Real.exp ‖w‖) * t - (a * u' t + b * v' t)
    have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
      intro t
      have hsq : HasDerivAt (fun s : ℝ => (‖w‖ ^ 2 / 2) * Real.exp ‖w‖ * s ^ 2)
          ((‖w‖ ^ 2 * Real.exp ‖w‖) * t) t := by
        refine (((hasDerivAt_id' t).pow 2).const_mul ((‖w‖ ^ 2 / 2) * Real.exp ‖w‖)).congr_deriv ?_
        simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
          pow_one, mul_one]
        ring
      exact hsq.sub (((hu t).const_mul a).add ((hv t).const_mul b))
    have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
      intro t ht
      have htw_re : ((t : ℂ) * w).re = t * x := by
        rw [Complex.mul_re (t : ℂ) w, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htw_im : ((t : ℂ) * w).im = t * y := by
        rw [Complex.mul_im (t : ℂ) w, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hexp_norm : (Real.exp (t * x) * Real.cos (t * y) - 1) ^ 2 +
          (Real.exp (t * x) * Real.sin (t * y)) ^ 2 = ‖Complex.exp ((t : ℂ) * w) - 1‖ ^ 2 := by
        have hre : (Complex.exp ((t : ℂ) * w) - 1).re = Real.exp (t * x) * Real.cos (t * y) - 1 := by
          rw [Complex.sub_re (Complex.exp ((t : ℂ) * w)) 1, Complex.one_re, Complex.exp_re,
            htw_re, htw_im]
        have him : (Complex.exp ((t : ℂ) * w) - 1).im = Real.exp (t * x) * Real.sin (t * y) := by
          rw [Complex.sub_im (Complex.exp ((t : ℂ) * w)) 1, Complex.one_im, Complex.exp_im,
            htw_re, htw_im, sub_zero]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        ring
      have huv'_sq : (u' t) ^ 2 + (v' t) ^ 2 = (‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖) ^ 2 := by
        dsimp only [u', v']
        have h1 : (x * (Real.exp (t * x) * Real.cos (t * y) - 1) -
              y * (Real.exp (t * x) * Real.sin (t * y))) ^ 2 +
            (x * (Real.exp (t * x) * Real.sin (t * y)) +
              y * (Real.exp (t * x) * Real.cos (t * y) - 1)) ^ 2 =
            (x ^ 2 + y ^ 2) * ((Real.exp (t * x) * Real.cos (t * y) - 1) ^ 2 +
              (Real.exp (t * x) * Real.sin (t * y)) ^ 2) := by ring
        rw [hw_sq, hexp_norm] at h1
        linear_combination h1
      have hdot_le : a * u' t + b * v' t ≤ ‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖ := by
        have hsq : (a * u' t + b * v' t) ^ 2 ≤ (‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖) ^ 2 := by
          have hid : (a * u' t + b * v' t) ^ 2 + (a * v' t - b * u' t) ^ 2 =
              (a ^ 2 + b ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, huv'_sq] at hid
          linarith only [hid, sq_nonneg (a * v' t - b * u' t)]
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg w) (norm_nonneg _))
      have hpert : ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ t * ‖w‖ * Real.exp ‖w‖ := by
        have h1 := norm_complex_exp_sub_one_le ((t : ℂ) * w)
        have hnorm_tw : ‖(t : ℂ) * w‖ = t * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        rw [hnorm_tw] at h1
        have h2 := l1_exp_sub_one_le_mul_exp (t * ‖w‖)
        have hexp_le : Real.exp (t * ‖w‖) ≤ Real.exp ‖w‖ := by
          apply Real.exp_le_exp.mpr
          calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
            _ = ‖w‖ := one_mul _
        have h3 : t * ‖w‖ * Real.exp (t * ‖w‖) ≤ t * ‖w‖ * Real.exp ‖w‖ :=
          mul_le_mul_of_nonneg_left hexp_le (mul_nonneg ht.1 (norm_nonneg w))
        linarith only [h1, h2, h3]
      have hbound : ‖w‖ * ‖Complex.exp ((t : ℂ) * w) - 1‖ ≤ (‖w‖ ^ 2 * Real.exp ‖w‖) * t := by
        have h1 := mul_le_mul_of_nonneg_left hpert (norm_nonneg w)
        have heq : ‖w‖ * (t * ‖w‖ * Real.exp ‖w‖) = (‖w‖ ^ 2 * Real.exp ‖w‖) * t := by ring
        linarith only [h1, heq]
      exact sub_nonneg.mpr (le_trans hdot_le hbound)
    have hcont : Continuous ψ' := by dsimp only [ψ', u', v']; fun_prop
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ t) (hcont.intervalIntegrable 0 1)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ψ' t :=
      intervalIntegral.integral_nonneg (by norm_num) hψ'_nn
    have hdiff : ψ 1 - ψ 0 = (‖w‖ ^ 2 / 2) * Real.exp ‖w‖ - ‖d‖ := by
      dsimp only [ψ]
      rw [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, hu0, hv0, hu1, hv1]
      linear_combination -hab_dot
    linarith only [hftc, hnonneg, hdiff]

private lemma l1_hasDerivAt_exp_neg_antideriv {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.exp (-lam * s) / lam) (Real.exp (-lam * t)) t := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).congr_deriv (by ring)
  refine (hlin.exp.neg.div_const lam).congr_deriv ?_
  have hnum : -(Real.exp (-lam * t) * (-lam)) = Real.exp (-lam * t) * lam := by ring
  rw [hnum, mul_div_cancel_right₀ _ hlam_ne]

private lemma l1_hasDerivAt_sq_exp_antideriv {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => -Real.exp (-lam * s) * (s ^ 2 / lam + 2 * s / lam ^ 2 + 2 / lam ^ 3))
      (t ^ 2 * Real.exp (-lam * t)) t := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ => -Real.exp (-lam * s)) (-(Real.exp (-lam * t) * (-lam))) t :=
    hlin.exp.neg
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / lam) (2 * t / lam) t := by
    refine (((hasDerivAt_id' t).pow 2).div_const lam).congr_deriv ?_
    simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
      pow_one, mul_one]
  have h2 : HasDerivAt (fun s : ℝ => 2 * s / lam ^ 2) (2 / lam ^ 2) t :=
    (((hasDerivAt_id' t).const_mul 2).div_const (lam ^ 2)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun _ : ℝ => 2 / lam ^ 3) 0 t := hasDerivAt_const t _
  refine (hexp.mul ((h1.add h2).add h3)).congr_deriv ?_
  field_simp [hlam_ne]
  ring

private lemma l1_hasDerivAt_cube_exp_antideriv {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => -Real.exp (-lam * s) *
        (s ^ 3 / lam + 3 * s ^ 2 / lam ^ 2 + 6 * s / lam ^ 3 + 6 / lam ^ 4))
      (t ^ 3 * Real.exp (-lam * t)) t := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ => -Real.exp (-lam * s)) (-(Real.exp (-lam * t) * (-lam))) t :=
    hlin.exp.neg
  have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / lam) (3 * t ^ 2 / lam) t := by
    refine (((hasDerivAt_id' t).pow 3).div_const lam).congr_deriv ?_
    simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
  have h2 : HasDerivAt (fun s : ℝ => 3 * s ^ 2 / lam ^ 2) (6 * t / lam ^ 2) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_mul 3).div_const (lam ^ 2)).congr_deriv ?_
    simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
      pow_one, mul_one]
    ring
  have h3 : HasDerivAt (fun s : ℝ => 6 * s / lam ^ 3) (6 / lam ^ 3) t :=
    (((hasDerivAt_id' t).const_mul 6).div_const (lam ^ 3)).congr_deriv (by ring)
  have h4 : HasDerivAt (fun _ : ℝ => 6 / lam ^ 4) 0 t := hasDerivAt_const t _
  refine (hexp.mul (((h1.add h2).add h3).add h4)).congr_deriv ?_
  field_simp [hlam_ne]
  ring

private lemma l1_hasDerivAt_pow4_exp_antideriv {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => -Real.exp (-lam * s) *
        (s ^ 4 / lam + 4 * s ^ 3 / lam ^ 2 + 12 * s ^ 2 / lam ^ 3 +
          24 * s / lam ^ 4 + 24 / lam ^ 5))
      (t ^ 4 * Real.exp (-lam * t)) t := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t :=
    ((hasDerivAt_id' t).const_mul (-lam)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ => -Real.exp (-lam * s)) (-(Real.exp (-lam * t) * (-lam))) t :=
    hlin.exp.neg
  have h1 : HasDerivAt (fun s : ℝ => s ^ 4 / lam) (4 * t ^ 3 / lam) t := by
    refine (((hasDerivAt_id' t).pow 4).div_const lam).congr_deriv ?_
    simp only [show ((4 : ℕ) : ℝ) = 4 by norm_num, show (4 : ℕ) - 1 = 3 by norm_num, mul_one]
  have h2 : HasDerivAt (fun s : ℝ => 4 * s ^ 3 / lam ^ 2) (12 * t ^ 2 / lam ^ 2) t := by
    refine ((((hasDerivAt_id' t).pow 3).const_mul 4).div_const (lam ^ 2)).congr_deriv ?_
    simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
    ring
  have h3 : HasDerivAt (fun s : ℝ => 12 * s ^ 2 / lam ^ 3) (24 * t / lam ^ 3) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_mul 12).div_const (lam ^ 3)).congr_deriv ?_
    simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
      pow_one, mul_one]
    ring
  have h4 : HasDerivAt (fun s : ℝ => 24 * s / lam ^ 4) (24 / lam ^ 4) t :=
    (((hasDerivAt_id' t).const_mul 24).div_const (lam ^ 4)).congr_deriv (by ring)
  have h5 : HasDerivAt (fun _ : ℝ => 24 / lam ^ 5) 0 t := hasDerivAt_const t _
  refine (hexp.mul ((((h1.add h2).add h3).add h4).add h5)).congr_deriv ?_
  field_simp [hlam_ne]
  ring

/-- Exact truncated zeroth-moment Laplace integral on `[0, z₁]`. -/
theorem integral_exp_neg_eq {lam z₁ : ℝ} (hlam : 0 < lam) :
    ∫ u in (0 : ℝ)..z₁, Real.exp (-lam * u) = (1 - Real.exp (-lam * z₁)) / lam := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-lam * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => l1_hasDerivAt_exp_neg_antideriv hlam t) (hcont.intervalIntegrable 0 z₁)]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Exact truncated second-moment Laplace integral on `[0, z₁]`. -/
theorem integral_sq_mul_exp_neg_eq {lam z₁ : ℝ} (hlam : 0 < lam) :
    ∫ u in (0 : ℝ)..z₁, u ^ 2 * Real.exp (-lam * u) =
      (2 - (lam ^ 2 * z₁ ^ 2 + 2 * lam * z₁ + 2) * Real.exp (-lam * z₁)) / lam ^ 3 := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hcont : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-lam * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => l1_hasDerivAt_sq_exp_antideriv hlam t) (hcont.intervalIntegrable 0 z₁)]
  simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
  field_simp [hlam_ne]
  ring

/-- Gamma-integral upper bound `∫ u in 0..z₁, u ^ 3 * exp (-lam * u) ≤ 6 / lam ^ 4`
    for `lam > 0` and `z₁ ≥ 0`. -/
theorem integral_cube_mul_exp_neg_le {lam z₁ : ℝ} (hlam : 0 < lam) (hz₁ : 0 ≤ z₁) :
    ∫ u in (0 : ℝ)..z₁, u ^ 3 * Real.exp (-lam * u) ≤ 6 / lam ^ 4 := by
  have hcont : Continuous (fun u : ℝ => u ^ 3 * Real.exp (-lam * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => l1_hasDerivAt_cube_exp_antideriv hlam t) (hcont.intervalIntegrable 0 z₁)]
  simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
  have htail_nn : 0 ≤ Real.exp (-lam * z₁) *
      (z₁ ^ 3 / lam + 3 * z₁ ^ 2 / lam ^ 2 + 6 * z₁ / lam ^ 3 + 6 / lam ^ 4) := by positivity
  linarith only [htail_nn]

/-- Gamma-integral upper bound `∫ u in 0..z₁, u ^ 4 * exp (-lam * u) ≤ 24 / lam ^ 5`
    for `lam > 0` and `z₁ ≥ 0`. -/
theorem integral_pow4_mul_exp_neg_le {lam z₁ : ℝ} (hlam : 0 < lam) (hz₁ : 0 ≤ z₁) :
    ∫ u in (0 : ℝ)..z₁, u ^ 4 * Real.exp (-lam * u) ≤ 24 / lam ^ 5 := by
  have hcont : Continuous (fun u : ℝ => u ^ 4 * Real.exp (-lam * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => l1_hasDerivAt_pow4_exp_antideriv hlam t) (hcont.intervalIntegrable 0 z₁)]
  simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 4 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
  have htail_nn : 0 ≤ Real.exp (-lam * z₁) *
      (z₁ ^ 4 / lam + 4 * z₁ ^ 3 / lam ^ 2 + 12 * z₁ ^ 2 / lam ^ 3 +
        24 * z₁ / lam ^ 4 + 24 / lam ^ 5) := by positivity
  linarith only [htail_nn]


/-! ### Part 2: Unconditional Step 1 Second-Order Laplace Asymptotic for `P : Polynomial ℂ` -/

private lemma l1_poly_eval_prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℂ) (z : ℂ) :
    (∏ i ∈ s, p i).eval z = ∏ i ∈ s, (p i).eval z := by
  change (Polynomial.evalRingHom z) (∏ i ∈ s, p i) = ∏ i ∈ s, (Polynomial.evalRingHom z) (p i)
  exact map_prod (Polynomial.evalRingHom z) p s

private lemma l1_exists_poly_antideriv (Q : Polynomial ℂ) :
    ∃ F : Polynomial ℂ, F.eval 0 = 0 ∧ Polynomial.derivative F = Q := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ⟨Fp, hFp0, hFpd⟩ ⟨Fq, hFq0, hFqd⟩
    refine ⟨Fp + Fq, ?_, ?_⟩
    · simp [Polynomial.eval_add, hFp0, hFq0]
    · rw [Polynomial.derivative_add, hFpd, hFqd]
  · intro k c
    refine ⟨Polynomial.monomial (k + 1) (c / ((k + 1 : ℕ) : ℂ)), ?_, ?_⟩
    · simp [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero k)]
    · have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      apply Polynomial.funext
      intro z
      simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial]
      field_simp [hne]

private lemma l1_continuous_poly_eval_real (Q : Polynomial ℂ) :
    Continuous (fun t : ℝ => Q.eval (t : ℂ)) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    have h : (fun t : ℝ => (p + q).eval (t : ℂ)) =
        fun t : ℝ => p.eval (t : ℂ) + q.eval (t : ℂ) := by
      ext t; exact Polynomial.eval_add
    rw [h]
    exact ihp.add ihq
  · intro k c
    have h : (fun t : ℝ => (Polynomial.monomial k c).eval (t : ℂ)) =
        fun t : ℝ => c * (t : ℂ) ^ k := by
      ext t; exact Polynomial.eval_monomial
    rw [h]
    exact continuous_const.mul (Complex.continuous_ofReal.pow k)

private lemma l1_hasDerivAt_poly_eval_real (F : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.eval (s : ℂ)) ((Polynomial.derivative F).eval (t : ℂ)) t := by
  refine Polynomial.induction_on' F ?_ ?_
  · intro p q ihp ihq
    have h : (fun s : ℝ => (p + q).eval (s : ℂ)) =
        fun s : ℝ => p.eval (s : ℂ) + q.eval (s : ℂ) := by
      ext s; exact Polynomial.eval_add
    rw [h, Polynomial.derivative_add, Polynomial.eval_add]
    exact ihp.add ihq
  · intro k c
    cases k with
    | zero =>
      have h : (fun s : ℝ => (Polynomial.monomial 0 c).eval (s : ℂ)) = fun _ => c := by
        ext s; simp
      rw [h]
      refine (hasDerivAt_const t c).congr_deriv ?_
      simp
    | succ m =>
      have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        refine ((hasDerivAt_id' t).pow (m + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one]
      have hsmul := hpow.smul_const c
      have h : (fun s : ℝ => (Polynomial.monomial (m + 1) c).eval (s : ℂ)) =
          fun s : ℝ => (s ^ (m + 1) : ℝ) • c := by
        ext s
        simp only [Polynomial.eval_monomial, Complex.real_smul, Complex.ofReal_pow]
        ring
      rw [h]
      refine hsmul.congr_deriv ?_
      simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
      ring

private lemma l1_continuous_poly_eval_real_re_im (Q : Polynomial ℂ) :
    Continuous (fun s : ℝ => (Q.eval (s : ℂ)).re) ∧
    Continuous (fun s : ℝ => (Q.eval (s : ℂ)).im) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    constructor
    · have h : (fun s : ℝ => ((p + q).eval (s : ℂ)).re) =
          fun s : ℝ => (p.eval (s : ℂ)).re + (q.eval (s : ℂ)).re := by
        ext s; simp [Polynomial.eval_add]
      rw [h]; exact ihp.1.add ihq.1
    · have h : (fun s : ℝ => ((p + q).eval (s : ℂ)).im) =
          fun s : ℝ => (p.eval (s : ℂ)).im + (q.eval (s : ℂ)).im := by
        ext s; simp [Polynomial.eval_add]
      rw [h]; exact ihp.2.add ihq.2
  · intro k c
    constructor
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (s : ℂ)).re) =
          fun s : ℝ => c.re * s ^ k := by
        ext s
        rw [Polynomial.eval_monomial, ← Complex.ofReal_pow,
          Complex.mul_re c ((s ^ k : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h]; exact continuous_const.mul (continuous_id.pow k)
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (s : ℂ)).im) =
          fun s : ℝ => c.im * s ^ k := by
        ext s
        rw [Polynomial.eval_monomial, ← Complex.ofReal_pow,
          Complex.mul_im c ((s ^ k : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h]; exact continuous_const.mul (continuous_id.pow k)

private lemma l1_hasDerivAt_poly_eval_real_re_im (F : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (F.eval (s : ℂ)).re) (((Polynomial.derivative F).eval (t : ℂ)).re) t ∧
    HasDerivAt (fun s : ℝ => (F.eval (s : ℂ)).im) (((Polynomial.derivative F).eval (t : ℂ)).im) t := by
  refine Polynomial.induction_on' F ?_ ?_
  · intro p q ihp ihq
    constructor
    · have h : (fun s : ℝ => ((p + q).eval (s : ℂ)).re) =
          fun s : ℝ => (p.eval (s : ℂ)).re + (q.eval (s : ℂ)).re := by
        ext s; simp [Polynomial.eval_add]
      rw [h, Polynomial.derivative_add, Polynomial.eval_add, Complex.add_re]
      exact ihp.1.add ihq.1
    · have h : (fun s : ℝ => ((p + q).eval (s : ℂ)).im) =
          fun s : ℝ => (p.eval (s : ℂ)).im + (q.eval (s : ℂ)).im := by
        ext s; simp [Polynomial.eval_add]
      rw [h, Polynomial.derivative_add, Polynomial.eval_add, Complex.add_im]
      exact ihp.2.add ihq.2
  · intro k c
    cases k with
    | zero =>
      constructor
      · have h : (fun s : ℝ => ((Polynomial.monomial 0 c).eval (s : ℂ)).re) = fun _ => c.re := by
          ext s; simp
        rw [h]; exact (hasDerivAt_const t c.re).congr_deriv (by simp)
      · have h : (fun s : ℝ => ((Polynomial.monomial 0 c).eval (s : ℂ)).im) = fun _ => c.im := by
          ext s; simp
        rw [h]; exact (hasDerivAt_const t c.im).congr_deriv (by simp)
    | succ m =>
      have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        refine ((hasDerivAt_id' t).pow (m + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one]
      have hderiv_eval :
          (Polynomial.derivative (Polynomial.monomial (m + 1) c)).eval (t : ℂ) =
            c * ((((m + 1 : ℕ) : ℝ) * t ^ m : ℝ) : ℂ) := by
        simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial,
          Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
        ring
      constructor
      · have h : (fun s : ℝ => ((Polynomial.monomial (m + 1) c).eval (s : ℂ)).re) =
            fun s : ℝ => c.re * s ^ (m + 1) := by
          ext s
          rw [Polynomial.eval_monomial, ← Complex.ofReal_pow,
            Complex.mul_re c ((s ^ (m + 1) : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [h]
        refine (hpow.const_mul c.re).congr_deriv ?_
        rw [hderiv_eval, Complex.mul_re c ((((m + 1 : ℕ) : ℝ) * t ^ m : ℝ) : ℂ),
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      · have h : (fun s : ℝ => ((Polynomial.monomial (m + 1) c).eval (s : ℂ)).im) =
            fun s : ℝ => c.im * s ^ (m + 1) := by
          ext s
          rw [Polynomial.eval_monomial, ← Complex.ofReal_pow,
            Complex.mul_im c ((s ^ (m + 1) : ℝ) : ℂ), Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [h]
        refine (hpow.const_mul c.im).congr_deriv ?_
        rw [hderiv_eval, Complex.mul_im c ((((m + 1 : ℕ) : ℝ) * t ^ m : ℝ) : ℂ),
          Complex.ofReal_re, Complex.ofReal_im]
        ring

private lemma l1_norm_integral_le_of_re_im_antideriv
    {f H : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : Continuous f)
    (hf_re_cont : Continuous (fun t => (f t).re))
    (hf_im_cont : Continuous (fun t => (f t).im))
    (hH : ∀ t ∈ Set.uIcc a b, HasDerivAt H (f t) t)
    (hH_re : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s => (H s).re) (f t).re t)
    (hH_im : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s => (H s).im) (f t).im t)
    (G g : ℝ → ℝ) (hG : ∀ t ∈ Set.uIcc a b, HasDerivAt G (g t) t)
    (hg_cont : Continuous g)
    (hbound : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ g t) :
    ‖∫ t in a..b, f t‖ ≤ G b - G a := by
  have hint_eq : ∫ t in a..b, f t = H b - H a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hf_cont.intervalIntegrable a b)
  rw [hint_eq]
  set w : ℂ := H b - H a
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ t in a..b, g t :=
      intervalIntegral.integral_nonneg hab (fun t ht => le_trans (norm_nonneg _) (hbound t ht))
    linarith only [hftc, hnn]
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set α : ℝ := w.re / ‖w‖
    set β : ℝ := w.im / ‖w‖
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : α ^ 2 + β ^ 2 = 1 := by
      dsimp only [α, β]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : α * w.re + β * w.im = ‖w‖ := by
      dsimp only [α, β]; field_simp [hr_ne]; exact hw_sq
    let ψ : ℝ → ℝ := fun s => G s - (α * (H s).re + β * (H s).im)
    let ψ' : ℝ → ℝ := fun t => g t - (α * (f t).re + β * (f t).im)
    have hψ : ∀ t ∈ Set.uIcc a b, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      exact (hG t ht).sub (((hH_re t ht).const_mul α).add ((hH_im t ht).const_mul β))
    have hψ'_nn : ∀ t ∈ Set.Icc a b, 0 ≤ ψ' t := by
      intro t ht
      have hq_sq : (f t).re ^ 2 + (f t).im ^ 2 = ‖f t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hdot_le : α * (f t).re + β * (f t).im ≤ ‖f t‖ := by
        have hsq : (α * (f t).re + β * (f t).im) ^ 2 ≤ ‖f t‖ ^ 2 := by
          have hid : (α * (f t).re + β * (f t).im) ^ 2 + (α * (f t).im - β * (f t).re) ^ 2 =
              (α ^ 2 + β ^ 2) * ((f t).re ^ 2 + (f t).im ^ 2) := by ring
          rw [hab_sq, one_mul, hq_sq] at hid
          linarith only [hid, sq_nonneg (α * (f t).im - β * (f t).re)]
        exact le_of_sq_le_sq hsq (norm_nonneg (f t))
      exact sub_nonneg.mpr (le_trans hdot_le (hbound t ht))
    have hcont : Continuous ψ' :=
      hg_cont.sub ((continuous_const.mul hf_re_cont).add (continuous_const.mul hf_im_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hcont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ t in a..b, ψ' t := intervalIntegral.integral_nonneg hab hψ'_nn
    have hdiff : ψ b - ψ a = (G b - G a) - ‖w‖ := by
      dsimp only [ψ]
      have hw_re : (H b).re - (H a).re = w.re := (Complex.sub_re (H b) (H a)).symm
      have hw_im : (H b).im - (H a).im = w.im := (Complex.sub_im (H b) (H a)).symm
      linear_combination -α * hw_re - β * hw_im - hab_dot
    linarith only [hftc, hnn, hdiff]

private lemma l1_continuous_poly_eval_dir (Q : Polynomial ℂ) (d : ℂ) :
    Continuous (fun u : ℝ => Q.eval ((u : ℂ) * d)) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    have h : (fun u : ℝ => (p + q).eval ((u : ℂ) * d)) =
        fun u : ℝ => p.eval ((u : ℂ) * d) + q.eval ((u : ℂ) * d) := by
      ext u; exact Polynomial.eval_add
    rw [h]; exact ihp.add ihq
  · intro k c
    have h : (fun u : ℝ => (Polynomial.monomial k c).eval ((u : ℂ) * d)) =
        fun u : ℝ => c * ((u : ℂ) * d) ^ k := by
      ext u; exact Polynomial.eval_monomial
    rw [h]
    exact continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow k)

private lemma l1_hasDerivAt_poly_eval_div_dir (P : Polynomial ℂ) {d : ℂ} (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => d⁻¹ * P.eval ((s : ℂ) * d))
      ((Polynomial.derivative P).eval ((t : ℂ) * d)) t := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q ihp ihq
    have h : (fun s : ℝ => d⁻¹ * (p + q).eval ((s : ℂ) * d)) =
        fun s : ℝ => d⁻¹ * p.eval ((s : ℂ) * d) + d⁻¹ * q.eval ((s : ℂ) * d) := by
      ext s; rw [Polynomial.eval_add, mul_add]
    rw [h, Polynomial.derivative_add, Polynomial.eval_add]
    exact ihp.add ihq
  · intro k c
    cases k with
    | zero =>
      have h : (fun s : ℝ => d⁻¹ * (Polynomial.monomial 0 c).eval ((s : ℂ) * d)) =
          fun _ => d⁻¹ * c := by
        ext s; simp
      rw [h]
      exact (hasDerivAt_const t (d⁻¹ * c)).congr_deriv (by simp)
    | succ m =>
      have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        refine ((hasDerivAt_id' t).pow (m + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one]
      have hsmul := hpow.smul_const (c * d ^ m)
      have hd_cancel : d⁻¹ * d = 1 := inv_mul_cancel₀ hd
      have h : (fun s : ℝ => d⁻¹ * (Polynomial.monomial (m + 1) c).eval ((s : ℂ) * d)) =
          fun s : ℝ => (s ^ (m + 1) : ℝ) • (c * d ^ m) := by
        ext s
        simp only [Polynomial.eval_monomial, Complex.real_smul, Complex.ofReal_pow]
        rw [mul_pow, pow_succ' d m]
        calc d⁻¹ * (c * ((s : ℂ) ^ (m + 1) * (d * d ^ m)))
            = (d⁻¹ * d) * ((s : ℂ) ^ (m + 1) * (c * d ^ m)) := by ring
          _ = (s : ℂ) ^ (m + 1) * (c * d ^ m) := by rw [hd_cancel, one_mul]
      rw [h]
      refine hsmul.congr_deriv ?_
      simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, mul_pow]
      ring

private lemma l1_poly_eval_dir_integral (P : Polynomial ℂ) (hP0 : P.eval 0 = 0)
    {d : ℂ} (hd : d ≠ 0) (b : ℝ) :
    d * ∫ u in (0 : ℝ)..b, (Polynomial.derivative P).eval ((u : ℂ) * d) =
      P.eval ((b : ℂ) * d) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => l1_hasDerivAt_poly_eval_div_dir P hd t)
    ((l1_continuous_poly_eval_dir (Polynomial.derivative P) d).intervalIntegrable 0 b)
  simp only [Complex.ofReal_zero, zero_mul, hP0, mul_zero, sub_zero] at hftc
  rw [hftc, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

set_option maxHeartbeats 400000 in
private lemma l1_step1_main_trunc_bound {m R : ℝ} {m2r : ℂ}
    (hm_pos : 0 < m) (hR_pos : 0 < R) (hm2r_le : ‖m2r‖ ≤ 1)
    (hS1_ge : 1 ≤ m / (100 * R ^ 2)) :
    let lam : ℝ := m / R
    let z₁ : ℝ := 1 / (100 * R)
    let c₂ : ℂ := ((m / 2 : ℝ) : ℂ) * m2r
    let f₀ : ℝ → ℂ := fun u =>
      (Real.exp (-lam * u) : ℝ) • (1 : ℂ) - (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂
    ‖(lam : ℂ) * (∫ u in (0 : ℝ)..z₁, f₀ u) - (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ))‖ ≤
      (105 / 100 : ℝ) * Real.exp (-(m / (200 * R ^ 2))) := by
  dsimp only
  set lam : ℝ := m / R
  set z₁ : ℝ := 1 / (100 * R)
  set c₂ : ℂ := ((m / 2 : ℝ) : ℂ) * m2r
  set S₁ : ℝ := m / (100 * R ^ 2)
  have hlam_pos : 0 < lam := div_pos hm_pos hR_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hS1_pos : 0 < S₁ := by linarith only [hS1_ge]
  have hS1_ne : S₁ ≠ 0 := ne_of_gt hS1_pos
  have hlam_z1 : lam * z₁ = S₁ := by
    dsimp only [lam, z₁, S₁]; field_simp [hR_ne]; ring
  let G₀ : ℝ → ℝ := fun s => -Real.exp (-lam * s) / lam
  let G₂ : ℝ → ℝ := fun s => -Real.exp (-lam * s) * (s ^ 2 / lam + 2 * s / lam ^ 2 + 2 / lam ^ 3)
  let F₀ : ℝ → ℂ := fun s => (G₀ s : ℝ) • (1 : ℂ) - (G₂ s : ℝ) • c₂
  let f₀ : ℝ → ℂ := fun u =>
    (Real.exp (-lam * u) : ℝ) • (1 : ℂ) - (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂
  have hF₀_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) z₁, HasDerivAt F₀ (f₀ t) t := by
    intro t _
    exact ((l1_hasDerivAt_exp_neg_antideriv hlam_pos t).smul_const (1 : ℂ)).sub
      ((l1_hasDerivAt_sq_exp_antideriv hlam_pos t).smul_const c₂)
  have hf₀_cont : Continuous f₀ := by
    have h1 : (fun u : ℝ => (Real.exp (-lam * u) : ℝ) • (1 : ℂ)) =
        fun u : ℝ => ((Real.exp (-lam * u) : ℝ) : ℂ) * (1 : ℂ) := by
      ext u; exact Complex.real_smul
    have h2 : (fun u : ℝ => (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂) =
        fun u : ℝ => ((u ^ 2 * Real.exp (-lam * u) : ℝ) : ℂ) * c₂ := by
      ext u; exact Complex.real_smul
    dsimp only [f₀]
    rw [h1, h2]
    have hc1 : Continuous (fun u : ℝ => Real.exp (-lam * u)) := by fun_prop
    have hc2 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-lam * u)) := by fun_prop
    exact ((Complex.continuous_ofReal.comp hc1).mul continuous_const).sub
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const)
  have hint_eq : ∫ u in (0 : ℝ)..z₁, f₀ u = F₀ z₁ - F₀ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₀_deriv (hf₀_cont.intervalIntegrable 0 z₁)
  have hG₀_diff : G₀ z₁ - G₀ 0 = (1 - Real.exp (-S₁)) / lam := by
    dsimp only [G₀]
    have harg : -lam * z₁ = -S₁ := by linear_combination -hlam_z1
    rw [harg, mul_zero, Real.exp_zero]
    ring
  have hG₂_diff : G₂ z₁ - G₂ 0 = (2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3 := by
    dsimp only [G₂]
    have harg : -lam * z₁ = -S₁ := by linear_combination -hlam_z1
    rw [harg]
    simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
    have hlz2 : lam ^ 2 * z₁ ^ 2 = S₁ ^ 2 := by
      calc lam ^ 2 * z₁ ^ 2 = (lam * z₁) ^ 2 := (mul_pow lam z₁ 2).symm
        _ = S₁ ^ 2 := by rw [hlam_z1]
    field_simp [hlam_ne]
    linear_combination -Real.exp (-S₁) * hlz2 - 2 * Real.exp (-S₁) * hlam_z1
  have hdiff_id :
      (lam : ℂ) * (∫ u in (0 : ℝ)..z₁, f₀ u) - (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ)) =
        -((Real.exp (-S₁) : ℝ) : ℂ) +
          (((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r) := by
    rw [hint_eq]
    have hF_diff : F₀ z₁ - F₀ 0 =
        ((G₀ z₁ - G₀ 0 : ℝ) : ℂ) - ((G₂ z₁ - G₂ 0 : ℝ) : ℂ) * c₂ := by
      dsimp only [F₀]
      simp only [Complex.real_smul, Complex.ofReal_sub, mul_one]
      ring
    rw [hF_diff, hG₀_diff, hG₂_diff]
    have hlam_G0 : (lam : ℂ) * (((1 - Real.exp (-S₁)) / lam : ℝ) : ℂ) =
        1 - ((Real.exp (-S₁) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hreal : lam * ((1 - Real.exp (-S₁)) / lam) = 1 - Real.exp (-S₁) := by
        field_simp [hlam_ne]
      rw [hreal, Complex.ofReal_sub, Complex.ofReal_one]
    have hlam_G2_real :
        lam * ((2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3) * (m / 2) =
          R ^ 2 / m - (1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) := by
      have hmain : lam * (2 / lam ^ 3) * (m / 2) = R ^ 2 / m := by
        dsimp only [lam]; field_simp [hm_ne, hR_ne]; ring
      have hcoef : lam * (1 / lam ^ 3) * (m / 2) = 1 / (200 * S₁) := by
        dsimp only [lam, S₁]; field_simp [hm_ne, hR_ne]; ring
      have hsplit :
          lam * ((2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3) * (m / 2) =
            lam * (2 / lam ^ 3) * (m / 2) -
              (lam * (1 / lam ^ 3) * (m / 2)) * ((S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) := by
        ring
      rw [hsplit, hmain, hcoef]
      ring
    have hlam_G2 :
        (lam : ℂ) * (((2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3 : ℝ) : ℂ) * c₂ =
          ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ) -
            (((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r) := by
      dsimp only [c₂]
      calc (lam : ℂ) * (((2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3 : ℝ) : ℂ) *
            (((m / 2 : ℝ) : ℂ) * m2r)
          = (((lam * ((2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3) * (m / 2) : ℝ) : ℂ)) * m2r := by
              simp only [Complex.ofReal_mul]; ring
        _ = (((R ^ 2 / m - (1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) : ℝ) : ℂ)) * m2r := by
              rw [hlam_G2_real]
        _ = ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ) -
              (((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r) := by
              rw [Complex.ofReal_sub, Complex.ofReal_div]
              ring
    rw [mul_sub, ← mul_assoc]
    calc (lam : ℂ) * (((1 - Real.exp (-S₁)) / lam : ℝ) : ℂ) -
            (lam : ℂ) * (((2 - (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) / lam ^ 3 : ℝ) : ℂ) * c₂ -
            (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ))
        = (1 - ((Real.exp (-S₁) : ℝ) : ℂ)) -
            (((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ) -
              (((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r)) -
            (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ)) := by rw [hlam_G0, hlam_G2]
      _ = -((Real.exp (-S₁) : ℝ) : ℂ) +
            (((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r) := by ring
  rw [hdiff_id]
  have hnorm1 : ‖-((Real.exp (-S₁) : ℝ) : ℂ)‖ = Real.exp (-S₁) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcoef_nn : 0 ≤ 1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) := by positivity
  have hnorm2 :
      ‖(((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r)‖ ≤
        (1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2)) * Real.exp (-S₁) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef_nn]
    calc (1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) * ‖m2r‖
        ≤ (1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁)) * 1 :=
          mul_le_mul_of_nonneg_left hm2r_le hcoef_nn
      _ = (1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2)) * Real.exp (-S₁) := by ring
  have htri :
      ‖-((Real.exp (-S₁) : ℝ) : ℂ) +
          (((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r)‖ ≤
        (1 + 1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2)) * Real.exp (-S₁) := by
    have h := norm_add_le (-((Real.exp (-S₁) : ℝ) : ℂ))
      ((((1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) * Real.exp (-S₁) : ℝ) : ℂ) * m2r))
    rw [hnorm1] at h
    rw [add_mul, one_mul]
    linarith only [h, hnorm2]
  have hfac_le : 1 + 1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) ≤ (105 / 100 : ℝ) * (1 + S₁ / 2) := by
    have hinv_le : 1 / S₁ ≤ 1 := by rw [div_le_one hS1_pos]; exact hS1_ge
    have hexpand : 1 + 1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2) =
        101 / 100 + S₁ / 200 + (1 / 100 : ℝ) * (1 / S₁) := by
      field_simp [hS1_ne]; ring
    linarith only [hexpand, hinv_le, hS1_ge]
  have hexp_half : 1 + S₁ / 2 ≤ Real.exp (S₁ / 2) := by
    linarith [Real.add_one_le_exp (S₁ / 2)]
  have hexp_prod : Real.exp (S₁ / 2) * Real.exp (-S₁) = Real.exp (-(m / (200 * R ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [S₁]
    ring
  have hfinal : (1 + 1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2)) * Real.exp (-S₁) ≤
      (105 / 100 : ℝ) * Real.exp (-(m / (200 * R ^ 2))) := by
    calc (1 + 1 / (200 * S₁) * (S₁ ^ 2 + 2 * S₁ + 2)) * Real.exp (-S₁)
        ≤ ((105 / 100 : ℝ) * (1 + S₁ / 2)) * Real.exp (-S₁) :=
          mul_le_mul_of_nonneg_right hfac_le (le_of_lt (Real.exp_pos _))
      _ ≤ ((105 / 100 : ℝ) * Real.exp (S₁ / 2)) * Real.exp (-S₁) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_half (by norm_num)) (le_of_lt (Real.exp_pos _))
      _ = (105 / 100 : ℝ) * (Real.exp (S₁ / 2) * Real.exp (-S₁)) := by ring
      _ = (105 / 100 : ℝ) * Real.exp (-(m / (200 * R ^ 2))) := by rw [hexp_prod]
  exact le_trans htri hfinal

set_option maxHeartbeats 600000 in
private lemma l1_step1_inner_err_bound {n : ℕ} (hn : 2 ≤ n) (w_rot : Fin (n - 1) → ℂ)
    {R : ℝ} (hR_ge : 1 ≤ R) (hw_le : ∀ k : Fin (n - 1), ‖w_rot k‖ ≤ 1)
    (hmean_rot : meanW (n - 1) w_rot = ((1 / R : ℝ) : ℂ)) :
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let lam : ℝ := m / R
    let z₁ : ℝ := 1 / (100 * R)
    let m2r : ℂ := meanSq (n - 1) w_rot
    let c₂ : ℂ := ((m / 2 : ℝ) : ℂ) * m2r
    let f : ℝ → ℂ := fun u => ∏ k : Fin (n - 1), (1 - (u : ℂ) * w_rot k)
    let f₀ : ℝ → ℂ := fun u =>
      (Real.exp (-lam * u) : ℝ) • (1 : ℂ) - (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂
    ‖(lam : ℂ) * ∫ u in (0 : ℝ)..z₁, (f u - f₀ u)‖ ≤
      ((308 / 100 : ℝ) * R ^ 4 + (207 / 100 : ℝ) * R ^ 3) / m ^ 2 := by
  dsimp only
  have hm_nat : 1 ≤ n - 1 := by omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set lam : ℝ := m / R
  set z₁ : ℝ := 1 / (100 * R)
  set m2r : ℂ := meanSq (n - 1) w_rot
  set c₂ : ℂ := ((m / 2 : ℝ) : ℂ) * m2r
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hm_ne_c : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR_pos : 0 < R := by linarith only [hR_ge]
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hlam_pos : 0 < lam := div_pos hm_pos hR_pos
  have hz₁_pos : 0 < z₁ := by dsimp only [z₁]; positivity
  have hm2r_le : ‖m2r‖ ≤ 1 := norm_meanSq_le_one hm_nat w_rot hw_le
  have hsum_w : ∑ k : Fin (n - 1), w_rot k = (lam : ℂ) := by
    have h1 : meanW (n - 1) w_rot * ((n - 1 : ℕ) : ℂ) = ∑ k : Fin (n - 1), w_rot k := by
      unfold meanW; exact div_mul_cancel₀ _ hm_ne_c
    rw [← h1, hmean_rot]
    dsimp only [lam, m]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    ring
  have hsum_w2 : ∑ k : Fin (n - 1), (w_rot k) ^ 2 = ((n - 1 : ℕ) : ℂ) * m2r := by
    dsimp only [m2r, meanSq]
    have hcancel : ((n - 1 : ℕ) : ℂ) * ((1 / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_one_div_cancel hm_ne,
        Complex.ofReal_one]
    calc ∑ k : Fin (n - 1), (w_rot k) ^ 2
        = 1 * ∑ k : Fin (n - 1), (w_rot k) ^ 2 := (one_mul _).symm
      _ = (((n - 1 : ℕ) : ℂ) * ((1 / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            ∑ k : Fin (n - 1), (w_rot k) ^ 2 := by rw [hcancel]
      _ = ((n - 1 : ℕ) : ℂ) * (((1 / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ k : Fin (n - 1), (w_rot k) ^ 2) := by ring
  let Q : Polynomial ℂ := ∏ k : Fin (n - 1), (1 - Polynomial.C (w_rot k) * Polynomial.X)
  let f : ℝ → ℂ := fun u => ∏ k : Fin (n - 1), (1 - (u : ℂ) * w_rot k)
  let f₀ : ℝ → ℂ := fun u =>
    (Real.exp (-lam * u) : ℝ) • (1 : ℂ) - (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂
  have hQ_eval : ∀ u : ℝ, Q.eval (u : ℂ) = f u := by
    intro u
    dsimp only [Q, f]
    rw [l1_poly_eval_prod]
    apply Finset.prod_congr rfl; intro k _
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  -- Pointwise norm bound on `[0, z₁]`
  set lam_eff : ℝ := (9949 / 10000 : ℝ) * lam
  have hlam_eff_pos : 0 < lam_eff := mul_pos (by norm_num) hlam_pos
  let g : ℝ → ℝ := fun u =>
    (m ^ 2 / 8) * (u ^ 4 * Real.exp (-lam_eff * u)) +
      ((337 / 1000 : ℝ) * m) * (u ^ 3 * Real.exp (-lam_eff * u))
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) z₁, ‖f u - f₀ u‖ ≤ g u := by
    intro u hu
    have hu_le_100 : u ≤ 1 / 100 := by
      have h1 : z₁ ≤ 1 / 100 := by
        dsimp only [z₁]
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 100 * R) (by norm_num : (0 : ℝ) < 100)]
        linarith only [hR_ge]
      linarith only [hu.2, h1]
    set A : ℂ := -c₂ * (u : ℂ) ^ 2
    let r : Fin (n - 1) → ℂ := fun k =>
      (1 - (u : ℂ) * w_rot k) *
        Complex.exp ((u : ℂ) * w_rot k + ((u : ℂ) * w_rot k) ^ 2 / 2) - 1
    have hsum_phase :
        ∑ k : Fin (n - 1), ((u : ℂ) * w_rot k + ((u : ℂ) * w_rot k) ^ 2 / 2) =
          ((lam * u : ℝ) : ℂ) - A := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w]
      have hsq_term :
          ∑ k : Fin (n - 1), ((u : ℂ) * w_rot k) ^ 2 / 2 =
            ((u : ℂ) ^ 2 / 2) * ∑ k : Fin (n - 1), (w_rot k) ^ 2 := by
        have h1 : ∀ k : Fin (n - 1), ((u : ℂ) * w_rot k) ^ 2 / 2 =
            ((u : ℂ) ^ 2 / 2) * (w_rot k) ^ 2 := fun k => by rw [mul_pow]; ring
        simp_rw [h1]
        rw [← Finset.mul_sum]
      rw [hsq_term, hsum_w2]
      have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      have hmc : ((n - 1 : ℕ) : ℂ) = (m : ℂ) := (Complex.ofReal_natCast (n - 1)).symm
      dsimp only [A, c₂]
      rw [hmc, Complex.ofReal_mul, Complex.ofReal_div, h2c]
      ring
    have hfu_eq : f u = ((Real.exp (-lam * u) : ℝ) : ℂ) * Complex.exp A *
        ∏ k : Fin (n - 1), (1 + r k) := by
      have hprod_r : ∏ k : Fin (n - 1), (1 + r k) =
          f u * Complex.exp (((lam * u : ℝ) : ℂ) - A) := by
        have h1 : ∏ k : Fin (n - 1), (1 + r k) =
            ∏ k : Fin (n - 1), ((1 - (u : ℂ) * w_rot k) *
              Complex.exp ((u : ℂ) * w_rot k + ((u : ℂ) * w_rot k) ^ 2 / 2)) := by
          apply Finset.prod_congr rfl; intro k _; dsimp only [r]; ring
        rw [h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hsum_phase]
      rw [hprod_r, l1_ofReal_exp (-lam * u)]
      have hcancel :
          Complex.exp ((-lam * u : ℝ) : ℂ) * Complex.exp A *
            Complex.exp (((lam * u : ℝ) : ℂ) - A) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hzero : ((-lam * u : ℝ) : ℂ) + A + (((lam * u : ℝ) : ℂ) - A) = 0 := by
          have hr : ((-lam * u : ℝ) : ℂ) + ((lam * u : ℝ) : ℂ) = 0 := by
            rw [← Complex.ofReal_add]; simp
          linear_combination hr
        rw [hzero, Complex.exp_zero]
      calc f u = 1 * f u := (one_mul _).symm
        _ = (Complex.exp ((-lam * u : ℝ) : ℂ) * Complex.exp A *
              Complex.exp (((lam * u : ℝ) : ℂ) - A)) * f u := by rw [hcancel]
        _ = Complex.exp ((-lam * u : ℝ) : ℂ) * Complex.exp A *
              (f u * Complex.exp (((lam * u : ℝ) : ℂ) - A)) := by ring
    have hf₀_eq : f₀ u = ((Real.exp (-lam * u) : ℝ) : ℂ) * (1 + A) := by
      dsimp only [f₀, A]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have hdiff_eq : f u - f₀ u = ((Real.exp (-lam * u) : ℝ) : ℂ) *
        ((Complex.exp A - 1 - A) + Complex.exp A * ((∏ k : Fin (n - 1), (1 + r k)) - 1)) := by
      rw [hfu_eq, hf₀_eq]; ring
    have hA_norm : ‖A‖ ≤ (m / 2) * u ^ 2 := by
      dsimp only [A, c₂]
      rw [norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ m / 2),
        abs_of_nonneg hu.1]
      calc (m / 2) * ‖m2r‖ * u ^ 2
          ≤ (m / 2) * 1 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2r_le (by positivity)) (sq_nonneg u)
        _ = (m / 2) * u ^ 2 := by ring
    set B : ℝ := ∑ k : Fin (n - 1), ‖r k‖
    have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hB_le : B ≤ (337 / 1000 : ℝ) * m * u ^ 3 := by
      have hterm : ∀ k : Fin (n - 1), ‖r k‖ ≤ (337 / 1000 : ℝ) * u ^ 3 := by
        intro k
        have huwk_le : ‖(u : ℂ) * w_rot k‖ ≤ u := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
          calc u * ‖w_rot k‖ ≤ u * 1 := mul_le_mul_of_nonneg_left (hw_le k) hu.1
            _ = u := mul_one u
        have hcub := cubic_weierstrass_factor_bound (le_trans huwk_le hu_le_100)
        have hpow3 : ‖(u : ℂ) * w_rot k‖ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (norm_nonneg _) huwk_le 3
        exact le_trans hcub (mul_le_mul_of_nonneg_left hpow3 (by norm_num))
      calc B ≤ ∑ _k : Fin (n - 1), (337 / 1000 : ℝ) * u ^ 3 :=
            Finset.sum_le_sum (fun k _ => hterm k)
        _ = m * ((337 / 1000 : ℝ) * u ^ 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (337 / 1000 : ℝ) * m * u ^ 3 := by ring
    have hAB_le : ‖A‖ + B ≤ (51 / 10000 : ℝ) * lam * u := by
      have hA_lin : ‖A‖ ≤ (50 / 10000 : ℝ) * lam * u := by
        have hRu : R * u ≤ 1 / 100 := by
          have h := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hR_pos)
          have hr : R * z₁ = 1 / 100 := by dsimp only [z₁]; field_simp [hR_ne]
          linarith only [h, hr]
        have h1 : (m / 2) * u ^ 2 = (lam * u) * (R * u / 2) := by
          dsimp only [lam]; field_simp [hR_ne]; ring
        have h2 : (lam * u) * (R * u / 2) ≤ (lam * u) * (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hRu]) (mul_nonneg (le_of_lt hlam_pos) hu.1)
        have hr : (lam * u) * (1 / 200 : ℝ) = (50 / 10000 : ℝ) * lam * u := by ring
        linarith only [hA_norm, h1, h2, hr]
      have hB_lin : B ≤ (1 / 10000 : ℝ) * lam * u := by
        have hRu2 : R * u ^ 2 ≤ 1 / 10000 := by
          have hu2 : u ^ 2 ≤ z₁ ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
          have h1 : R * u ^ 2 ≤ R * z₁ ^ 2 := mul_le_mul_of_nonneg_left hu2 (le_of_lt hR_pos)
          have h2 : R * z₁ ^ 2 = 1 / (10000 * R) := by dsimp only [z₁]; field_simp [hR_ne]; ring
          have h3 : 1 / (10000 * R) ≤ 1 / 10000 := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 10000 * R) (by norm_num : (0 : ℝ) < 10000)]
            linarith only [hR_ge]
          linarith only [h1, h2, h3]
        have h1 : (337 / 1000 : ℝ) * m * u ^ 3 = (lam * u) * ((337 / 1000 : ℝ) * (R * u ^ 2)) := by
          dsimp only [lam]; field_simp [hR_ne]; ring
        have h2 : (lam * u) * ((337 / 1000 : ℝ) * (R * u ^ 2)) ≤ (lam * u) * (1 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hRu2]) (mul_nonneg (le_of_lt hlam_pos) hu.1)
        have hr : (lam * u) * (1 / 10000 : ℝ) = (1 / 10000 : ℝ) * lam * u := by ring
        linarith only [hB_le, h1, h2, hr]
      linarith only [hA_lin, hB_lin]
    have hinner :
        ‖(Complex.exp A - 1 - A) + Complex.exp A * ((∏ k : Fin (n - 1), (1 + r k)) - 1)‖ ≤
          ((m ^ 2 / 8) * u ^ 4 + (337 / 1000 : ℝ) * m * u ^ 3) * Real.exp (‖A‖ + B) := by
      have h1 := norm_exp_sub_one_sub_le A
      have hA2_le : ‖A‖ ^ 2 / 2 ≤ (m ^ 2 / 8) * u ^ 4 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg A) hA_norm 2
        have hrhs : ((m / 2) * u ^ 2) ^ 2 / 2 = (m ^ 2 / 8) * u ^ 4 := by ring
        linarith only [hsq, hrhs]
      have hexpA_le : Real.exp ‖A‖ ≤ Real.exp (‖A‖ + B) := Real.exp_le_exp.mpr (by linarith only [hB_nn])
      have ht1 : ‖Complex.exp A - 1 - A‖ ≤ (m ^ 2 / 8) * u ^ 4 * Real.exp (‖A‖ + B) := by
        calc ‖Complex.exp A - 1 - A‖
            ≤ (‖A‖ ^ 2 / 2) * Real.exp ‖A‖ := h1
          _ ≤ ((m ^ 2 / 8) * u ^ 4) * Real.exp (‖A‖ + B) :=
              mul_le_mul hA2_le hexpA_le (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 := norm_prod_one_add_sub_one_le_exp Finset.univ r
      have h3 := l1_exp_sub_one_le_mul_exp B
      have hprod_le : ‖(∏ k : Fin (n - 1), (1 + r k)) - 1‖ ≤ B * Real.exp B :=
        le_trans h2 h3
      have hexpA_norm : ‖Complex.exp A‖ ≤ Real.exp ‖A‖ := by
        rw [norm_complex_exp_eq]
        exact Real.exp_le_exp.mpr (Complex.re_le_norm A)
      have ht2 : ‖Complex.exp A * ((∏ k : Fin (n - 1), (1 + r k)) - 1)‖ ≤
          ((337 / 1000 : ℝ) * m * u ^ 3) * Real.exp (‖A‖ + B) := by
        rw [norm_mul]
        calc ‖Complex.exp A‖ * ‖(∏ k : Fin (n - 1), (1 + r k)) - 1‖
            ≤ Real.exp ‖A‖ * (B * Real.exp B) :=
              mul_le_mul hexpA_norm hprod_le (norm_nonneg _) (le_of_lt (Real.exp_pos _))
          _ = B * (Real.exp ‖A‖ * Real.exp B) := by ring
          _ = B * Real.exp (‖A‖ + B) := by rw [← Real.exp_add]
          _ ≤ ((337 / 1000 : ℝ) * m * u ^ 3) * Real.exp (‖A‖ + B) :=
              mul_le_mul_of_nonneg_right hB_le (le_of_lt (Real.exp_pos _))
      have htri := norm_add_le (Complex.exp A - 1 - A)
        (Complex.exp A * ((∏ k : Fin (n - 1), (1 + r k)) - 1))
      rw [add_mul]
      linarith only [htri, ht1, ht2]
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_comb : Real.exp (-lam * u) * Real.exp (‖A‖ + B) ≤ Real.exp (-lam_eff * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [lam_eff]
      have hmul : -lam * u + (51 / 10000 : ℝ) * lam * u = -((9949 / 10000 : ℝ) * lam) * u := by ring
      linarith only [hAB_le, hmul]
    have hpoly_nn : 0 ≤ (m ^ 2 / 8) * u ^ 4 + (337 / 1000 : ℝ) * m * u ^ 3 := by
      have hu1 := hu.1; positivity
    calc Real.exp (-lam * u) *
          ‖(Complex.exp A - 1 - A) + Complex.exp A * ((∏ k : Fin (n - 1), (1 + r k)) - 1)‖
        ≤ Real.exp (-lam * u) *
            (((m ^ 2 / 8) * u ^ 4 + (337 / 1000 : ℝ) * m * u ^ 3) * Real.exp (‖A‖ + B)) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.exp_pos _))
      _ = ((m ^ 2 / 8) * u ^ 4 + (337 / 1000 : ℝ) * m * u ^ 3) *
            (Real.exp (-lam * u) * Real.exp (‖A‖ + B)) := by ring
      _ ≤ ((m ^ 2 / 8) * u ^ 4 + (337 / 1000 : ℝ) * m * u ^ 3) * Real.exp (-lam_eff * u) :=
          mul_le_mul_of_nonneg_left hexp_comb hpoly_nn
      _ = g u := by dsimp only [g]; ring
  -- Antiderivatives for `f - f₀` and `g`
  obtain ⟨F, _, hFd⟩ := l1_exists_poly_antideriv Q
  let G₀ : ℝ → ℝ := fun s => -Real.exp (-lam * s) / lam
  let G₂ : ℝ → ℝ := fun s => -Real.exp (-lam * s) * (s ^ 2 / lam + 2 * s / lam ^ 2 + 2 / lam ^ 3)
  let F₀ : ℝ → ℂ := fun s => (G₀ s : ℝ) • (1 : ℂ) - (G₂ s : ℝ) • c₂
  let H : ℝ → ℂ := fun s => F.eval (s : ℂ) - F₀ s
  have hf_eq_Q : f = fun u : ℝ => Q.eval (u : ℂ) := by ext u; exact (hQ_eval u).symm
  have hf_cont : Continuous f := by rw [hf_eq_Q]; exact l1_continuous_poly_eval_real Q
  have hf₀_cont : Continuous f₀ := by
    have h1 : (fun u : ℝ => (Real.exp (-lam * u) : ℝ) • (1 : ℂ)) =
        fun u : ℝ => ((Real.exp (-lam * u) : ℝ) : ℂ) * (1 : ℂ) := by ext u; exact Complex.real_smul
    have h2 : (fun u : ℝ => (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂) =
        fun u : ℝ => ((u ^ 2 * Real.exp (-lam * u) : ℝ) : ℂ) * c₂ := by ext u; exact Complex.real_smul
    dsimp only [f₀]; rw [h1, h2]
    have hc1 : Continuous (fun u : ℝ => Real.exp (-lam * u)) := by fun_prop
    have hc2 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-lam * u)) := by fun_prop
    exact ((Complex.continuous_ofReal.comp hc1).mul continuous_const).sub
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const)
  have hf₀_re : ∀ t : ℝ, (f₀ t).re = Real.exp (-lam * t) - (t ^ 2 * Real.exp (-lam * t)) * c₂.re := by
    intro t; dsimp only [f₀]
    rw [Complex.sub_re ((Real.exp (-lam * t) : ℝ) • (1 : ℂ)) ((t ^ 2 * Real.exp (-lam * t) : ℝ) • c₂),
      Complex.real_smul, Complex.real_smul, mul_one, Complex.ofReal_re,
      Complex.mul_re ((t ^ 2 * Real.exp (-lam * t) : ℝ) : ℂ) c₂,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hf₀_im : ∀ t : ℝ, (f₀ t).im = -((t ^ 2 * Real.exp (-lam * t)) * c₂.im) := by
    intro t; dsimp only [f₀]
    rw [Complex.sub_im ((Real.exp (-lam * t) : ℝ) • (1 : ℂ)) ((t ^ 2 * Real.exp (-lam * t) : ℝ) • c₂),
      Complex.real_smul, Complex.real_smul, mul_one, Complex.ofReal_im,
      Complex.mul_im ((t ^ 2 * Real.exp (-lam * t) : ℝ) : ℂ) c₂,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hF₀_re : ∀ s : ℝ, (F₀ s).re = G₀ s - G₂ s * c₂.re := by
    intro s; dsimp only [F₀]
    rw [Complex.sub_re ((G₀ s : ℝ) • (1 : ℂ)) ((G₂ s : ℝ) • c₂),
      Complex.real_smul, Complex.real_smul, mul_one, Complex.ofReal_re,
      Complex.mul_re ((G₂ s : ℝ) : ℂ) c₂, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hF₀_im : ∀ s : ℝ, (F₀ s).im = -(G₂ s * c₂.im) := by
    intro s; dsimp only [F₀]
    rw [Complex.sub_im ((G₀ s : ℝ) • (1 : ℂ)) ((G₂ s : ℝ) • c₂),
      Complex.real_smul, Complex.real_smul, mul_one, Complex.ofReal_im,
      Complex.mul_im ((G₂ s : ℝ) : ℂ) c₂, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hQ_re_im := l1_continuous_poly_eval_real_re_im Q
  have hsub_re_cont : Continuous (fun t : ℝ => (f t - f₀ t).re) := by
    have h : (fun t : ℝ => (f t - f₀ t).re) =
        fun t : ℝ => (Q.eval (t : ℂ)).re - (Real.exp (-lam * t) - (t ^ 2 * Real.exp (-lam * t)) * c₂.re) := by
      ext t; rw [Complex.sub_re (f t) (f₀ t), ← hQ_eval t, hf₀_re t]
    rw [h]
    exact hQ_re_im.1.sub (by fun_prop)
  have hsub_im_cont : Continuous (fun t : ℝ => (f t - f₀ t).im) := by
    have h : (fun t : ℝ => (f t - f₀ t).im) =
        fun t : ℝ => (Q.eval (t : ℂ)).im - (-((t ^ 2 * Real.exp (-lam * t)) * c₂.im)) := by
      ext t; rw [Complex.sub_im (f t) (f₀ t), ← hQ_eval t, hf₀_im t]
    rw [h]
    exact hQ_re_im.2.sub (by fun_prop)
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) z₁, HasDerivAt H (f t - f₀ t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => F.eval (s : ℂ)) (f t) t := by
      rw [← hQ_eval t, ← hFd]; exact l1_hasDerivAt_poly_eval_real F t
    have h2 : HasDerivAt F₀ (f₀ t) t :=
      ((l1_hasDerivAt_exp_neg_antideriv hlam_pos t).smul_const (1 : ℂ)).sub
        ((l1_hasDerivAt_sq_exp_antideriv hlam_pos t).smul_const c₂)
    exact h1.sub h2
  have hH_re : ∀ t ∈ Set.uIcc (0 : ℝ) z₁, HasDerivAt (fun s => (H s).re) (f t - f₀ t).re t := by
    intro t _
    have hfun : (fun s : ℝ => (H s).re) =
        fun s : ℝ => (F.eval (s : ℂ)).re - (G₀ s - G₂ s * c₂.re) := by
      ext s; dsimp only [H]; rw [Complex.sub_re (F.eval (s : ℂ)) (F₀ s), hF₀_re s]
    rw [hfun, Complex.sub_re (f t) (f₀ t), hf₀_re t]
    have h1 : HasDerivAt (fun s : ℝ => (F.eval (s : ℂ)).re) (f t).re t := by
      rw [← hQ_eval t, ← hFd]; exact (l1_hasDerivAt_poly_eval_real_re_im F t).1
    have h2 := (l1_hasDerivAt_exp_neg_antideriv hlam_pos t).sub
      ((l1_hasDerivAt_sq_exp_antideriv hlam_pos t).mul_const c₂.re)
    exact h1.sub h2
  have hH_im : ∀ t ∈ Set.uIcc (0 : ℝ) z₁, HasDerivAt (fun s => (H s).im) (f t - f₀ t).im t := by
    intro t _
    have hfun : (fun s : ℝ => (H s).im) =
        fun s : ℝ => (F.eval (s : ℂ)).im - (-(G₂ s * c₂.im)) := by
      ext s; dsimp only [H]; rw [Complex.sub_im (F.eval (s : ℂ)) (F₀ s), hF₀_im s]
    rw [hfun, Complex.sub_im (f t) (f₀ t), hf₀_im t]
    have h1 : HasDerivAt (fun s : ℝ => (F.eval (s : ℂ)).im) (f t).im t := by
      rw [← hQ_eval t, ← hFd]; exact (l1_hasDerivAt_poly_eval_real_re_im F t).2
    have h2 := ((l1_hasDerivAt_sq_exp_antideriv hlam_pos t).mul_const c₂.im).neg
    exact h1.sub h2
  let G : ℝ → ℝ := fun s =>
    (m ^ 2 / 8) * (-Real.exp (-lam_eff * s) *
      (s ^ 4 / lam_eff + 4 * s ^ 3 / lam_eff ^ 2 + 12 * s ^ 2 / lam_eff ^ 3 +
        24 * s / lam_eff ^ 4 + 24 / lam_eff ^ 5)) +
    ((337 / 1000 : ℝ) * m) * (-Real.exp (-lam_eff * s) *
      (s ^ 3 / lam_eff + 3 * s ^ 2 / lam_eff ^ 2 + 6 * s / lam_eff ^ 3 + 6 / lam_eff ^ 4))
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) z₁, HasDerivAt G (g t) t := by
    intro t _
    exact ((l1_hasDerivAt_pow4_exp_antideriv hlam_eff_pos t).const_mul (m ^ 2 / 8)).add
      ((l1_hasDerivAt_cube_exp_antideriv hlam_eff_pos t).const_mul ((337 / 1000 : ℝ) * m))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hint_le := l1_norm_integral_le_of_re_im_antideriv (le_of_lt hz₁_pos)
    (hf_cont.sub hf₀_cont) hsub_re_cont hsub_im_cont hH_deriv hH_re hH_im
    G g hG_deriv hg_cont hbound
  have hGz₁_le0 : G z₁ ≤ 0 := by
    dsimp only [G]
    have h1 : 0 ≤ (m ^ 2 / 8) * (Real.exp (-lam_eff * z₁) *
        (z₁ ^ 4 / lam_eff + 4 * z₁ ^ 3 / lam_eff ^ 2 + 12 * z₁ ^ 2 / lam_eff ^ 3 +
          24 * z₁ / lam_eff ^ 4 + 24 / lam_eff ^ 5)) := by positivity
    have h2 : 0 ≤ ((337 / 1000 : ℝ) * m) * (Real.exp (-lam_eff * z₁) *
        (z₁ ^ 3 / lam_eff + 3 * z₁ ^ 2 / lam_eff ^ 2 + 6 * z₁ / lam_eff ^ 3 +
          6 / lam_eff ^ 4)) := by positivity
    simp only [neg_mul, mul_neg]
    linarith only [h1, h2]
  have hG0_eq : G 0 = -((m ^ 2 / 8) * (24 / lam_eff ^ 5) +
      ((337 / 1000 : ℝ) * m) * (6 / lam_eff ^ 4)) := by
    dsimp only [G]
    simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 4 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
    ring
  have hnorm_lam : ‖(lam : ℂ) * ∫ u in (0 : ℝ)..z₁, (f u - f₀ u)‖ =
      lam * ‖∫ u in (0 : ℝ)..z₁, (f u - f₀ u)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  rw [hnorm_lam]
  have hprod_le : lam * ‖∫ u in (0 : ℝ)..z₁, (f u - f₀ u)‖ ≤
      lam * ((m ^ 2 / 8) * (24 / lam_eff ^ 5) + ((337 / 1000 : ℝ) * m) * (6 / lam_eff ^ 4)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hlam_pos)
    linarith only [hint_le, hGz₁_le0, hG0_eq]
  have hrew :
      lam * ((m ^ 2 / 8) * (24 / lam_eff ^ 5) + ((337 / 1000 : ℝ) * m) * (6 / lam_eff ^ 4)) =
        ((3 / (9949 / 10000 : ℝ) ^ 5) * R ^ 4 +
          (6 * (337 / 1000 : ℝ) / (9949 / 10000 : ℝ) ^ 4) * R ^ 3) / m ^ 2 := by
    dsimp only [lam_eff, lam]
    field_simp [hm_ne, hR_ne]
    ring
  have hc1 : (3 : ℝ) / (9949 / 10000 : ℝ) ^ 5 ≤ 308 / 100 := by norm_num
  have hc2 : 6 * (337 / 1000 : ℝ) / (9949 / 10000 : ℝ) ^ 4 ≤ 207 / 100 := by norm_num
  have hnum_le :
      (3 / (9949 / 10000 : ℝ) ^ 5) * R ^ 4 +
        (6 * (337 / 1000 : ℝ) / (9949 / 10000 : ℝ) ^ 4) * R ^ 3 ≤
      (308 / 100 : ℝ) * R ^ 4 + (207 / 100 : ℝ) * R ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hc1 (pow_nonneg (le_of_lt hR_pos) 4)
    have h2 := mul_le_mul_of_nonneg_right hc2 (pow_nonneg (le_of_lt hR_pos) 3)
    linarith only [h1, h2]
  have hdiv_le := div_le_div_of_nonneg_right hnum_le (sq_nonneg m)
  linarith only [hprod_le, hrew, hdiv_le]

set_option maxHeartbeats 400000 in
private lemma l1_step1_outer_tail_bound {n : ℕ} (hn : 2 ≤ n) (w_rot : Fin (n - 1) → ℂ)
    {R : ℝ} (hR_pos : 0 < R) (hw_le : ∀ k : Fin (n - 1), ‖w_rot k‖ ≤ 1)
    (hmean_rot : meanW (n - 1) w_rot = ((1 / R : ℝ) : ℂ)) :
    let m : ℝ := ((n - 1 : ℕ) : ℝ)
    let lam : ℝ := m / R
    let z₁ : ℝ := 1 / (100 * R)
    let f : ℝ → ℂ := fun u => ∏ k : Fin (n - 1), (1 - (u : ℂ) * w_rot k)
    ‖(lam : ℂ) * ∫ u in z₁..(1 / R), f u‖ ≤
      2 * Real.exp (-(m / (200 * R ^ 2))) := by
  dsimp only
  have hm_nat : 1 ≤ n - 1 := by omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set lam : ℝ := m / R
  set z₁ : ℝ := 1 / (100 * R)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hlam_pos : 0 < lam := div_pos hm_pos hR_pos
  have hlam_half_pos : 0 < lam / 2 := by positivity
  have hz₁_le : z₁ ≤ 1 / R := by
    dsimp only [z₁]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 100 * R) hR_pos]
    linarith only [hR_pos]
  let Q : Polynomial ℂ := ∏ k : Fin (n - 1), (1 - Polynomial.C (w_rot k) * Polynomial.X)
  let f : ℝ → ℂ := fun u => ∏ k : Fin (n - 1), (1 - (u : ℂ) * w_rot k)
  have hQ_eval : ∀ u : ℝ, Q.eval (u : ℂ) = f u := by
    intro u
    dsimp only [Q, f]
    rw [l1_poly_eval_prod]
    apply Finset.prod_congr rfl; intro k _
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hmom2_le : moment2 (n - 1) w_rot ≤ 1 := by
    unfold moment2
    rw [div_le_one hm_pos]
    calc ∑ k : Fin (n - 1), ‖w_rot k‖ ^ 2
        ≤ ∑ _k : Fin (n - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum; intro k _
          simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg (w_rot k)) (hw_le k) 2
      _ = m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hmean_re : (meanW (n - 1) w_rot).re = 1 / R := by
    rw [hmean_rot, Complex.ofReal_re]
  have hbound : ∀ u ∈ Set.Icc z₁ (1 / R), ‖f u‖ ≤ Real.exp (-(lam / 2) * u) := by
    intro u hu
    have hu_nn : 0 ≤ u := le_trans (by dsimp only [z₁]; positivity) hu.1
    have hamgm := amgm_tail_decay_avg hm_nat w_rot u
    rw [hmean_re] at hamgm
    have hu2_le : u ^ 2 * moment2 (n - 1) w_rot ≤ u * (1 / R) := by
      have h1 : u ^ 2 * moment2 (n - 1) w_rot ≤ u ^ 2 := by
        calc u ^ 2 * moment2 (n - 1) w_rot ≤ u ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hmom2_le (sq_nonneg u)
          _ = u ^ 2 := mul_one _
      have h2 : u ^ 2 ≤ u * (1 / R) := by
        calc u ^ 2 = u * u := sq u
          _ ≤ u * (1 / R) := mul_le_mul_of_nonneg_left hu.2 hu_nn
      linarith only [h1, h2]
    have hle_exp : ‖f u‖ ^ ((2 : ℝ) / m) ≤ Real.exp (-(u / R)) := by
      have h1 : 1 - u / R ≤ Real.exp (-(u / R)) := by
        linarith [Real.add_one_le_exp (-(u / R))]
      have h2 : 1 - 2 * u * (1 / R) + u ^ 2 * moment2 (n - 1) w_rot ≤ 1 - u / R := by
        have heq : u * (1 / R) = u / R := by ring
        linarith only [hu2_le, heq]
      exact le_trans (le_trans hamgm h2) h1
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (f u)) _) hle_exp
      (by positivity : (0 : ℝ) ≤ m / 2)
    rw [← Real.rpow_mul (norm_nonneg (f u))] at hrpow
    have hexp1 : (2 : ℝ) / m * (m / 2) = 1 := by field_simp [hm_ne]
    rw [hexp1, Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos (-(u / R))), Real.log_exp] at hrpow
    have harg : -(u / R) * (m / 2) = -(lam / 2) * u := by dsimp only [lam]; ring
    rwa [harg] at hrpow
  obtain ⟨F, _, hFd⟩ := l1_exists_poly_antideriv Q
  have hf_eq_Q : f = fun u : ℝ => Q.eval (u : ℂ) := by ext u; exact (hQ_eval u).symm
  have hQ_re_im := l1_continuous_poly_eval_real_re_im Q
  have hf_re_cont : Continuous (fun u : ℝ => (f u).re) := by rw [hf_eq_Q]; exact hQ_re_im.1
  have hf_im_cont : Continuous (fun u : ℝ => (f u).im) := by rw [hf_eq_Q]; exact hQ_re_im.2
  have hF_deriv : ∀ t ∈ Set.uIcc z₁ (1 / R), HasDerivAt (fun s : ℝ => F.eval (s : ℂ)) (f t) t := by
    intro t _
    rw [← hQ_eval t, ← hFd]; exact l1_hasDerivAt_poly_eval_real F t
  have hF_re : ∀ t ∈ Set.uIcc z₁ (1 / R),
      HasDerivAt (fun s : ℝ => (F.eval (s : ℂ)).re) (f t).re t := by
    intro t _
    rw [← hQ_eval t, ← hFd]; exact (l1_hasDerivAt_poly_eval_real_re_im F t).1
  have hF_im : ∀ t ∈ Set.uIcc z₁ (1 / R),
      HasDerivAt (fun s : ℝ => (F.eval (s : ℂ)).im) (f t).im t := by
    intro t _
    rw [← hQ_eval t, ← hFd]; exact (l1_hasDerivAt_poly_eval_real_re_im F t).2
  let G : ℝ → ℝ := fun s => -Real.exp (-(lam / 2) * s) / (lam / 2)
  have hG_deriv : ∀ t ∈ Set.uIcc z₁ (1 / R), HasDerivAt G (Real.exp (-(lam / 2) * t)) t := by
    intro t _; exact l1_hasDerivAt_exp_neg_antideriv hlam_half_pos t
  have hint_le := l1_norm_integral_le_of_re_im_antideriv hz₁_le
    (by rw [hf_eq_Q]; exact l1_continuous_poly_eval_real Q) hf_re_cont hf_im_cont
    hF_deriv hF_re hF_im G (fun u => Real.exp (-(lam / 2) * u)) hG_deriv (by fun_prop) hbound
  have hG_le : G (1 / R) - G z₁ ≤ Real.exp (-(m / (200 * R ^ 2))) / (lam / 2) := by
    dsimp only [G]
    have harg : -(lam / 2) * z₁ = -(m / (200 * R ^ 2)) := by
      dsimp only [lam, z₁]; field_simp [hR_ne]; ring
    rw [harg]
    have hpos : 0 < Real.exp (-(lam / 2) * (1 / R)) / (lam / 2) :=
      div_pos (Real.exp_pos _) hlam_half_pos
    linarith only [hpos]
  have hnorm_lam : ‖(lam : ℂ) * ∫ u in z₁..(1 / R), f u‖ = lam * ‖∫ u in z₁..(1 / R), f u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  rw [hnorm_lam]
  have hprod := mul_le_mul_of_nonneg_left (le_trans hint_le hG_le) (le_of_lt hlam_pos)
  have hrhs : lam * (Real.exp (-(m / (200 * R ^ 2))) / (lam / 2)) =
      2 * Real.exp (-(m / (200 * R ^ 2))) := by
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    field_simp [hlam_ne]
  linarith only [hprod, hrhs]

set_option maxHeartbeats 400000 in
/-- **Unconditional Step 1 Second-Order Laplace Asymptotic for Any Mathlib `P : Polynomial ℂ`**:
    For any normalized Dual Smale polynomial `P : Polynomial ℂ` with nonzero empirical mean
    `m₁ = meanW (n - 1) (invCrit ζ)` and `100 * R ^ 2 ≤ n - 1` (where `R = 1 / ‖m₁‖`):
      `‖(n - 1) * m₁ * P(conj m₁) - (1 - m₁⁻¹ ^ 2 * m₂ / (n - 1))‖
        ≤ (3.08 * R ^ 4 + 2.07 * R ^ 3) / (n - 1) ^ 2 + 3.05 * exp (-(n - 1) / (200 * R ^ 2))`. -/
theorem step1_second_order_asymptotic_poly {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    (hm1 : meanW (n - 1) (invCrit ζ) ≠ 0)
    (hn_S1 : 100 * (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 ≤ ((n - 1 : ℕ) : ℝ)) :
    ‖((n - 1 : ℕ) : ℂ) * meanW (n - 1) (invCrit ζ) *
        P.eval (starRingEnd ℂ (meanW (n - 1) (invCrit ζ))) -
      (1 - (meanW (n - 1) (invCrit ζ))⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ) /
        ((n - 1 : ℕ) : ℂ))‖ ≤
      ((308 / 100 : ℝ) * (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 4 +
        (207 / 100 : ℝ) * (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 3) / ((n - 1 : ℕ) : ℝ) ^ 2 +
        (305 / 100 : ℝ) *
          Real.exp (-(((n - 1 : ℕ) : ℝ) / (200 * (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2))) := by
  have hm_nat : 1 ≤ n - 1 := by have := hP.hn; omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set m₁ : ℂ := meanW (n - 1) (invCrit ζ)
  set R : ℝ := 1 / ‖m₁‖
  set lam : ℝ := m / R
  set z₁ : ℝ := 1 / (100 * R)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : 0 < ‖m₁‖ := norm_pos_iff.mpr hm1
  have hm1_le1 : ‖m₁‖ ≤ 1 := norm_meanW_le_one hm_nat (invCrit ζ) hP.invCrit_le_one
  have hR_ge : 1 ≤ R := by dsimp only [R]; rw [le_div_iff₀ hm1_pos, one_mul]; exact hm1_le1
  have hR_pos : 0 < R := by linarith only [hR_ge]
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hS1_ge : 1 ≤ m / (100 * R ^ 2) := by
    rw [one_le_div (by positivity : (0 : ℝ) < 100 * R ^ 2)]
    exact hn_S1
  -- Unit rotation direction `u_dir = conj(m₁) / ‖m₁‖`
  set u_dir : ℂ := starRingEnd ℂ m₁ / (‖m₁‖ : ℂ)
  have hu_dir_norm : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]
    rw [norm_div, l1_norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm1_pos,
      div_self (ne_of_gt hm1_pos)]
  have hu_dir_ne : u_dir ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu_dir_norm; norm_num at hu_dir_norm
  have hmul_conj : m₁ * starRingEnd ℂ m₁ = ((‖m₁‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.mul_re m₁ (starRingEnd ℂ m₁), Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · rw [Complex.mul_im m₁ (starRingEnd ℂ m₁), Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hm1_udir : m₁ * u_dir = ((1 / R : ℝ) : ℂ) := by
    have hnorm_ne_c : (‖m₁‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm1_pos
    have h1R : 1 / R = ‖m₁‖ := by dsimp only [R]; field_simp [ne_of_gt hm1_pos]
    rw [h1R]
    dsimp only [u_dir]
    rw [mul_div_assoc', hmul_conj, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnorm_ne_c]
  have hconj_eq : starRingEnd ℂ m₁ = ((1 / R : ℝ) : ℂ) * u_dir := by
    have hnorm_ne_c : (‖m₁‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm1_pos
    have h1R : 1 / R = ‖m₁‖ := by dsimp only [R]; field_simp [ne_of_gt hm1_pos]
    rw [h1R]
    dsimp only [u_dir]
    rw [mul_div_cancel₀ _ hnorm_ne_c]
  have hR_udir : (R : ℂ) * u_dir = m₁⁻¹ := by
    apply mul_left_cancel₀ hm1
    calc m₁ * ((R : ℂ) * u_dir) = (R : ℂ) * (m₁ * u_dir) := by ring
      _ = (R : ℂ) * ((1 / R : ℝ) : ℂ) := by rw [hm1_udir]
      _ = 1 := by rw [← Complex.ofReal_mul, mul_one_div_cancel hR_ne, Complex.ofReal_one]
      _ = m₁ * m₁⁻¹ := (mul_inv_cancel₀ hm1).symm
  -- Rotated inverse critical points `w_rot k = invCrit ζ k * u_dir`
  let w_rot : Fin (n - 1) → ℂ := fun k => invCrit ζ k * u_dir
  have hw_le : ∀ k : Fin (n - 1), ‖w_rot k‖ ≤ 1 := by
    intro k; dsimp only [w_rot]
    rw [norm_mul, hu_dir_norm, mul_one]
    exact hP.invCrit_le_one k
  have hmean_rot : meanW (n - 1) w_rot = ((1 / R : ℝ) : ℂ) := by
    have hfun : w_rot = fun k => u_dir * invCrit ζ k := by ext k; dsimp only [w_rot]; ring
    rw [hfun, meanW_scale (n - 1) (invCrit ζ) u_dir, mul_comm, hm1_udir]
  set m2r : ℂ := meanSq (n - 1) w_rot
  have hm2r_le : ‖m2r‖ ≤ 1 := norm_meanSq_le_one hm_nat w_rot hw_le
  have hm2r_id : ((R ^ 2 : ℝ) : ℂ) * m2r = m₁⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ) := by
    have hfun : w_rot = fun k => u_dir * invCrit ζ k := by ext k; dsimp only [w_rot]; ring
    dsimp only [m2r]
    rw [hfun, meanSq_scale (n - 1) (invCrit ζ) u_dir]
    calc ((R ^ 2 : ℝ) : ℂ) * (u_dir ^ 2 * meanSq (n - 1) (invCrit ζ))
        = ((R : ℂ) * u_dir) ^ 2 * meanSq (n - 1) (invCrit ζ) := by
          rw [Complex.ofReal_pow]; ring
      _ = m₁⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ) := by rw [hR_udir]
  -- Exact integral representation on `[0, 1 / R]`
  let f : ℝ → ℂ := fun u => ∏ k : Fin (n - 1), (1 - (u : ℂ) * w_rot k)
  have hderiv_eq : ∀ u : ℝ, (Polynomial.derivative P).eval ((u : ℂ) * u_dir) = f u := by
    intro u
    rw [hP.deriv_eq_prod, l1_poly_eval_prod]
    apply Finset.prod_congr rfl; intro k _
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, w_rot, invCrit]
    ring
  have hP_int :
      ((n - 1 : ℕ) : ℂ) * m₁ * P.eval (starRingEnd ℂ m₁) =
        (lam : ℂ) * ∫ u in (0 : ℝ)..(1 / R), f u := by
    have hftc := l1_poly_eval_dir_integral P hP.eval_zero hu_dir_ne (1 / R)
    rw [← hconj_eq] at hftc
    have hfun : (fun u : ℝ => (Polynomial.derivative P).eval ((u : ℂ) * u_dir)) = f := by
      ext u; exact hderiv_eq u
    rw [hfun] at hftc
    have hlam_eq : (lam : ℂ) = ((n - 1 : ℕ) : ℂ) * m₁ * u_dir := by
      dsimp only [lam, m]
      rw [mul_assoc, hm1_udir]
      simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
      ring
    rw [hlam_eq, mul_assoc, hftc]
  -- Split `[0, 1 / R] = [0, z₁] ∪ [z₁, 1 / R]` and subtract `f₀` on `[0, z₁]`
  set c₂ : ℂ := ((m / 2 : ℝ) : ℂ) * m2r
  let f₀ : ℝ → ℂ := fun u =>
    (Real.exp (-lam * u) : ℝ) • (1 : ℂ) - (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂
  have hf_cont : Continuous f := by
    have hfun : f = fun u : ℝ => (Polynomial.derivative P).eval ((u : ℂ) * u_dir) := by
      ext u; exact (hderiv_eq u).symm
    rw [hfun]; exact l1_continuous_poly_eval_dir (Polynomial.derivative P) u_dir
  have hf₀_cont : Continuous f₀ := by
    have h1 : (fun u : ℝ => (Real.exp (-lam * u) : ℝ) • (1 : ℂ)) =
        fun u : ℝ => ((Real.exp (-lam * u) : ℝ) : ℂ) * (1 : ℂ) := by ext u; exact Complex.real_smul
    have h2 : (fun u : ℝ => (u ^ 2 * Real.exp (-lam * u) : ℝ) • c₂) =
        fun u : ℝ => ((u ^ 2 * Real.exp (-lam * u) : ℝ) : ℂ) * c₂ := by ext u; exact Complex.real_smul
    dsimp only [f₀]; rw [h1, h2]
    have hc1 : Continuous (fun u : ℝ => Real.exp (-lam * u)) := by fun_prop
    have hc2 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-lam * u)) := by fun_prop
    exact ((Complex.continuous_ofReal.comp hc1).mul continuous_const).sub
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const)
  have hadj : (∫ u in (0 : ℝ)..z₁, f u) + (∫ u in z₁..(1 / R), f u) =
      ∫ u in (0 : ℝ)..(1 / R), f u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 z₁) (hf_cont.intervalIntegrable z₁ (1 / R))
  have hsub : ∫ u in (0 : ℝ)..z₁, (f u - f₀ u) =
      (∫ u in (0 : ℝ)..z₁, f u) - ∫ u in (0 : ℝ)..z₁, f₀ u :=
    intervalIntegral.integral_sub
      (hf_cont.intervalIntegrable 0 z₁) (hf₀_cont.intervalIntegrable 0 z₁)
  have hdecomp :
      ((n - 1 : ℕ) : ℂ) * m₁ * P.eval (starRingEnd ℂ m₁) -
        (1 - m₁⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ) / ((n - 1 : ℕ) : ℂ)) =
      ((lam : ℂ) * (∫ u in (0 : ℝ)..z₁, f₀ u) - (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ))) +
      (lam : ℂ) * (∫ u in (0 : ℝ)..z₁, (f u - f₀ u)) +
      (lam : ℂ) * (∫ u in z₁..(1 / R), f u) := by
    rw [hP_int, ← hadj, hm2r_id]
    have hmc : (m : ℂ) = ((n - 1 : ℕ) : ℂ) := Complex.ofReal_natCast (n - 1)
    rw [hmc]
    linear_combination -(lam : ℂ) * hsub
  have h1 := l1_step1_main_trunc_bound hm_pos hR_pos hm2r_le hS1_ge
  have h2 := l1_step1_inner_err_bound hP.hn w_rot hR_ge hw_le hmean_rot
  have h3 := l1_step1_outer_tail_bound hP.hn w_rot hR_pos hw_le hmean_rot
  dsimp only at h1 h2 h3
  rw [hdecomp]
  have htri1 := norm_add_le
    (((lam : ℂ) * (∫ u in (0 : ℝ)..z₁, f₀ u) - (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ))) +
      (lam : ℂ) * (∫ u in (0 : ℝ)..z₁, (f u - f₀ u)))
    ((lam : ℂ) * (∫ u in z₁..(1 / R), f u))
  have htri2 := norm_add_le
    ((lam : ℂ) * (∫ u in (0 : ℝ)..z₁, f₀ u) - (1 - ((R ^ 2 : ℝ) : ℂ) * m2r / (m : ℂ)))
    ((lam : ℂ) * (∫ u in (0 : ℝ)..z₁, (f u - f₀ u)))
  linarith only [htri1, htri2, h1, h2, h3]

/-! ### Part 3: Universal Outer-Tail Monotonicity & Non-Circular Lock 1 Deduction -/

/-- **Universal Monotonicity of `x ↦ x ^ 2 * exp (-α * x)`**:
    For every `α > 0` and `2 / α ≤ x ≤ y`,
      `y ^ 2 * Real.exp (-α * y) ≤ x ^ 2 * Real.exp (-α * x)`. -/
theorem quad_exp_tail_antitone {α x y : ℝ} (hα : 0 < α) (hx : 2 / α ≤ x) (hxy : x ≤ y) :
    y ^ 2 * Real.exp (-α * y) ≤ x ^ 2 * Real.exp (-α * x) := by
  let g : ℝ → ℝ := fun s => -(s ^ 2 * Real.exp (-α * s))
  let g' : ℝ → ℝ := fun t => t * (α * t - 2) * Real.exp (-α * t)
  have hderiv : ∀ t ∈ Set.uIcc x y, HasDerivAt g (g' t) t := by
    intro t _
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      refine ((hasDerivAt_id' t).pow 2).congr_deriv ?_
      simp only [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
        pow_one, mul_one]
    have hlin : HasDerivAt (fun s : ℝ => -α * s) (-α) t :=
      ((hasDerivAt_id' t).const_mul (-α)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
      hlin.exp
    refine (hsq.mul hexp).neg.congr_deriv ?_
    dsimp only [g']
    ring
  have hcont : Continuous g' := by dsimp only [g']; fun_prop
  have hftc : ∫ t in x..y, g' t = g y - g x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x y)
  have hnn : 0 ≤ ∫ t in x..y, g' t := by
    refine intervalIntegral.integral_nonneg hxy (fun t ht => ?_)
    dsimp only [g']
    have ht_ge : 2 / α ≤ t := le_trans hx ht.1
    have ht_nn : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ 2 / α) ht_ge
    have hαt_ge2 : 2 ≤ α * t := by
      have h := mul_le_mul_of_nonneg_left ht_ge (le_of_lt hα)
      have hl : α * (2 / α) = 2 := by field_simp [ne_of_gt hα]
      linarith only [h, hl]
    have h1 : 0 ≤ α * t - 2 := by linarith only [hαt_ge2]
    have h2 : 0 ≤ Real.exp (-α * t) := le_of_lt (Real.exp_pos _)
    exact mul_nonneg (mul_nonneg ht_nn h1) h2
  dsimp only [g] at hftc
  linarith only [hftc, hnn]

/-- **Universal Wave-10 Outer-Tail Bound at `(1 / 2, 1 / 2)` for Every `n ≥ 78500000000`**:
    Extends the fixed-point inequality `nLock1ExpWave10_half_half_lt_7_85e10.2` at
    `N = 78500000000` monotonically to all `n ≥ 78500000000`. -/
theorem lock1_outer_tail_lt_half_half {n : ℕ} (hn : (78500000000 : ℝ) ≤ (n : ℝ)) :
    (65 / 10 : ℝ) * r0Wave9 (1 / 2) (1 / 2) * (n : ℝ) ^ 2 *
      Real.exp (-((999 / 1000 : ℝ) * cStarWave10HalfHalf * ((n : ℝ) - 1))) <
      (4 / 1000 : ℝ) * deltaLoWave10HalfHalf := by
  set R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
  have hR₀_eq : R₀ = 32032 / 1000 := r0_wave9_eval_half_half.1
  have hR₀_pos : 0 < R₀ := by rw [hR₀_eq]; norm_num
  set c_star : ℝ := cStarWave10HalfHalf
  set α : ℝ := (999 / 1000 : ℝ) * c_star
  -- Lower bound `c_lo < c_star` to establish `2 / α ≤ 78500000000`
  set R₁_min : ℝ := 805 / 10
  set C₄_lo : ℝ := 13566 / 1000000
  set mf_sc_lo : ℝ := 5944 / 100000
  set c_lo : ℝ :=
    (C₄_lo / (32032 / 1000 : ℝ) ^ 4) * mf_sc_lo /
      ((6932 / 10000 : ℝ) + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / (32032 / 1000 : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 6932 / 10000 := log_two_lt_6932_div_10000
  have hden_pos : 0 < Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / (32032 / 1000 : ℝ) := by
    have h1 : 0 < (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / (32032 / 1000 : ℝ) := by
      dsimp only [R₁_min]; norm_num
    linarith only [hlog2_pos, h1]
  have hD_pos : 0 < (6932 / 10000 : ℝ) + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / (32032 / 1000 : ℝ) := by
    dsimp only [R₁_min]; norm_num
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo, C₄_lo, mf_sc_lo, R₁_min]; norm_num
  have hcstar_gt : c_lo < c_star := by
    dsimp only [c_lo, c_star, cStarWave10HalfHalf]
    rw [r0_wave9_eval_half_half.1]
    have hnum_pos : 0 < (C₄_lo / (32032 / 1000 : ℝ) ^ 4) * mf_sc_lo := by
      dsimp only [C₄_lo, mf_sc_lo]; norm_num
    rw [div_lt_div_iff₀ hD_pos hden_pos]
    exact mul_lt_mul_of_pos_left (by linarith only [hlog2_lt]) hnum_pos
  have hα_pos : 0 < α := mul_pos (by norm_num) (lt_trans hclo_pos hcstar_gt)
  have hα_gt : (999 / 1000 : ℝ) * c_lo < α :=
    mul_lt_mul_of_pos_left hcstar_gt (by norm_num)
  have h2_le : 2 / α ≤ 78500000000 := by
    have hnum : 2 ≤ ((999 / 1000 : ℝ) * c_lo) * 78500000000 := by
      dsimp only [c_lo, C₄_lo, mf_sc_lo, R₁_min]; norm_num
    rw [div_le_iff₀ hα_pos]
    have hmono : ((999 / 1000 : ℝ) * c_lo) * 78500000000 < α * 78500000000 :=
      mul_lt_mul_of_pos_right hα_gt (by norm_num)
    linarith only [hnum, hmono]
  have hant := quad_exp_tail_antitone hα_pos h2_le hn
  -- Shift `-α * x` to `-α * (x - 1)` by multiplying by `exp α > 0`
  have hshift :
      (n : ℝ) ^ 2 * Real.exp (-α * ((n : ℝ) - 1)) ≤
        (78500000000 : ℝ) ^ 2 * Real.exp (-α * (78500000000 - 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hant (le_of_lt (Real.exp_pos α))
    have hl : (n : ℝ) ^ 2 * Real.exp (-α * (n : ℝ)) * Real.exp α =
        (n : ℝ) ^ 2 * Real.exp (-α * ((n : ℝ) - 1)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : (78500000000 : ℝ) ^ 2 * Real.exp (-α * 78500000000) * Real.exp α =
        (78500000000 : ℝ) ^ 2 * Real.exp (-α * (78500000000 - 1)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith only [hmul, hl, hr]
  have hscaled := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ (65 / 10 : ℝ) * R₀)
  have hbase := nLock1ExpWave10_half_half_lt_7_85e10.2
  have hl_arg : -α * ((n : ℝ) - 1) = -(α * ((n : ℝ) - 1)) := by ring
  have hr_arg : -α * (78500000000 - 1 : ℝ) = -(α * (78500000000 - 1 : ℝ)) := by ring
  rw [hl_arg, hr_arg] at hscaled
  have hmul_assoc1 :
      (65 / 10 : ℝ) * R₀ * ((n : ℝ) ^ 2 * Real.exp (-(α * ((n : ℝ) - 1)))) =
        (65 / 10 : ℝ) * R₀ * (n : ℝ) ^ 2 * Real.exp (-(α * ((n : ℝ) - 1))) := by ring
  have hmul_assoc2 :
      (65 / 10 : ℝ) * R₀ * ((78500000000 : ℝ) ^ 2 * Real.exp (-(α * (78500000000 - 1)))) =
        (65 / 10 : ℝ) * R₀ * (78500000000 : ℝ) ^ 2 * Real.exp (-(α * (78500000000 - 1))) := by ring
  dsimp only [R₀, α, c_star] at hscaled hmul_assoc1 hmul_assoc2
  linarith only [hscaled, hmul_assoc1, hmul_assoc2, hbase]

private lemma l1_le_finMax : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin (m + 1)), f k ≤ finMax f
  | 0, f, k => by
    have hk : k = 0 := Fin.eq_zero k
    rw [hk]; exact le_rfl
  | _ + 1, f, k => by
    refine Fin.lastCases ?_ ?_ k
    · exact le_max_right _ _
    · intro i
      exact le_trans (l1_le_finMax (fun j => f j.castSucc) i) (le_max_left _ _)

private lemma l1_le_finMaxOfPos {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (k : Fin m) :
    f k ≤ finMaxOfPos hm f := by
  unfold finMaxOfPos
  have h := l1_le_finMax (fun j : Fin (m - 1 + 1) => f ⟨j.1, by omega⟩) ⟨k.1, by omega⟩
  simpa using h

set_option maxHeartbeats 400000 in
/-- **Non-Circular Lock 1 Deduction (`1 < dualSmaleMaxPoly`) from `Lock1PotentialAndTailInput`**:
    Combines the unconditional Step 1 second-order Laplace asymptotic
    (`step1_second_order_asymptotic_poly`), `step1_second_order_main_term_ge`,
    and `step1_wave10_general_margin` to prove `1 < dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock1_exceeds_one_of_potential_and_tail_poly
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ} {R₀ c_star Δ_tilde : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hR₀_ge : 1 ≤ R₀)
    (hΔ_pos : 0 < Δ_tilde)
    (hΔ_small : R₀ ^ 2 * Δ_tilde ≤ 1 / 500)
    (hmean : 1 / R₀ < ‖meanW (n - 1) (invCrit ζ)‖)
    (hvar : (55 / 100 : ℝ) < (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 * varAbs (n - 1) (invCrit ζ))
    (hL1 : Lock1PotentialAndTailInput P n hP.hn ζ R₀ c_star Δ_tilde)
    (he₁ : 1 / ((n - 1 : ℕ) : ℝ) ≤ (980 / 1000 : ℝ) * Δ_tilde)
    (he₂ : ((308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3) / ((n - 1 : ℕ) : ℝ) ^ 2 ≤
      (8 / 1000 : ℝ) * Δ_tilde)
    (he₃ : (305 / 100 : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / (200 * R₀ ^ 2))) ≤
      (4 / 1000 : ℝ) * Δ_tilde)
    (he₄ : (65 / 10 : ℝ) * R₀ * (n : ℝ) ^ 2 *
      Real.exp (-((999 / 1000 : ℝ) * c_star * ((n : ℝ) - 1))) ≤
      (4 / 1000 : ℝ) * Δ_tilde) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  have hm_nat : 1 ≤ n - 1 := by have := hP.hn; omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  set m₁ : ℂ := meanW (n - 1) (invCrit ζ)
  set R : ℝ := 1 / ‖m₁‖
  set M₂ : ℝ := m2Plus n (invCrit ζ)
  set Δ : ℝ := M₂ * Δ_tilde
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm_ne_c : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR₀_pos : 0 < R₀ := by linarith only [hR₀_ge]
  have hm1_pos : 0 < ‖m₁‖ := lt_trans (div_pos zero_lt_one hR₀_pos) hmean
  have hm1_ne : m₁ ≠ 0 := norm_pos_iff.mp hm1_pos
  have hm1_le1 : ‖m₁‖ ≤ 1 := norm_meanW_le_one hm_nat (invCrit ζ) hP.invCrit_le_one
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; rw [le_div_iff₀ hm1_pos, one_mul]; exact hm1_le1
  have hR_pos : 0 < R := by linarith only [hR_ge1]
  have hR_lt_R₀ : R < R₀ := by
    dsimp only [R]
    rw [div_lt_iff₀ hm1_pos]
    have h := mul_lt_mul_of_pos_right hmean hR₀_pos
    rw [one_div_mul_cancel (ne_of_gt hR₀_pos), mul_comm] at h
    exact h
  have hR_le_R₀ : R ≤ R₀ := le_of_lt hR_lt_R₀
  have hM₂_ge1 : 1 ≤ M₂ := one_le_m2Plus n (invCrit ζ)
  have hM₂_le_R2 : M₂ ≤ R ^ 2 := m2Plus_le_inv_norm_meanW_sq hP.hn (invCrit ζ) hP.invCrit_le_one hm1_ne
  have hR2_le : R ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_R₀ 2
  have hM₂_le_R₀2 : M₂ ≤ R₀ ^ 2 := le_trans hM₂_le_R2 hR2_le
  have hΔ_gt0 : 0 < Δ := mul_pos (by linarith only [hM₂_ge1]) hΔ_pos
  have hΔ_tilde_le_Δ : Δ_tilde ≤ Δ := by
    dsimp only [Δ]
    have h := mul_le_mul_of_nonneg_right hM₂_ge1 (le_of_lt hΔ_pos)
    linarith only [h]
  have hΔ_le_500 : Δ ≤ 1 / 500 := by
    dsimp only [Δ]
    have h := mul_le_mul_of_nonneg_right hM₂_le_R₀2 (le_of_lt hΔ_pos)
    linarith only [h, hΔ_small]
  -- Deduce `100 * R ^ 2 ≤ m` from `hΔ_small` and `he₁`
  have hn_S1 : 100 * R ^ 2 ≤ m := by
    have h1 : 1 ≤ m * ((980 / 1000 : ℝ) * Δ_tilde) := by
      have h := (div_le_iff₀ hm_pos).mp he₁
      rw [mul_comm] at h
      exact h
    have h2 : 100 * R₀ ^ 2 * ((980 / 1000 : ℝ) * Δ_tilde) ≤ 1 := by
      have hid : 100 * R₀ ^ 2 * ((980 / 1000 : ℝ) * Δ_tilde) = 98 * (R₀ ^ 2 * Δ_tilde) := by ring
      linarith only [hid, hΔ_small]
    have h3 : 100 * R₀ ^ 2 * ((980 / 1000 : ℝ) * Δ_tilde) ≤ m * ((980 / 1000 : ℝ) * Δ_tilde) :=
      le_trans h2 h1
    have hR₀_S1 : 100 * R₀ ^ 2 ≤ m :=
      le_of_mul_le_mul_right h3 (mul_pos (by norm_num) hΔ_pos)
    linarith only [hR2_le, hR₀_S1]
  -- Extract witness `j_star` from `hL1`
  obtain ⟨j_star, hmod, htail⟩ := hL1.witness hmean hvar
  have htail_le :
      ‖(n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁))‖ ≤
        (4 / 1000 : ℝ) * Δ := by
    have h1 : (4 / 1000 : ℝ) * Δ_tilde ≤ (4 / 1000 : ℝ) * Δ :=
      mul_le_mul_of_nonneg_left hΔ_tilde_le_Δ (by norm_num)
    exact le_trans htail (le_trans he₄ h1)
  -- Step 1 second-order Laplace asymptotic
  set S_val : ℂ := ((n - 1 : ℕ) : ℂ) * m₁ * P.eval (starRingEnd ℂ m₁)
  set M_val : ℂ := 1 - m₁⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ) / ((n - 1 : ℕ) : ℂ)
  have hasymp := step1_second_order_asymptotic_poly hP hm1_ne hn_S1
  change ‖S_val - M_val‖ ≤
      ((308 / 100 : ℝ) * R ^ 4 + (207 / 100 : ℝ) * R ^ 3) / m ^ 2 +
        (305 / 100 : ℝ) * Real.exp (-(m / (200 * R ^ 2))) at hasymp
  have herr_alg :
      ((308 / 100 : ℝ) * R ^ 4 + (207 / 100 : ℝ) * R ^ 3) / m ^ 2 ≤ (8 / 1000 : ℝ) * Δ := by
    have hR4 : R ^ 4 ≤ R₀ ^ 4 := pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_R₀ 4
    have hR3 : R ^ 3 ≤ R₀ ^ 3 := pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_R₀ 3
    have hnum : (308 / 100 : ℝ) * R ^ 4 + (207 / 100 : ℝ) * R ^ 3 ≤
        (308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3 := by linarith only [hR4, hR3]
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg m)
    have hΔ_mono : (8 / 1000 : ℝ) * Δ_tilde ≤ (8 / 1000 : ℝ) * Δ :=
      mul_le_mul_of_nonneg_left hΔ_tilde_le_Δ (by norm_num)
    exact le_trans hdiv (le_trans he₂ hΔ_mono)
  have herr_exp :
      (305 / 100 : ℝ) * Real.exp (-(m / (200 * R ^ 2))) ≤ (4 / 1000 : ℝ) * Δ := by
    have hdiv_ge : m / (200 * R₀ ^ 2) ≤ m / (200 * R ^ 2) :=
      div_le_div_of_nonneg_left (le_of_lt hm_pos) (by positivity) (by linarith only [hR2_le])
    have hexp_le : Real.exp (-(m / (200 * R ^ 2))) ≤ Real.exp (-(m / (200 * R₀ ^ 2))) :=
      Real.exp_le_exp.mpr (by linarith only [hdiv_ge])
    have h1 := mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 305 / 100)
    have hΔ_mono : (4 / 1000 : ℝ) * Δ_tilde ≤ (4 / 1000 : ℝ) * Δ :=
      mul_le_mul_of_nonneg_left hΔ_tilde_le_Δ (by norm_num)
    exact le_trans h1 (le_trans he₃ hΔ_mono)
  have hS_diff_le : ‖S_val - M_val‖ ≤ (8 / 1000 : ℝ) * Δ + (4 / 1000 : ℝ) * Δ :=
    le_trans hasymp (add_le_add herr_alg herr_exp)
  -- Lower bound `‖M_val‖ ≥ 1 - (980 / 1000) * Δ` via `step1_second_order_main_term_ge`
  have hnm1_cast : m = (n : ℝ) - 1 := by
    dsimp only [m]
    exact Nat.cast_sub (by have := hP.hn; omega)
  have hM_val_lb : 1 - (980 / 1000 : ℝ) * Δ ≤ ‖M_val‖ := by
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hP.hn
      linarith only [h2]
    have hm2_le : (1 : ℝ) ^ 2 * (m₁⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ)).re ≤ M₂ := by
      rw [one_pow, one_mul]
      exact le_max_right _ _
    have hmain := step1_second_order_main_term_ge hn_gt1 hm2_le
    have hM_eq : (1 : ℂ) - (m₁⁻¹ ^ 2 * meanSq (n - 1) (invCrit ζ)) *
        ((((1 : ℝ) ^ 2 / ((n : ℝ) - 1) : ℝ) : ℂ)) = M_val := by
      dsimp only [M_val]
      rw [← hnm1_cast, one_pow, Complex.ofReal_div, Complex.ofReal_one,
        show (m : ℂ) = ((n - 1 : ℕ) : ℂ) from Complex.ofReal_natCast (n - 1)]
      ring
    rw [hM_eq, ← hnm1_cast] at hmain
    have hM2_div : M₂ / m ≤ (980 / 1000 : ℝ) * Δ := by
      have hmul := mul_le_mul_of_nonneg_left he₁ (by linarith only [hM₂_ge1] : 0 ≤ M₂)
      have hl : M₂ * (1 / m) = M₂ / m := by ring
      have hr : M₂ * ((980 / 1000 : ℝ) * Δ_tilde) = (980 / 1000 : ℝ) * Δ := by
        dsimp only [Δ]; ring
      linarith only [hmul, hl, hr]
    linarith only [hmain, hM2_div]
  have hS_val_lb : 1 - (980 / 1000 : ℝ) * Δ - (8 / 1000 : ℝ) * Δ - (4 / 1000 : ℝ) * Δ ≤ ‖S_val‖ := by
    have htri : ‖M_val‖ ≤ ‖S_val‖ + ‖S_val - M_val‖ := by
      calc ‖M_val‖ = ‖S_val - (S_val - M_val)‖ := by congr 1; ring
        _ ≤ ‖S_val‖ + ‖S_val - M_val‖ := norm_sub_le _ _
    linarith only [htri, hM_val_lb, hS_diff_le]
  -- Exact decomposition of `(n : ℂ) * P.eval (ζ j_star) / ζ j_star`
  have hquot_id :
      (n : ℂ) * P.eval (ζ j_star) / ζ j_star =
        ((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) * S_val +
        (n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁)) := by
    dsimp only [S_val]
    have h1 : ((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) *
        (((n - 1 : ℕ) : ℂ) * m₁ * P.eval (starRingEnd ℂ m₁)) =
        (n : ℂ) * invCrit ζ j_star * P.eval (starRingEnd ℂ m₁) := by
      field_simp [hm_ne_c, hm1_ne]
    rw [h1]
    dsimp only [invCrit]
    rw [div_eq_mul_inv]
    ring
  have hmain_term_lb :
      (1 + Δ) * (1 - (980 / 1000 : ℝ) * Δ - (8 / 1000 : ℝ) * Δ - (4 / 1000 : ℝ) * Δ) ≤
        ‖((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) * S_val‖ := by
    rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / m := by
      rw [one_le_div hm_pos, hnm1_cast]; linarith
    have hbase_nn : 0 ≤ 1 - (980 / 1000 : ℝ) * Δ - (8 / 1000 : ℝ) * Δ - (4 / 1000 : ℝ) * Δ := by
      linarith only [hΔ_le_500]
    have h1 : (1 + Δ) ≤ ((n : ℝ) / m) * (‖invCrit ζ j_star‖ / ‖m₁‖) := by
      calc (1 + Δ) = 1 * (1 + Δ) := (one_mul _).symm
        _ ≤ ((n : ℝ) / m) * (‖invCrit ζ j_star‖ / ‖m₁‖) :=
            mul_le_mul hratio_ge1 hmod (by linarith only [hΔ_gt0]) (by linarith only [hratio_ge1])
    exact mul_le_mul h1 hS_val_lb hbase_nn (by positivity)
  have hquot_lb :
      (1 + Δ) * (1 - (980 / 1000 : ℝ) * Δ - (8 / 1000 : ℝ) * Δ - (4 / 1000 : ℝ) * Δ) -
        (4 / 1000 : ℝ) * Δ ≤
        ‖(n : ℂ) * P.eval (ζ j_star) / ζ j_star‖ := by
    have htri :
        ‖((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) * S_val‖ ≤
          ‖(n : ℂ) * P.eval (ζ j_star) / ζ j_star‖ +
            ‖(n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁))‖ := by
      rw [hquot_id]
      calc ‖((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) * S_val‖
          = ‖(((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) * S_val +
              (n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁))) -
              (n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁))‖ := by
              congr 1; ring
        _ ≤ ‖((n : ℂ) / ((n - 1 : ℕ) : ℂ)) * (invCrit ζ j_star / m₁) * S_val +
              (n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁))‖ +
            ‖(n : ℂ) * invCrit ζ j_star * (P.eval (ζ j_star) - P.eval (starRingEnd ℂ m₁))‖ :=
              norm_sub_le _ _
    linarith only [htri, hmain_term_lb, htail_le]
  have hmargin := step1_wave10_general_margin hΔ_gt0 hΔ_le_500 le_rfl le_rfl le_rfl le_rfl
  have hgt1 : 1 < ‖(n : ℂ) * P.eval (ζ j_star) / ζ j_star‖ := lt_of_lt_of_le hmargin hquot_lb
  unfold dualSmaleMaxPoly
  exact lt_of_lt_of_le hgt1 (l1_le_finMaxOfPos hm_nat
    (fun k : Fin (n - 1) => ‖(n : ℂ) * P.eval (ζ k) / ζ k‖) j_star)

set_option maxHeartbeats 400000 in
/-- **General Discharge of `Lock1EffectiveAnalyticHyp` from `Lock1PotentialAndTailInput`**:
    Reduces `Lock1EffectiveAnalyticHyp` to the non-circular `Lock1PotentialAndTailInput`
    for any `R₀, c_star, Δ_tilde, N_ref` satisfying the fixed-point exponential threshold
    `nLock1ExpWave10 R₀ c_star Δ_tilde N_ref ≤ N_ref` and `2 / (0.999 * c_star) ≤ N_ref ≤ n`. -/
theorem lock1EffectiveAnalyticHyp_of_potential_and_tail
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ} {R₀ c_star Δ_tilde N_ref : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hR₀_pos : 0 < R₀) (hc_pos : 0 < c_star) (hΔ_pos : 0 < Δ_tilde)
    (hΔ_small : R₀ ^ 2 * Δ_tilde ≤ 1 / 500)
    (hNref_antitone : 2 / ((999 / 1000 : ℝ) * c_star) ≤ N_ref)
    (hNref_exp : nLock1ExpWave10 R₀ c_star Δ_tilde N_ref ≤ N_ref)
    (hn_ge_Nref : N_ref ≤ (n : ℝ))
    (hL1 : Lock1PotentialAndTailInput P n hP.hn ζ R₀ c_star Δ_tilde) :
    Lock1EffectiveAnalyticHyp P n hP.hn ζ R₀ (55 / 100)
      (nLock1AlgWave10 R₀ Δ_tilde) (nLock1ExpWave10 R₀ c_star Δ_tilde N_ref) := by
  refine ⟨fun hmean hvar hn_L1 => ?_⟩
  have hm_nat : 1 ≤ n - 1 := by have := hP.hn; omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hnm1_cast : m = (n : ℝ) - 1 := by dsimp only [m]; exact Nat.cast_sub (by have := hP.hn; omega)
  have hmean_le1 : ‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 :=
    norm_meanW_le_one hm_nat (invCrit ζ) hP.invCrit_le_one
  have hR₀_ge : 1 ≤ R₀ := by
    have h1 : 1 / R₀ < 1 := lt_of_lt_of_le hmean hmean_le1
    have h2 := (div_lt_iff₀ hR₀_pos).mp h1
    linarith only [h2]
  have hn_alg : nLock1AlgWave10 R₀ Δ_tilde ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_L1
  have hn_exp : nLock1ExpWave10 R₀ c_star Δ_tilde N_ref ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_L1
  -- Threshold `he₁` from `nLock1AlgWave10` branch 1
  have he₁ : 1 / m ≤ (980 / 1000 : ℝ) * Δ_tilde := by
    have hb1 : 1 / ((98 / 100 : ℝ) * Δ_tilde) + 2 ≤ (n : ℝ) :=
      le_trans (le_max_left _ _) hn_alg
    have h1 : 1 / ((98 / 100 : ℝ) * Δ_tilde) ≤ m := by linarith only [hb1, hnm1_cast]
    have h2 : 1 ≤ m * ((98 / 100 : ℝ) * Δ_tilde) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 98 / 100) hΔ_pos)).mp h1
    have hcomm : m * ((98 / 100 : ℝ) * Δ_tilde) = (980 / 1000 : ℝ) * Δ_tilde * m := by ring
    rw [div_le_iff₀ hm_pos]
    linarith only [h2, hcomm]
  -- Threshold `he₂` from `nLock1AlgWave10` branch 2
  have he₂ :
      ((308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3) / m ^ 2 ≤ (8 / 1000 : ℝ) * Δ_tilde := by
    set num : ℝ := (308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3
    have hnum_nn : 0 ≤ num := by dsimp only [num]; positivity
    have hb2 : Real.sqrt (num / ((8 / 1000 : ℝ) * Δ_tilde)) + 2 ≤ (n : ℝ) :=
      le_trans (le_max_right _ _) hn_alg
    have hsqrt_le : Real.sqrt (num / ((8 / 1000 : ℝ) * Δ_tilde)) ≤ m := by
      linarith only [hb2, hnm1_cast]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (div_nonneg hnum_nn (by positivity))] at hsq
    have hmul := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8 / 1000) hΔ_pos)).mp hsq
    have hcomm : m ^ 2 * ((8 / 1000 : ℝ) * Δ_tilde) = (8 / 1000 : ℝ) * Δ_tilde * m ^ 2 := by ring
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    linarith only [hmul, hcomm]
  -- Threshold `he₃` from `nLock1ExpWave10` branch 1
  have he₃ : (305 / 100 : ℝ) * Real.exp (-(m / (200 * R₀ ^ 2))) ≤ (4 / 1000 : ℝ) * Δ_tilde := by
    have hb1 : 200 * R₀ ^ 2 * Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_tilde)) + 2 ≤ (n : ℝ) :=
      le_trans (le_max_left _ _) hn_exp
    have hlog_le : Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_tilde)) ≤ m / (200 * R₀ ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 200 * R₀ ^ 2), mul_comm]
      linarith only [hb1, hnm1_cast]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity : 0 < (305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_tilde))] at hexp
    have h1 : (305 / 100 : ℝ) ≤ ((4 / 1000 : ℝ) * Δ_tilde) * Real.exp (m / (200 * R₀ ^ 2)) := by
      have h := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4 / 1000) hΔ_pos)).mp hexp
      rw [mul_comm] at h
      exact h
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(m / (200 * R₀ ^ 2)))))
    have hcancel :
        ((4 / 1000 : ℝ) * Δ_tilde) * Real.exp (m / (200 * R₀ ^ 2)) *
          Real.exp (-(m / (200 * R₀ ^ 2))) = (4 / 1000 : ℝ) * Δ_tilde := by
      rw [mul_assoc, ← Real.exp_add]; simp [Real.exp_zero]
    linarith only [hmul, hcancel]
  -- Threshold `he₄` from `nLock1ExpWave10` branch 2 at `N_ref` + `quad_exp_tail_antitone`
  have he₄ :
      (65 / 10 : ℝ) * R₀ * (n : ℝ) ^ 2 *
        Real.exp (-((999 / 1000 : ℝ) * c_star * ((n : ℝ) - 1))) ≤
        (4 / 1000 : ℝ) * Δ_tilde := by
    set α : ℝ := (999 / 1000 : ℝ) * c_star
    have hα_pos : 0 < α := mul_pos (by norm_num) hc_pos
    have hNref_pos : 0 < N_ref :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 2) hα_pos) hNref_antitone
    set A : ℝ := (65 / 10 : ℝ) * R₀ * N_ref ^ 2
    set B : ℝ := (4 / 1000 : ℝ) * Δ_tilde
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hb2 : (1 / α) * Real.log (A / B) + 2 ≤ N_ref :=
      le_trans (le_max_right _ _) hNref_exp
    have hlog_le : Real.log (A / B) ≤ α * (N_ref - 1) := by
      have h1 : Real.log (A / B) / α ≤ N_ref - 2 := by
        have heq : (1 / α) * Real.log (A / B) = Real.log (A / B) / α := by ring
        linarith only [hb2, heq]
      have h2 : Real.log (A / B) ≤ (N_ref - 2) * α := (div_le_iff₀ hα_pos).mp h1
      have h3 : (N_ref - 2) * α ≤ α * (N_ref - 1) := by nlinarith only [hα_pos]
      linarith only [h2, h3]
    have hbase : A * Real.exp (-(α * (N_ref - 1))) ≤ B := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos hA_pos hB_pos)] at hexp
      have hA_le : A ≤ B * Real.exp (α * (N_ref - 1)) := by
        have h := (div_le_iff₀ hB_pos).mp hexp
        rw [mul_comm] at h
        exact h
      have hmul := mul_le_mul_of_nonneg_right hA_le (le_of_lt (Real.exp_pos (-(α * (N_ref - 1)))))
      have hcancel :
          B * Real.exp (α * (N_ref - 1)) * Real.exp (-(α * (N_ref - 1))) = B := by
        rw [mul_assoc, ← Real.exp_add]; simp [Real.exp_zero]
      linarith only [hmul, hcancel]
    have hant := quad_exp_tail_antitone hα_pos hNref_antitone hn_ge_Nref
    have hshift :
        (n : ℝ) ^ 2 * Real.exp (-(α * ((n : ℝ) - 1))) ≤
          N_ref ^ 2 * Real.exp (-(α * (N_ref - 1))) := by
      have hmul := mul_le_mul_of_nonneg_right hant (le_of_lt (Real.exp_pos α))
      have hl : (n : ℝ) ^ 2 * Real.exp (-α * (n : ℝ)) * Real.exp α =
          (n : ℝ) ^ 2 * Real.exp (-(α * ((n : ℝ) - 1))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hr : N_ref ^ 2 * Real.exp (-α * N_ref) * Real.exp α =
          N_ref ^ 2 * Real.exp (-(α * (N_ref - 1))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith only [hmul, hl, hr]
    have hscaled := mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ (65 / 10 : ℝ) * R₀)
    have hlhs : (65 / 10 : ℝ) * R₀ * ((n : ℝ) ^ 2 * Real.exp (-(α * ((n : ℝ) - 1)))) =
        (65 / 10 : ℝ) * R₀ * (n : ℝ) ^ 2 * Real.exp (-(α * ((n : ℝ) - 1))) := by ring
    have hrhs : (65 / 10 : ℝ) * R₀ * (N_ref ^ 2 * Real.exp (-(α * (N_ref - 1)))) =
        A * Real.exp (-(α * (N_ref - 1))) := by dsimp only [A]; ring
    dsimp only [α, B] at hscaled hlhs hrhs hbase
    linarith only [hscaled, hlhs, hrhs, hbase]
  exact lock1_exceeds_one_of_potential_and_tail_poly hP hR₀_ge hΔ_pos hΔ_small
    hmean hvar hL1 he₁ he₂ he₃ he₄

/-- **Concrete `(1 / 2, 1 / 2)` Discharge of `Lock1EffectiveAnalyticHyp` at `n ≥ 78500000000`**:
    Reduces `Lock1EffectiveAnalyticHyp` at `(δ, η) = (1 / 2, 1 / 2)` and `n ≥ 78500000000`
    to the non-circular `Lock1PotentialAndTailInput`. -/
theorem lock1EffectiveAnalyticHyp_of_potential_and_tail_half_half
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hn_ge : (78500000000 : ℝ) ≤ (n : ℝ))
    (hL1 : Lock1PotentialAndTailInput P n hP.hn ζ
      (r0Wave9 (1 / 2) (1 / 2)) cStarWave10HalfHalf deltaLoWave10HalfHalf) :
    Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 (1 / 2) (1 / 2)) (55 / 100)
      (nLock1AlgWave10 (r0Wave9 (1 / 2) (1 / 2)) deltaLoWave10HalfHalf)
      (nLock1ExpWave10 (r0Wave9 (1 / 2) (1 / 2)) cStarWave10HalfHalf
        deltaLoWave10HalfHalf 78500000000) := by
  refine ⟨fun hmean hvar _ => ?_⟩
  set R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
  have hR₀_eq : R₀ = 32032 / 1000 := r0_wave9_eval_half_half.1
  have hR₀_ge : 1 ≤ R₀ := by rw [hR₀_eq]; norm_num
  have hΔ_pos : 0 < deltaLoWave10HalfHalf := by unfold deltaLoWave10HalfHalf; norm_num
  have hΔ_small : R₀ ^ 2 * deltaLoWave10HalfHalf ≤ 1 / 500 := by
    rw [hR₀_eq]; unfold deltaLoWave10HalfHalf; norm_num
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hnm1_cast : m = (n : ℝ) - 1 := by dsimp only [m]; exact Nat.cast_sub (by have := hP.hn; omega)
  have hm_ge : (78499999999 : ℝ) ≤ m := by linarith only [hn_ge, hnm1_cast]
  have hm_pos : 0 < m := by linarith only [hm_ge]
  have he₁ : 1 / m ≤ (980 / 1000 : ℝ) * deltaLoWave10HalfHalf := by
    rw [div_le_iff₀ hm_pos]
    have hnum : (1 : ℝ) ≤ (980 / 1000 : ℝ) * deltaLoWave10HalfHalf * 78499999999 := by
      unfold deltaLoWave10HalfHalf; norm_num
    have hmono := mul_le_mul_of_nonneg_left hm_ge
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 980 / 1000) (le_of_lt hΔ_pos))
    linarith only [hnum, hmono]
  have he₂ :
      ((308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3) / m ^ 2 ≤
        (8 / 1000 : ℝ) * deltaLoWave10HalfHalf := by
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    have hm2_ge : (78499999999 : ℝ) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hm_ge 2
    have hnum :
        (308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3 ≤
          (8 / 1000 : ℝ) * deltaLoWave10HalfHalf * (78499999999 : ℝ) ^ 2 := by
      rw [hR₀_eq]; unfold deltaLoWave10HalfHalf; norm_num
    have hmono := mul_le_mul_of_nonneg_left hm2_ge
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 1000) (le_of_lt hΔ_pos))
    linarith only [hnum, hmono]
  have he₃ :
      (305 / 100 : ℝ) * Real.exp (-(m / (200 * R₀ ^ 2))) ≤
        (4 / 1000 : ℝ) * deltaLoWave10HalfHalf := by
    have hb1 :
        200 * R₀ ^ 2 * Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * deltaLoWave10HalfHalf)) + 2 <
          78500000000 :=
      lt_of_le_of_lt (le_max_left _ _) nLock1ExpWave10_half_half_lt_7_85e10.1
    have hlog_le :
        Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * deltaLoWave10HalfHalf)) ≤
          m / (200 * R₀ ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 200 * R₀ ^ 2), mul_comm]
      linarith only [hb1, hn_ge, hnm1_cast]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity : 0 < (305 / 100 : ℝ) / ((4 / 1000 : ℝ) * deltaLoWave10HalfHalf))] at hexp
    have h1 : (305 / 100 : ℝ) ≤
        ((4 / 1000 : ℝ) * deltaLoWave10HalfHalf) * Real.exp (m / (200 * R₀ ^ 2)) := by
      have h := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4 / 1000) hΔ_pos)).mp hexp
      rw [mul_comm] at h
      exact h
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(m / (200 * R₀ ^ 2)))))
    have hcancel :
        ((4 / 1000 : ℝ) * deltaLoWave10HalfHalf) * Real.exp (m / (200 * R₀ ^ 2)) *
          Real.exp (-(m / (200 * R₀ ^ 2))) = (4 / 1000 : ℝ) * deltaLoWave10HalfHalf := by
      rw [mul_assoc, ← Real.exp_add]; simp [Real.exp_zero]
    linarith only [hmul, hcancel]
  have he₄ :
      (65 / 10 : ℝ) * R₀ * (n : ℝ) ^ 2 *
        Real.exp (-((999 / 1000 : ℝ) * cStarWave10HalfHalf * ((n : ℝ) - 1))) ≤
        (4 / 1000 : ℝ) * deltaLoWave10HalfHalf :=
    le_of_lt (lock1_outer_tail_lt_half_half hn_ge)
  exact lock1_exceeds_one_of_potential_and_tail_poly hP hR₀_ge hΔ_pos hΔ_small
    hmean hvar hL1 he₁ he₂ he₃ he₄

/-- **Non-Circular Effective Main Theorem 1 at `(δ, η) = (1 / 2, 1 / 2)` and `n ≥ 78500000000`**:
    For any normalized non-extremal Dual Smale polynomial `P : Polynomial ℂ` with
    `(1 / 2) * (n - 1) ≤ #{k : 1 / 2 ≤ ‖(ζ k)⁻¹‖}` and `78500000000 ≤ n`:
      - Lock 2 (`V ≤ 55 / 100`) is proved unconditionally inside Lean 4 (Module 28);
      - Lock 3 (`‖meanW‖ ≤ 1 / r0Wave9 (1/2) (1/2)`) uses `Lock3RoucheAnalyticInput`;
      - Lock 1 (`1 / r0Wave9 (1/2) (1/2) < ‖meanW‖`, `55 / 100 < V`) uses the non-circular
        `Lock1PotentialAndTailInput` (with Step 1 second-order Laplace asymptotic and
        outer-tail monotonicity proved unconditionally in this module). -/
theorem main_theorem_1_noncircular_half_half_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hη : (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : (78500000000 : ℝ) ≤ (n : ℝ))
    (hL3 : Lock3RoucheAnalyticInput P n hP.hn ζ (1 / 2) (1 / 2) K)
    (hL1 : Lock1PotentialAndTailInput P n hP.hn ζ
      (r0Wave9 (1 / 2) (1 / 2)) cStarWave10HalfHalf deltaLoWave10HalfHalf) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  main_theorem_1_half_half_unconditional_lock2_poly hP hnonext hη hn_ge hL3
    (lock1EffectiveAnalyticHyp_of_potential_and_tail_half_half hP hn_ge hL1)

/-- **Non-Circular Effective Main Theorem 1 with Lemniscate Lock 3 and Unconditional Lock 2**:
    For any normalized non-extremal Dual Smale polynomial `P : Polynomial ℂ` with
    `η * (n - 1) ≤ #{k : δ ≤ ‖(ζ k)⁻¹‖}` and `n` above the combined effective threshold:
      - Lock 2 (`V ≤ 55 / 100`) is proved unconditionally inside Lean 4 (Module 28);
      - Lock 3 (`‖meanW‖ ≤ 1 / r0Main4 δ η`) uses `LemniscateConnectedAndCapacity`
        (with the Principal Univalence Lower Bound proved unconditionally in Module 27);
      - Lock 1 (`1 / r0Main4 δ η < ‖meanW‖`, `55 / 100 < V`) uses `Lock1PotentialAndTailInput`
        (with Step 1 second-order Laplace asymptotic and outer-tail monotonicity proved
        unconditionally in this module). -/
theorem main_theorem_1_noncircular_lemniscate_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ η c_star Δ_tilde N_ref : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hc_pos : 0 < c_star) (hΔ_pos : 0 < Δ_tilde)
    (hΔ_small : r0Main4 δ η ^ 2 * Δ_tilde ≤ 1 / 500)
    (hNref_antitone : 2 / ((999 / 1000 : ℝ) * c_star) ≤ N_ref)
    (hNref_exp : nLock1ExpWave10 (r0Main4 δ η) c_star Δ_tilde N_ref ≤ N_ref)
    (hn_ge :
      max (nLock3Main4 δ η)
        (max (nLock2Wave10 (r0Main4 δ η))
          (max (nLock1AlgWave10 (r0Main4 δ η) Δ_tilde) N_ref)) ≤ (n : ℝ))
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hL1 : Lock1PotentialAndTailInput P n hP.hn ζ (r0Main4 δ η) c_star Δ_tilde) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  have hR₀_pos : 0 < r0Main4 δ η := by
    unfold r0Main4
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (1 / η) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hn_L3 : nLock3Main4 δ η ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn_rest1 : max (nLock2Wave10 (r0Main4 δ η))
      (max (nLock1AlgWave10 (r0Main4 δ η) Δ_tilde) N_ref) ≤ (n : ℝ) :=
    le_trans (le_max_right _ _) hn_ge
  have hn_L2 : nLock2Wave10 (r0Main4 δ η) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_rest1
  have hn_rest2 : max (nLock1AlgWave10 (r0Main4 δ η) Δ_tilde) N_ref ≤ (n : ℝ) :=
    le_trans (le_max_right _ _) hn_rest1
  have hn_alg : nLock1AlgWave10 (r0Main4 δ η) Δ_tilde ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_rest2
  have hn_ge_Nref : N_ref ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_rest2
  have hn_ge' :
      max (nLock3Main4 δ η)
        (max (nLock2Wave10 (r0Main4 δ η))
          (max (nLock1AlgWave10 (r0Main4 δ η) Δ_tilde)
            (nLock1ExpWave10 (r0Main4 δ η) c_star Δ_tilde N_ref))) ≤ (n : ℝ) :=
    max_le hn_L3 (max_le hn_L2 (max_le hn_alg (le_trans hNref_exp hn_ge_Nref)))
  exact main_theorem_1_from_lemniscate_and_unconditional_lock2_poly hP hnonext hδ_pos hη_pos
    hK hη hn_ge' hLem
    (lock1EffectiveAnalyticHyp_of_potential_and_tail hP hR₀_pos hc_pos hΔ_pos hΔ_small
      hNref_antitone hNref_exp hn_ge_Nref hL1)

end DualSmaleAsymptotic
