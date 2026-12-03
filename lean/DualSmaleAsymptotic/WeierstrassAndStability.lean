/-
  DualSmaleAsymptotic/WeierstrassAndStability.lean

  Core analytic stability inequalities for Section 4 (Lock 2) of the Asymptotic Dual Smale
  Mean Value Conjecture:
    1. Exact Weierstrass Canonical-Factor Inequality for all `z : ℂ`:
         `‖(1 + z) * Complex.exp (-z) - 1‖ ≤ (1 / 2) * Real.exp ‖z‖ * ‖z‖ ^ 2`,
       together with the elementary product-to-exponential bound and the centered
       Weierstrass product bound (eq. (10)).
    2. Exact AM–GM Tail Decay Identity & Bound (Theorem 4.2):
         `‖∏ k, (1 - t * w k)‖ ^ (2 / (n - 1)) ≤ 1 - 2 * t * (meanW (n - 1) w).re + t ^ 2 * moment2 (n - 1) w ≤ 1 - 2 * δ * t`
       whenever `w2Sq (n - 1) w 1 ≤ 1 - 2 * δ` and `t ∈ [0, 1]`.
    3. Exact Overlap Identities for Corollary 4.4 (Uniform Punctured-Disk Dirac Exclusion):
         `‖1 - z‖ ^ 2 - (1 - (1 / 2) * ‖z‖ ^ 2) = (3 / 2) * (‖z - 2 / 3‖ ^ 2 - 4 / 9)`,
         `(1 / z).re < 3 / 4 ↔ 2 / 3 < ‖z - 2 / 3‖`,
         `‖w - 1‖ ^ 2 ≤ ‖1 - z‖ ^ 2 + 6 * ‖w - z‖` for `‖w‖ ≤ 1, ‖z‖ ≤ 1`,
       and the aggregated `W_2`–`W_1` overlap band inequality.
-/

import DualSmaleAsymptotic.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Elementary Product-to-Exponential & Weierstrass Canonical-Factor Bounds -/

/-- Elementary product perturbation bound:
    `‖∏ k ∈ s, (1 + a k) - 1‖ ≤ ∏ k ∈ s, (1 + ‖a k‖) - 1`. -/
theorem norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ k ∈ s, (1 + a k)) - 1‖ ≤ (∏ k ∈ s, (1 + ‖a k‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    set P : ℂ := ∏ k ∈ t, (1 + a k)
    set Q : ℝ := ∏ k ∈ t, (1 + ‖a k‖)
    have hsplit : (1 + a x) * P - 1 = (1 + a x) * (P - 1) + a x := by ring
    have h1a : ‖1 + a x‖ ≤ 1 + ‖a x‖ := by
      calc ‖1 + a x‖ ≤ ‖(1 : ℂ)‖ + ‖a x‖ := norm_add_le _ _
        _ = 1 + ‖a x‖ := by rw [norm_one]
    have h1a_nn : 0 ≤ 1 + ‖a x‖ := by linarith [norm_nonneg (a x)]
    calc ‖(1 + a x) * P - 1‖
        = ‖(1 + a x) * (P - 1) + a x‖ := by rw [hsplit]
      _ ≤ ‖(1 + a x) * (P - 1)‖ + ‖a x‖ := norm_add_le _ _
      _ = ‖1 + a x‖ * ‖P - 1‖ + ‖a x‖ := by rw [norm_mul]
      _ ≤ (1 + ‖a x‖) * ‖P - 1‖ + ‖a x‖ := by
          linarith [mul_le_mul_of_nonneg_right h1a (norm_nonneg (P - 1))]
      _ ≤ (1 + ‖a x‖) * (Q - 1) + ‖a x‖ := by
          linarith [mul_le_mul_of_nonneg_left ih h1a_nn]
      _ = (1 + ‖a x‖) * Q - 1 := by ring

/-- Elementary exponential upper bound for finite products `∏ (1 + r k) ≤ exp (∑ r k)`
    when `r k ≥ 0`. -/
theorem prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ k ∈ s, 0 ≤ r k) :
    ∏ k ∈ s, (1 + r k) ≤ Real.exp (∑ k ∈ s, r k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have hra : 0 ≤ r a := hr a (Finset.mem_insert_self a s)
    have h1a : 1 + r a ≤ Real.exp (r a) := by linarith [Real.add_one_le_exp (r a)]
    have hps : 0 ≤ ∏ k ∈ s, (1 + r k) :=
      Finset.prod_nonneg (fun k hk => by linarith [hr k (Finset.mem_insert_of_mem hk)])
    have hih := ih (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    exact mul_le_mul h1a hih hps (le_of_lt (Real.exp_pos (r a)))

/-- Combined product-to-exponential perturbation bound:
    `‖∏ k ∈ s, (1 + a k) - 1‖ ≤ Real.exp (∑ k ∈ s, ‖a k‖) - 1`. -/
theorem norm_prod_one_add_sub_one_le_exp {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ k ∈ s, (1 + a k)) - 1‖ ≤ Real.exp (∑ k ∈ s, ‖a k‖) - 1 := by
  have h1 := norm_prod_one_add_sub_one_le s a
  have h2 := prod_one_add_le_exp_sum s (fun k => ‖a k‖) (fun k _ => norm_nonneg (a k))
  linarith

/-- **Exact Weierstrass Canonical-Factor Inequality**:
    For every `z : ℂ`,
      `‖(1 + z) * Complex.exp (-z) - 1‖ ≤ (1 / 2) * Real.exp ‖z‖ * ‖z‖ ^ 2`. -/
theorem weierstrass_canonical_factor_bound (z : ℂ) :
    ‖(1 + z) * Complex.exp (-z) - 1‖ ≤ (1 / 2 : ℝ) * Real.exp ‖z‖ * ‖z‖ ^ 2 := by
  set w : ℂ := (1 + z) * Complex.exp (-z) - 1
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set a : ℝ := w.re / ‖w‖
    set b : ℝ := w.im / ‖w‖
    set x : ℝ := z.re
    set y : ℝ := z.im
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hz_sq : x ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by
      dsimp only [x, y]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : a * w.re + b * w.im = ‖w‖ := by
      dsimp only [a, b]; field_simp [hr_ne]; exact hw_sq
    -- Real and imaginary parts of `t ↦ (1 + t * z) * exp (-t * z)`:
    let u : ℝ → ℝ := fun t =>
      Real.exp (t * (-x)) * ((1 + t * x) * Real.cos (t * y) + (t * y) * Real.sin (t * y))
    let v : ℝ → ℝ := fun t =>
      Real.exp (t * (-x)) * ((t * y) * Real.cos (t * y) - (1 + t * x) * Real.sin (t * y))
    let u' : ℝ → ℝ := fun t =>
      -t * Real.exp (t * (-x)) * ((x ^ 2 - y ^ 2) * Real.cos (t * y) + 2 * x * y * Real.sin (t * y))
    let v' : ℝ → ℝ := fun t =>
      -t * Real.exp (t * (-x)) * (2 * x * y * Real.cos (t * y) - (x ^ 2 - y ^ 2) * Real.sin (t * y))
    have hu0 : u 0 = 1 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v]
    have hu1 : u 1 = w.re + 1 := by
      dsimp only [u, w, x, y]
      simp only [one_mul, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.one_im, zero_add,
        Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im,
        Real.cos_neg, Real.sin_neg]
      ring
    have hv1 : v 1 = w.im := by
      dsimp only [v, w, x, y]
      simp only [one_mul, Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.one_re, zero_add, sub_zero,
        Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im,
        Real.cos_neg, Real.sin_neg]
      ring
    have hu : ∀ t : ℝ, HasDerivAt u (u' t) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Real.exp (s * (-x))) (Real.exp (t * (-x)) * (-x)) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const (-x)).exp
      have h1x : HasDerivAt (fun s : ℝ => 1 + s * x) x t :=
        (((hasDerivAt_id' t).mul_const x).const_add (1 : ℝ)).congr_deriv (one_mul x)
      have hy : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (s * y)) (-Real.sin (t * y) * y) t := hy.cos
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * y)) (Real.cos (t * y) * y) t := hy.sin
      refine (he.mul ((h1x.mul hcos).add (hy.mul hsin))).congr_deriv ?_
      simp only [u', Pi.add_apply, Pi.mul_apply]; ring
    have hv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Real.exp (s * (-x))) (Real.exp (t * (-x)) * (-x)) t := by
        simpa [one_mul] using ((hasDerivAt_id' t).mul_const (-x)).exp
      have h1x : HasDerivAt (fun s : ℝ => 1 + s * x) x t :=
        (((hasDerivAt_id' t).mul_const x).const_add (1 : ℝ)).congr_deriv (one_mul x)
      have hy : HasDerivAt (fun s : ℝ => s * y) y t := by
        simpa [one_mul] using (hasDerivAt_id' t).mul_const y
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (s * y)) (-Real.sin (t * y) * y) t := hy.cos
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * y)) (Real.cos (t * y) * y) t := hy.sin
      refine (he.mul ((hy.mul hcos).sub (h1x.mul hsin))).congr_deriv ?_
      simp only [v', Pi.sub_apply, Pi.mul_apply]; ring
    let ψ : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * Real.exp ‖z‖ * ‖z‖ ^ 2 * t ^ 2 - (a * u t + b * v t)
    let ψ' : ℝ → ℝ := fun t =>
      Real.exp ‖z‖ * ‖z‖ ^ 2 * t - (a * u' t + b * v' t)
    have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := by
      intro t
      have hquad : HasDerivAt
          (fun s : ℝ => (1 / 2 : ℝ) * Real.exp ‖z‖ * ‖z‖ ^ 2 * s ^ 2)
          (Real.exp ‖z‖ * ‖z‖ ^ 2 * t) t := by
        refine (((hasDerivAt_id' t).pow 2).const_mul ((1 / 2 : ℝ) * Real.exp ‖z‖ * ‖z‖ ^ 2)).congr_deriv ?_
        simp; ring
      have hφ : HasDerivAt (fun s : ℝ => a * u s + b * v s) (a * u' t + b * v' t) t :=
        ((hu t).const_mul a).add ((hv t).const_mul b)
      exact hquad.sub hφ
    have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
      intro t ht
      have hcs_trig : Real.cos (t * y) ^ 2 + Real.sin (t * y) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (t * y)
      have huv'_sq : (u' t) ^ 2 + (v' t) ^ 2 = (t * Real.exp (t * (-x)) * ‖z‖ ^ 2) ^ 2 := by
        dsimp only [u', v']
        have h1 : ((x ^ 2 - y ^ 2) * Real.cos (t * y) + 2 * x * y * Real.sin (t * y)) ^ 2 +
            (2 * x * y * Real.cos (t * y) - (x ^ 2 - y ^ 2) * Real.sin (t * y)) ^ 2 =
            (x ^ 2 + y ^ 2) ^ 2 * (Real.cos (t * y) ^ 2 + Real.sin (t * y) ^ 2) := by ring
        rw [hcs_trig, mul_one, hz_sq] at h1
        linear_combination (t * Real.exp (t * (-x))) ^ 2 * h1
      have hdot_le : a * u' t + b * v' t ≤ t * Real.exp (t * (-x)) * ‖z‖ ^ 2 := by
        have hsq : (a * u' t + b * v' t) ^ 2 ≤ (t * Real.exp (t * (-x)) * ‖z‖ ^ 2) ^ 2 := by
          have hid : (a * u' t + b * v' t) ^ 2 + (a * v' t - b * u' t) ^ 2 =
              (a ^ 2 + b ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, huv'_sq] at hid
          linarith [sq_nonneg (a * v' t - b * u' t)]
        have hrhs_nn : 0 ≤ t * Real.exp (t * (-x)) * ‖z‖ ^ 2 :=
          mul_nonneg (mul_nonneg ht.1 (le_of_lt (Real.exp_pos _))) (sq_nonneg _)
        exact le_of_sq_le_sq hsq hrhs_nn
      have hnegx : -x ≤ ‖z‖ := by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm z)).1
        dsimp only [x]; linarith
      have hexp_le : Real.exp (t * (-x)) ≤ Real.exp ‖z‖ := by
        apply Real.exp_le_exp.mpr
        calc t * (-x) ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left hnegx ht.1
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
          _ = ‖z‖ := one_mul _
      have hbound : t * Real.exp (t * (-x)) * ‖z‖ ^ 2 ≤ Real.exp ‖z‖ * ‖z‖ ^ 2 * t := by
        calc t * Real.exp (t * (-x)) * ‖z‖ ^ 2
            ≤ t * Real.exp ‖z‖ * ‖z‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le ht.1) (sq_nonneg _)
          _ = Real.exp ‖z‖ * ‖z‖ ^ 2 * t := by ring
      exact sub_nonneg.mpr (le_trans hdot_le hbound)
    have hcont : Continuous ψ' := by dsimp only [ψ', u', v']; fun_prop
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = ψ 1 - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ t) (hcont.intervalIntegrable 0 1)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ψ' t :=
      intervalIntegral.integral_nonneg (by norm_num) hψ'_nn
    have hdiff : ψ 1 - ψ 0 = (1 / 2 : ℝ) * Real.exp ‖z‖ * ‖z‖ ^ 2 - ‖w‖ := by
      dsimp only [ψ]
      rw [hu0, hv0, hu1, hv1]
      linear_combination -hab_dot
    linarith

/-- **Centered Weierstrass Product Bound** (eq. (10)):
    If `∑ k, z k = 0` and `∀ k, ‖z k‖ ≤ B`, then
      `‖∏ k, (1 + z k) - 1‖ ≤ Real.exp ((1 / 2) * Real.exp B * ∑ k, ‖z k‖ ^ 2) - 1`. -/
theorem weierstrass_centered_prod_bound {m : ℕ} (z : Fin m → ℂ)
    (hsum : ∑ k : Fin m, z k = 0) {B : ℝ} (hB : ∀ k : Fin m, ‖z k‖ ≤ B) :
    ‖(∏ k : Fin m, (1 + z k)) - 1‖ ≤
      Real.exp ((1 / 2 : ℝ) * Real.exp B * ∑ k : Fin m, ‖z k‖ ^ 2) - 1 := by
  have hexp_one : ∏ k : Fin m, Complex.exp (-z k) = 1 := by
    rw [← Complex.exp_sum, Finset.sum_neg_distrib, hsum, neg_zero, Complex.exp_zero]
  have hprod_eq : ∏ k : Fin m, (1 + z k) = ∏ k : Fin m, (1 + ((1 + z k) * Complex.exp (-z k) - 1)) := by
    calc ∏ k : Fin m, (1 + z k)
        = (∏ k : Fin m, (1 + z k)) * ∏ k : Fin m, Complex.exp (-z k) := by rw [hexp_one, mul_one]
      _ = ∏ k : Fin m, ((1 + z k) * Complex.exp (-z k)) := by rw [Finset.prod_mul_distrib]
      _ = ∏ k : Fin m, (1 + ((1 + z k) * Complex.exp (-z k) - 1)) := by
          apply Finset.prod_congr rfl; intro k _; ring
  rw [hprod_eq]
  have h1 := norm_prod_one_add_sub_one_le_exp Finset.univ
    (fun k : Fin m => (1 + z k) * Complex.exp (-z k) - 1)
  have hsum_le :
      ∑ k : Fin m, ‖(1 + z k) * Complex.exp (-z k) - 1‖ ≤
        (1 / 2 : ℝ) * Real.exp B * ∑ k : Fin m, ‖z k‖ ^ 2 := by
    calc ∑ k : Fin m, ‖(1 + z k) * Complex.exp (-z k) - 1‖
        ≤ ∑ k : Fin m, (1 / 2 : ℝ) * Real.exp ‖z k‖ * ‖z k‖ ^ 2 :=
          Finset.sum_le_sum (fun k _ => weierstrass_canonical_factor_bound (z k))
      _ ≤ ∑ k : Fin m, (1 / 2 : ℝ) * Real.exp B * ‖z k‖ ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hexp : Real.exp ‖z k‖ ≤ Real.exp B := Real.exp_le_exp.mpr (hB k)
          have hsq_nn : 0 ≤ ‖z k‖ ^ 2 := sq_nonneg _
          nlinarith
      _ = (1 / 2 : ℝ) * Real.exp B * ∑ k : Fin m, ‖z k‖ ^ 2 := by rw [← Finset.mul_sum]
  have hexp_mono := Real.exp_le_exp.mpr hsum_le
  linarith

/-! ### Part 2: Exact AM–GM Tail Decay Identity & Bound -/

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx_nn : 0 ≤ f x := hf x (Finset.mem_insert_self x t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Real.mul_rpow hx_nn ht_nn, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Exact AM–GM Tail Decay Inequality** (general `m ≥ 1`):
    `‖∏ k, (1 - t * w k)‖ ^ (2 / m) ≤ 1 - 2 * t * Re(meanW m w) + t ^ 2 * moment2 m w`. -/
theorem amgm_tail_decay_avg {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) (t : ℝ) :
    ‖∏ k : Fin m, (1 - (t : ℂ) * w k)‖ ^ ((2 : ℝ) / (m : ℝ)) ≤
      1 - 2 * t * (meanW m w).re + t ^ 2 * moment2 m w := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  set wt : Fin m → ℝ := fun _ => (1 : ℝ) / (m : ℝ)
  have hwt_nn : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ wt k := fun _ _ => by
    dsimp only [wt]; positivity
  have hwt_sum : ∑ k : Fin m, wt k = 1 := by
    dsimp only [wt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have hamgm : ∏ k : Fin m, (‖1 - (t : ℂ) * w k‖ ^ 2) ^ (wt k) ≤
      ∑ k : Fin m, wt k * (‖1 - (t : ℂ) * w k‖ ^ 2) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ wt
      (fun k => ‖1 - (t : ℂ) * w k‖ ^ 2) hwt_nn hwt_sum (fun _ _ => sq_nonneg _)
  have hlhs : ∏ k : Fin m, (‖1 - (t : ℂ) * w k‖ ^ 2) ^ (wt k) =
      ‖∏ k : Fin m, (1 - (t : ℂ) * w k)‖ ^ ((2 : ℝ) / (m : ℝ)) := by
    rw [norm_prod, prod_rpow_of_nonneg Finset.univ (fun k => ‖1 - (t : ℂ) * w k‖)
      (fun _ _ => norm_nonneg _)]
    apply Finset.prod_congr rfl; intro k _
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    dsimp only [wt]
    congr 1; ring
  have hterm : ∀ k : Fin m, ‖1 - (t : ℂ) * w k‖ ^ 2 = 1 - 2 * t * (w k).re + t ^ 2 * ‖w k‖ ^ 2 := by
    intro k
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hrhs : ∑ k : Fin m, wt k * (‖1 - (t : ℂ) * w k‖ ^ 2) =
      1 - 2 * t * (meanW m w).re + t ^ 2 * moment2 m w := by
    dsimp only [wt]
    rw [← Finset.mul_sum]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [meanW_re]
    unfold moment2
    field_simp [hm_ne]
  rw [hlhs, hrhs] at hamgm
  exact hamgm

/-- Exact algebraic decomposition of the AM–GM quadratic in terms of `w2Sq m w 1`:
    `1 - 2 * t * Re(meanW m w) + t ^ 2 * moment2 m w = 1 - t * (1 - w2Sq m w 1) - t * (1 - t) * moment2 m w`. -/
theorem amgm_quadratic_eq_w2Sq {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) (t : ℝ) :
    1 - 2 * t * (meanW m w).re + t ^ 2 * moment2 m w =
      1 - t * (1 - w2Sq m w 1) - t * (1 - t) * moment2 m w := by
  rw [w2Sq_one_eq hm w]
  ring

/-- **Exact AM–GM Tail Decay Bound under `W_2(μ_n, δ_1)^2 ≤ 1 - 2 * δ`** (Theorem 4.2):
    For `n ≥ 2`, `0 ≤ t ≤ 1`, and `w2Sq (n - 1) w 1 ≤ 1 - 2 * δ`:
      `‖∏ k, (1 - t * w k)‖ ^ (2 / (n - 1)) ≤ 1 - 2 * t * Re(meanW) + t ^ 2 * M_2 ≤ 1 - 2 * δ * t`. -/
theorem amgm_tail_decay_of_w2Sq_le {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw2 : w2Sq (n - 1) w 1 ≤ 1 - 2 * δ) :
    ‖∏ k : Fin (n - 1), (1 - (t : ℂ) * w k)‖ ^ ((2 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
      1 - 2 * t * (meanW (n - 1) w).re + t ^ 2 * moment2 (n - 1) w ∧
    1 - 2 * t * (meanW (n - 1) w).re + t ^ 2 * moment2 (n - 1) w ≤ 1 - 2 * δ * t := by
  have hm : 1 ≤ n - 1 := by omega
  refine ⟨amgm_tail_decay_avg hm w t, ?_⟩
  rw [amgm_quadratic_eq_w2Sq hm w t]
  have hm2_nn : 0 ≤ moment2 (n - 1) w := moment2_nonneg (n - 1) w
  have h1mt : 0 ≤ 1 - t := by linarith
  have hquad_nn : 0 ≤ t * (1 - t) * moment2 (n - 1) w := by positivity
  nlinarith

/-! ### Part 3: Exact Overlap Identities for Corollary 4.4 -/

/-- **Exact Lens-Overlap Algebraic Identity** (Corollary 4.4):
    `‖1 - z‖ ^ 2 - (1 - (1 / 2) * ‖z‖ ^ 2) = (3 / 2) * (‖z - 2 / 3‖ ^ 2 - 4 / 9)`. -/
theorem overlap_lens_identity (z : ℂ) :
    ‖1 - z‖ ^ 2 - (1 - (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      (3 / 2 : ℝ) * (‖z - (2 / 3 : ℂ)‖ ^ 2 - 4 / 9) := by
  have h23 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [h23]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

/-- Inside the closed disk `‖z - 2 / 3‖ ≤ 2 / 3`, we have `‖1 - z‖ ^ 2 ≤ 1 - (1 / 2) * ‖z‖ ^ 2`. -/
theorem overlap_lens_le_of_disk {z : ℂ} (hz : ‖z - (2 / 3 : ℂ)‖ ≤ 2 / 3) :
    ‖1 - z‖ ^ 2 ≤ 1 - (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  have hid := overlap_lens_identity z
  have hsq : ‖z - (2 / 3 : ℂ)‖ ^ 2 ≤ 4 / 9 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2
    linarith
  linarith

/-- Exact equivalence between the rescaled half-plane boundary `Re(1 / z) < 3 / 4` and the
    exterior of the disk `‖z - 2 / 3‖ > 2 / 3` (Theorem 4.3 & Corollary 4.4). -/
theorem re_inv_lt_three_fourths_iff {z : ℂ} (hz : z ≠ 0) :
    ((1 : ℂ) / z).re < 3 / 4 ↔ 2 / 3 < ‖z - (2 / 3 : ℂ)‖ := by
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hnorm_ne_c : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hnorm_pos
  have hmul_conj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hinv_eq : (1 : ℂ) / z = starRingEnd ℂ z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hz hnorm_ne_c, one_mul, mul_comm, hmul_conj]
  have hre_inv : ((1 : ℂ) / z).re = z.re / ‖z‖ ^ 2 := by
    rw [hinv_eq, Complex.div_ofReal_re, Complex.conj_re]
  have h23 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; rfl
  have hsq_diff : ‖z - (2 / 3 : ℂ)‖ ^ 2 - 4 / 9 = ‖z‖ ^ 2 - (4 / 3 : ℝ) * z.re := by
    rw [h23]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  rw [hre_inv, div_lt_iff₀ hnorm_pos]
  constructor
  · intro hlt
    have hsq_gt : (2 / 3 : ℝ) ^ 2 < ‖z - (2 / 3 : ℂ)‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (z - (2 / 3 : ℂ))]
  · intro hgt
    have hsq_gt : (2 / 3 : ℝ) ^ 2 < ‖z - (2 / 3 : ℂ)‖ ^ 2 := by nlinarith
    linarith

/-- **Exact Unit-Disk Lipschitz-Squared Inequality** (Corollary 4.4):
    For `‖w‖ ≤ 1` and `‖z‖ ≤ 1`,
      `‖w - 1‖ ^ 2 ≤ ‖1 - z‖ ^ 2 + 6 * ‖w - z‖`. -/
theorem overlap_lipschitz_sq {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖w - 1‖ ^ 2 ≤ ‖1 - z‖ ^ 2 + 6 * ‖w - z‖ := by
  have hw1 : ‖w - 1‖ ≤ 2 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hz1 : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have htri : ‖w - 1‖ - ‖1 - z‖ ≤ ‖w - z‖ := by
    have h1 : ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by
      have : w - 1 = (w - z) + (z - 1) := by ring
      rw [this]; exact norm_add_le _ _
    have h2 : ‖z - 1‖ = ‖1 - z‖ := norm_sub_rev z 1
    linarith
  have hsum_nn : 0 ≤ ‖w - 1‖ + ‖1 - z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum_le : ‖w - 1‖ + ‖1 - z‖ ≤ 4 := by linarith
  by_cases hdiff : 0 ≤ ‖w - 1‖ - ‖1 - z‖
  · have hprod : (‖w - 1‖ - ‖1 - z‖) * (‖w - 1‖ + ‖1 - z‖) ≤ ‖w - z‖ * 4 :=
      mul_le_mul htri hsum_le hsum_nn (norm_nonneg _)
    nlinarith [norm_nonneg (w - z)]
  · have hprod : (‖w - 1‖ - ‖1 - z‖) * (‖w - 1‖ + ‖1 - z‖) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum_nn
    nlinarith [norm_nonneg (w - z)]

/-- Aggregated Corollary 4.4 `W_2`–`W_1` overlap band inequality:
    If `1 ≤ m`, `∀ k, ‖w k‖ ≤ 1`, `‖z‖ ≤ 1`, `‖z - 2 / 3‖ ≤ 2 / 3`, `r₀ ≤ ‖z‖`, and
    `w1Dist m w z ≤ r₀ ^ 2 / 24`, then `w2Sq m w 1 ≤ 1 - 2 * (r₀ ^ 2 / 8)`. -/
theorem overlap_w2Sq_le_of_w1Dist {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ) {z : ℂ} {r₀ : ℝ}
    (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hdisk : ‖z - (2 / 3 : ℂ)‖ ≤ 2 / 3) (hr₀ : r₀ ≤ ‖z‖) (hr₀_nn : 0 ≤ r₀)
    (hw1 : w1Dist m w z ≤ r₀ ^ 2 / 24) :
    w2Sq m w 1 ≤ 1 - 2 * (r₀ ^ 2 / 8) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hsum_le : ∑ k : Fin m, ‖w k - 1‖ ^ 2 ≤
      (m : ℝ) * ‖1 - z‖ ^ 2 + 6 * ∑ k : Fin m, ‖w k - z‖ := by
    calc ∑ k : Fin m, ‖w k - 1‖ ^ 2
        ≤ ∑ k : Fin m, (‖1 - z‖ ^ 2 + 6 * ‖w k - z‖) :=
          Finset.sum_le_sum (fun k _ => overlap_lipschitz_sq (hw k) hz)
      _ = (m : ℝ) * ‖1 - z‖ ^ 2 + 6 * ∑ k : Fin m, ‖w k - z‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
  have hw2_le : w2Sq m w 1 ≤ ‖1 - z‖ ^ 2 + 6 * w1Dist m w z := by
    unfold w2Sq w1Dist
    rw [div_le_iff₀ hm_pos]
    have hrhs : (‖1 - z‖ ^ 2 + 6 * ((∑ k : Fin m, ‖w k - z‖) / (m : ℝ))) * (m : ℝ) =
        (m : ℝ) * ‖1 - z‖ ^ 2 + 6 * ∑ k : Fin m, ‖w k - z‖ := by
      field_simp [hm_ne]
    linarith
  have h1z : ‖1 - z‖ ^ 2 ≤ 1 - (1 / 2 : ℝ) * r₀ ^ 2 := by
    have h1 := overlap_lens_le_of_disk hdisk
    have h2 : r₀ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr₀_nn hr₀ 2
    linarith
  linarith

end DualSmaleAsymptotic
