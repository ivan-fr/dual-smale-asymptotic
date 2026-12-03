/-
  DualSmaleAsymptotic/OriginCornerAlgebra.lean

  Core algebraic and analytic bounds for the origin-collapsing corner `μ = δ_0`
  (Theorem 1.5, Section 4.3):
    1. Small `ℓ^1`-norm product bound:
         `‖∏_{k ∈ s} (1 - t * w k) - 1‖ ≤ Real.exp (t * ∑_{k ∈ s} ‖w k‖) - 1`
       and the exact integration formula
         `∫ t in (0:ℝ)..1, (1 - t) * (Real.exp (t * L') - 1) = (Real.exp L' - 1 - L') / L' ^ 2 - 1 / 2`.
    2. 1-outlier Fejér boundary identity on `∂B(1/2, 1/2) \ {0, 1}` (all `n ≥ 3`):
         `Re(oneOutlierF n u - 1) = ‖u‖ ^ 2 * (1 - (u ^ (n - 2)).re) / ((n - 1) * ‖1 - u‖ ^ 2) > 0`,
       together with its exact trigonometric form on `u = cos θ * exp (i θ)`.
    3. 2-outlier antipodal polynomial `antipodalH n u`:
         `antipodalH 20 u > 0` for all `u ≥ 187 / 100`,
       and monotonicity `antipodalH 20 u ≤ antipodalH n u` (hence `antipodalH n u > 0`)
       for all `n ≥ 20` and all `u ≥ 187 / 100`.
-/

import DualSmaleAsymptotic.WeierstrassAndStability

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Small `ℓ^1`-Norm Product Bound & Exact Integral -/

/-- **Small `ℓ^1`-Norm Product Bound** (Theorem 1.5(1)):
    For any finite index set `s`, `w : ι → ℂ`, and `t ≥ 0`:
      `‖∏_{k ∈ s} (1 - t * w k) - 1‖ ≤ Real.exp (t * ∑_{k ∈ s} ‖w k‖) - 1`. -/
theorem small_l1_prod_bound {ι : Type*} (s : Finset ι) (w : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(∏ k ∈ s, (1 - (t : ℂ) * w k)) - 1‖ ≤ Real.exp (t * ∑ k ∈ s, ‖w k‖) - 1 := by
  have hprod : ∏ k ∈ s, (1 - (t : ℂ) * w k) = ∏ k ∈ s, (1 + (-(t : ℂ) * w k)) := by
    apply Finset.prod_congr rfl; intro k _; ring
  rw [hprod]
  have h1 := norm_prod_one_add_sub_one_le_exp s (fun k => -(t : ℂ) * w k)
  have hsum : ∑ k ∈ s, ‖-(t : ℂ) * w k‖ = t * ∑ k ∈ s, ‖w k‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hsum] at h1
  exact h1

/-- Specialized small `ℓ^1` product bound for `k ∈ {1, ..., n - 2}` (`Finset.univ.erase 0`):
    `‖∏_{k ≠ 0} (1 - t * w k) - 1‖ ≤ Real.exp (t * L') - 1` where `L' = ∑_{k ≠ 0} ‖w k‖`. -/
theorem small_l1_prod_bound_tail {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(∏ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)), (1 - (t : ℂ) * w k)) - 1‖ ≤
      Real.exp (t * ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1)), ‖w k‖) - 1 :=
  small_l1_prod_bound (Finset.univ.erase (⟨0, by omega⟩ : Fin (n - 1))) w ht

/-- Exact closed-form integral for the small-`ℓ^1` remainder (Theorem 1.5(1)):
    for `L > 0`, `∫ t in (0:ℝ)..1, (1 - t) * (Real.exp (t * L) - 1) = (Real.exp L - 1 - L) / L ^ 2 - 1 / 2`. -/
theorem small_l1_integral_exact {L : ℝ} (hL : 0 < L) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (Real.exp (t * L) - 1) =
      (Real.exp L - 1 - L) / L ^ 2 - 1 / 2 := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  let F : ℝ → ℝ := fun t =>
    ((1 - t) / L + 1 / L ^ 2) * Real.exp (t * L) - (t - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F ((1 - t) * (Real.exp (t * L) - 1)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => (1 - s) / L + 1 / L ^ 2) (-1 / L) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) / L) (-1 / L) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).div_const L).congr_deriv (by ring)
      exact (h1.add (hasDerivAt_const t (1 / L ^ 2))).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * L)) (Real.exp (t * L) * L) t :=
      (((hasDerivAt_id' t).mul_const L).exp).congr_deriv (by ring)
    have hpart1 : HasDerivAt
        (fun s : ℝ => ((1 - s) / L + 1 / L ^ 2) * Real.exp (s * L))
        ((1 - t) * Real.exp (t * L)) t := by
      refine (hlin.mul hexp).congr_deriv ?_
      field_simp [hL_ne]
      ring
    have hpart2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)).congr_deriv ?_
        simp; ring
      exact (hasDerivAt_id' t).sub hsq
    exact (hpart1.sub hpart2).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ => (1 - t) * (Real.exp (t * L) - 1)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 1)
  rw [hftc]
  dsimp only [F]
  simp only [one_mul, zero_mul, Real.exp_zero]
  field_simp [hL_ne]
  ring

/-! ### Part 2: 1-Outlier Fejér Boundary Identity on `∂B(1/2, 1/2) \ {0, 1}` -/

/-- The 1-outlier quotient function `f(u) = n * Q_0(1 - u) = (n * (1 - u) - 1 + u ^ n) / ((n - 1) * (1 - u) ^ 2)`. -/
noncomputable def oneOutlierF (n : ℕ) (u : ℂ) : ℂ :=
  ((n : ℂ) * (1 - u) - 1 + u ^ n) / (((n - 1 : ℕ) : ℂ) * (1 - u) ^ 2)

/-- Exact geometric-series representation of `oneOutlierF`:
    `oneOutlierF n u = (1 / (n - 1)) * ∑ k ∈ range (n - 1), (1 - u ^ (k + 1)) / (1 - u)`. -/
theorem oneOutlierF_eq_geom_sum {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu1 : u ≠ 1) :
    oneOutlierF n u =
      (1 / ((n - 1 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (n - 1), (1 - u ^ (k + 1)) / (1 - u) := by
  let m : ℕ := n - 1
  have hm_ne : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hn_eq : n = m + 1 := by omega
  have hgeom : (1 - u) * ∑ k ∈ Finset.range m, u ^ k = 1 - u ^ m := by
    have h := geom_sum_mul u m
    have hneg : (1 - u) * ∑ k ∈ Finset.range m, u ^ k = -((∑ k ∈ Finset.range m, u ^ k) * (u - 1)) := by
      ring
    rw [hneg, h]; ring
  have hsum : ∑ k ∈ Finset.range m, (1 - u ^ (k + 1)) =
      (m : ℂ) - u * ∑ k ∈ Finset.range m, u ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _; rw [pow_succ']
  unfold oneOutlierF
  rw [← Finset.sum_div, hsum]
  have hcast : (n : ℂ) = (m : ℂ) + 1 := by exact_mod_cast hn_eq
  rw [hn_eq, pow_succ']
  have hnum : (1 - u) * ((m : ℂ) - u * ∑ k ∈ Finset.range m, u ^ k) =
      ((m : ℂ) + 1) * (1 - u) - 1 + u * u ^ m := by
    linear_combination -u * hgeom
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← hnum]
  field_simp [hm_ne, h1u_ne]
  any_goals ring

/-- **Exact 1-Outlier Fejér Boundary Identity** on `∂B(1/2, 1/2) \ {0, 1}` (all `n ≥ 3`):
    For every `u : ℂ` with `‖u - 1 / 2‖ = 1 / 2`, `u ≠ 0`, and `u ≠ 1`,
      `Re(oneOutlierF n u - 1) = ‖u‖ ^ 2 * (1 - (u ^ (n - 2)).re) / ((n - 1) * ‖1 - u‖ ^ 2)`. -/
theorem oneOutlierF_re_sub_one_eq_on_circle {n : ℕ} (hn : 3 ≤ n) {u : ℂ}
    (hcirc : ‖u - (1 / 2 : ℂ)‖ = 1 / 2) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    (oneOutlierF n u - 1).re =
      ‖u‖ ^ 2 * (1 - (u ^ (n - 2)).re) / (((n - 1 : ℕ) : ℝ) * ‖1 - u‖ ^ 2) := by
  let m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have h1u_sq_pos : 0 < ‖1 - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1u_ne)
  have h1u_sq_ne_c : ((‖1 - u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h1u_sq_pos
  have hnorm_eq_re : ‖u‖ ^ 2 = u.re := by
    have hsq : ‖u - ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [hcast, hcirc]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hsq ⊢
    linear_combination hsq
  have h1u_mul_conj : (1 - u) * (1 - starRingEnd ℂ u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hu_mul_conj : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hkey : (-u) * (1 - starRingEnd ℂ u) = starRingEnd ℂ u * (1 - u) := by
    have hsq : u.re ^ 2 + u.im ^ 2 = u.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm_eq_re
      linear_combination hnorm_eq_re
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
      linear_combination 2 * hsq
    · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
      ring
  -- Purely imaginary leading term `u / (1 - u)`:
  have hre_lead : (u / (1 - u)).re = 0 := by
    have heq : u / (1 - u) = (u * (1 - starRingEnd ℂ u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      rw [div_eq_div_iff h1u_ne h1u_sq_ne_c, ← h1u_mul_conj]; ring
    rw [heq, Complex.div_ofReal_re]
    have hnum_re : (u * (1 - starRingEnd ℂ u)).re = 0 := by
      have hsq : u.re ^ 2 + u.im ^ 2 = u.re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm_eq_re
        linear_combination hnorm_eq_re
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im]
      linear_combination -hsq
    rw [hnum_re, zero_div]
  -- Circle inversion identity `-u / (1 - u)^2 = conj(u) / ‖1 - u‖^2`:
  have hinv_sq : -u / (1 - u) ^ 2 = starRingEnd ℂ u / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h1u_ne) h1u_sq_ne_c]
    calc (-u) * ((‖1 - u‖ ^ 2 : ℝ) : ℂ)
        = (-u) * ((1 - u) * (1 - starRingEnd ℂ u)) := by rw [← h1u_mul_conj]
      _ = (1 - u) * ((-u) * (1 - starRingEnd ℂ u)) := by ring
      _ = (1 - u) * (starRingEnd ℂ u * (1 - u)) := by rw [hkey]
      _ = starRingEnd ℂ u * (1 - u) ^ 2 := by ring
  -- Algebraic decomposition of `oneOutlierF n u - 1`:
  have hsplit : oneOutlierF n u - 1 =
      u / (1 - u) + (-u / (1 - u) ^ 2) * ((1 - u ^ m) / (m : ℂ)) := by
    have hn_eq : n = m + 1 := by omega
    have hcast : (n : ℂ) = (m : ℂ) + 1 := by exact_mod_cast hn_eq
    unfold oneOutlierF
    change ((n : ℂ) * (1 - u) - 1 + u ^ n) / ((m : ℂ) * (1 - u) ^ 2) - 1 = _
    rw [hn_eq, pow_succ']
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hm_ne_c, h1u_ne]
    any_goals ring
  rw [hsplit, Complex.add_re, hre_lead, zero_add, hinv_sq]
  have hcomb :
      (starRingEnd ℂ u / ((‖1 - u‖ ^ 2 : ℝ) : ℂ)) * ((1 - u ^ m) / (m : ℂ)) =
        (starRingEnd ℂ u * (1 - u ^ m)) / ((((m : ℝ) * ‖1 - u‖ ^ 2 : ℝ) : ℂ)) := by
    have hcast_den : ((((m : ℝ) * ‖1 - u‖ ^ 2 : ℝ) : ℂ)) = (m : ℂ) * ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast_den]
    field_simp [hm_ne_c, h1u_sq_ne_c]
  rw [hcomb, Complex.div_ofReal_re]
  have hm_sub : m = (n - 2) + 1 := by omega
  have hnum : starRingEnd ℂ u * (1 - u ^ m) =
      starRingEnd ℂ u - ((‖u‖ ^ 2 : ℝ) : ℂ) * u ^ (n - 2) := by
    rw [hm_sub, pow_succ']
    calc starRingEnd ℂ u * (1 - u * u ^ (n - 2))
        = starRingEnd ℂ u - (starRingEnd ℂ u * u) * u ^ (n - 2) := by ring
      _ = starRingEnd ℂ u - ((‖u‖ ^ 2 : ℝ) : ℂ) * u ^ (n - 2) := by rw [hu_mul_conj]
  rw [hnum, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← hnorm_eq_re]
  ring

/-- **Strict Positivity on the 1-Outlier Boundary** `∂B(1/2, 1/2) \ {0, 1}` (Theorem 1.5(2)):
    For every `n ≥ 3` and every `u ∈ ∂B(1/2, 1/2) \ {0, 1}`, `Re(oneOutlierF n u - 1) > 0`. -/
theorem oneOutlierF_re_sub_one_pos_on_circle {n : ℕ} (hn : 3 ≤ n) {u : ℂ}
    (hcirc : ‖u - (1 / 2 : ℂ)‖ = 1 / 2) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    0 < (oneOutlierF n u - 1).re := by
  rw [oneOutlierF_re_sub_one_eq_on_circle hn hcirc hu0 hu1]
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have h1u_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu1.symm)
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_eq_re : ‖u‖ ^ 2 = u.re := by
    have hsq : ‖u - ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [hcast, hcirc]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hsq ⊢
    linear_combination hsq
  have h1u_sq : ‖1 - u‖ ^ 2 = 1 - ‖u‖ ^ 2 := by
    have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub]
    linear_combination 2 * hsq + 2 * hnorm_eq_re
  have hnorm_lt_one : ‖u‖ < 1 := by
    have : 0 < 1 - ‖u‖ ^ 2 := by linarith [sq_pos_of_pos h1u_pos]
    nlinarith
  have hre_lt_one : (u ^ (n - 2)).re < 1 := by
    have h1 : (u ^ (n - 2)).re ≤ ‖u ^ (n - 2)‖ := (abs_le.mp (Complex.abs_re_le_norm _)).2
    rw [norm_pow] at h1
    have hpow : ‖u‖ ^ (n - 2) ≤ ‖u‖ ^ 1 :=
      pow_le_pow_of_le_one (norm_nonneg u) (le_of_lt hnorm_lt_one) (by omega)
    rw [pow_one] at hpow
    linarith
  have hnum_pos : 0 < ‖u‖ ^ 2 * (1 - (u ^ (n - 2)).re) :=
    mul_pos (sq_pos_of_pos hnorm_pos) (by linarith)
  have hden_pos : 0 < ((n - 1 : ℕ) : ℝ) * ‖1 - u‖ ^ 2 :=
    mul_pos hm_pos (sq_pos_of_pos h1u_pos)
  exact div_pos hnum_pos hden_pos

/-- Exact trigonometric form of the 1-outlier Fejér boundary identity on
    `u = cos θ * exp (i θ)` (`cos θ ≠ 0`, `sin θ ≠ 0`):
      `Re(oneOutlierF n u - 1) = cos²θ * (1 - cos^(n-2)θ * cos((n-2)θ)) / ((n-1) * sin²θ) > 0`. -/
theorem oneOutlierF_re_sub_one_trig {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let u : ℂ := (Real.cos θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    (oneOutlierF n u - 1).re =
      Real.cos θ ^ 2 * (1 - Real.cos θ ^ (n - 2) * Real.cos (((n - 2 : ℕ) : ℝ) * θ)) /
        (((n - 1 : ℕ) : ℝ) * Real.sin θ ^ 2) ∧
    0 < (oneOutlierF n u - 1).re := by
  intro u
  have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.exp_zero]
  have hexp_im : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.exp_im]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.exp_zero]
  have hu_re : u.re = Real.cos θ ^ 2 := by
    dsimp only [u]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hexp_re, zero_mul, sub_zero]; ring
  have hu_im : u.im = Real.cos θ * Real.sin θ := by
    dsimp only [u]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hexp_im, zero_mul, add_zero]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcirc : ‖u - (1 / 2 : ℂ)‖ = 1 / 2 := by
    have hsq : ‖u - ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, hu_re, hu_im]
      linear_combination Real.cos θ ^ 2 * htrig
    have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hcast] at hsq
    nlinarith [norm_nonneg (u - (1 / 2 : ℂ))]
  have hu_sq : ‖u‖ ^ 2 = Real.cos θ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu_re, hu_im]
    linear_combination Real.cos θ ^ 2 * htrig
  have h1u_sq : ‖1 - u‖ ^ 2 = Real.sin θ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hu_re, hu_im]
    linear_combination (Real.cos θ ^ 2 - 1) * htrig
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu_sq
    have : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
    linarith
  have hu1 : u ≠ 1 := by
    intro h1; rw [h1, sub_self, norm_zero] at h1u_sq
    have : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
    linarith
  have hpow_re : (u ^ (n - 2)).re = Real.cos θ ^ (n - 2) * Real.cos (((n - 2 : ℕ) : ℝ) * θ) := by
    dsimp only [u]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have harg : ((n - 2 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        ((((n - 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.exp_zero]
  refine ⟨?_, oneOutlierF_re_sub_one_pos_on_circle hn hcirc hu0 hu1⟩
  rw [oneOutlierF_re_sub_one_eq_on_circle hn hcirc hu0 hu1, hu_sq, h1u_sq, hpow_re]

/-! ### Part 3: 2-Outlier Antipodal Polynomial `h_{20}(u) > 0` for `u ≥ 1.87` -/

/-- The 2-outlier antipodal comparison function (Theorem 1.5(3)):
    `h_n(u) = 2 * (1 + u / (n - 1)) ^ (n - 1) * (u - 1) - (2 * n / (n - 1)) * u ^ 2 - 2 - (2 * √2 * (n - 2) / (n - 1) ^ 2) * u ^ 3`. -/
noncomputable def antipodalH (n : ℕ) (u : ℝ) : ℝ :=
  2 * (1 + u / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * (u - 1) -
    (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * u ^ 2 - 2 -
    (2 * Real.sqrt 2 * ((n - 2 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)) * u ^ 3

/-- Elementary cubic binomial lower bound for all `m ≥ 3` and `a, b ≥ 0`:
    `a^m + m a^(m-1) b + (m(m-1)/2) a^(m-2) b^2 + (m(m-1)(m-2)/6) a^(m-3) b^3 ≤ (a + b)^m`. -/
private lemma pow_add_ge_cubic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : ℕ, 3 ≤ m →
      a ^ m + (m : ℝ) * a ^ (m - 1) * b +
        ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ (m - 2) * b ^ 2 +
        ((m * (m - 1) * (m - 2) : ℕ) : ℝ) / 6 * a ^ (m - 3) * b ^ 3 ≤ (a + b) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk
      norm_num
      exact le_of_eq (by ring)
    · have hk3 : 3 ≤ k := by omega
      have hih := ih hk3
      have hmul : (a + b) *
          (a ^ k + (k : ℝ) * a ^ (k - 1) * b +
            ((k * (k - 1) : ℕ) : ℝ) / 2 * a ^ (k - 2) * b ^ 2 +
            ((k * (k - 1) * (k - 2) : ℕ) : ℝ) / 6 * a ^ (k - 3) * b ^ 3) ≤
          (a + b) ^ (k + 1) := by
        rw [pow_succ' (a + b) k]
        exact mul_le_mul_of_nonneg_left hih (add_nonneg ha hb)
      have ha_k : a ^ k = a * a ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have ha_k1 : a ^ (k - 1) = a * a ^ (k - 2) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
      have ha_k2 : a ^ (k - 2) = a * a ^ (k - 3) := by
        conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
      have hk_m1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (show (k - 1) + 1 = k by omega)
        linarith
      have hk_m2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        have h : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (show (k - 2) + 2 = k by omega)
        linarith
      have hcast1 : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        push_cast; rw [hk_m1]
      have hcast2 : ((k * (k - 1) * (k - 2) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        push_cast; rw [hk_m1, hk_m2]
      have hcast3 : (((k + 1) * k : ℕ) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by push_cast; ring
      have hcast4 : (((k + 1) * k * (k - 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) := by
        push_cast; rw [hk_m1]
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 - 2 = k - 1 := by omega
      have hsub3 : k + 1 - 3 = k - 2 := by omega
      rw [hsub1, hsub2, hsub3, hcast3, hcast4]
      rw [hcast1, hcast2] at hmul
      have hdiff :
          (a + b) *
            (a ^ k + (k : ℝ) * a ^ (k - 1) * b +
              (k : ℝ) * ((k : ℝ) - 1) / 2 * a ^ (k - 2) * b ^ 2 +
              (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * a ^ (k - 3) * b ^ 3) -
          (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * b +
            ((k : ℝ) + 1) * (k : ℝ) / 2 * a ^ (k - 1) * b ^ 2 +
            ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) / 6 * a ^ (k - 2) * b ^ 3) =
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * a ^ (k - 3) * b ^ 4 := by
        rw [pow_succ', Nat.cast_add, Nat.cast_one]
        linear_combination
          -(k : ℝ) * b * ha_k -
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * b ^ 2 * ha_k1 -
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6) * b ^ 3 * ha_k2
      have hrem_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * a ^ (k - 3) * b ^ 4 := by
        have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hk0 : 0 ≤ (k : ℝ) := by linarith
        have hk1 : 0 ≤ (k : ℝ) - 1 := by linarith
        have hk2 : 0 ≤ (k : ℝ) - 2 := by linarith
        positivity
      linarith

private lemma pow_add_ge_cubic_19 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 19 + 19 * x ^ 18 * y + 171 * x ^ 17 * y ^ 2 + 969 * x ^ 16 * y ^ 3 ≤ (x + y) ^ 19 := by
  have h := pow_add_ge_cubic hx hy 19 (by omega)
  norm_num at h
  exact h

/-- **Positivity of `h_{20}(u)` for all `u ≥ 1.87`** (Theorem 1.5(3)):
    For every `u ≥ 187 / 100`, `antipodalH 20 u > 0`. -/
theorem antipodalH20_pos {u : ℝ} (hu : (187 / 100 : ℝ) ≤ u) : 0 < antipodalH 20 u := by
  set s : ℝ := u - 187 / 100
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hu_eq : u = 187 / 100 + s := by dsimp only [s]; ring
  set a : ℝ := 2087 / 1900
  have ha_nn : 0 ≤ a := by dsimp only [a]; norm_num
  have hb_nn : 0 ≤ s / 19 := by linarith
  -- Fast 4-step squaring lower bound `a ^ 16 ≥ 561 / 125`:
  have ha2 : (2413 / 2000 : ℝ) ≤ a ^ 2 := by dsimp only [a]; norm_num
  have ha4 : (3639 / 2500 : ℝ) ≤ a ^ 4 := by
    calc (3639 / 2500 : ℝ) ≤ (2413 / 2000 : ℝ) ^ 2 := by norm_num
      _ ≤ (a ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) ha2 2
      _ = a ^ 4 := by ring
  have ha8 : (21187 / 10000 : ℝ) ≤ a ^ 8 := by
    calc (21187 / 10000 : ℝ) ≤ (3639 / 2500 : ℝ) ^ 2 := by norm_num
      _ ≤ (a ^ 4) ^ 2 := pow_le_pow_left₀ (by norm_num) ha4 2
      _ = a ^ 8 := by ring
  have ha16 : (561 / 125 : ℝ) ≤ a ^ 16 := by
    calc (561 / 125 : ℝ) ≤ (21187 / 10000 : ℝ) ^ 2 := by norm_num
      _ ≤ (a ^ 8) ^ 2 := pow_le_pow_left₀ (by norm_num) ha8 2
      _ = a ^ 16 := by ring
  -- Cubic binomial lower bound on `(1 + u / 19) ^ 19 = (a + s / 19) ^ 19`:
  have h1u_eq : 1 + u / 19 = a + s / 19 := by rw [hu_eq]; dsimp only [a]; ring
  have hbin := pow_add_ge_cubic_19 ha_nn hb_nn
  have hpow19 :
      (561 / 125 : ℝ) * (a ^ 3 + 19 * a ^ 2 * (s / 19) +
        171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3) ≤ (1 + u / 19) ^ 19 := by
    rw [h1u_eq]
    have hfac_eq : a ^ 19 + 19 * a ^ 18 * (s / 19) +
        171 * a ^ 17 * (s / 19) ^ 2 + 969 * a ^ 16 * (s / 19) ^ 3 =
        a ^ 16 * (a ^ 3 + 19 * a ^ 2 * (s / 19) +
          171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3) := by ring
    have hpoly_nn : 0 ≤ a ^ 3 + 19 * a ^ 2 * (s / 19) +
        171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3 := by positivity
    calc (561 / 125 : ℝ) * (a ^ 3 + 19 * a ^ 2 * (s / 19) +
            171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3)
        ≤ a ^ 16 * (a ^ 3 + 19 * a ^ 2 * (s / 19) +
            171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3) :=
          mul_le_mul_of_nonneg_right ha16 hpoly_nn
      _ = a ^ 19 + 19 * a ^ 18 * (s / 19) +
            171 * a ^ 17 * (s / 19) ^ 2 + 969 * a ^ 16 * (s / 19) ^ 3 := hfac_eq.symm
      _ ≤ (a + s / 19) ^ 19 := hbin
  -- Rational upper bound `Real.sqrt 2 ≤ 71 / 50`:
  have hsqrt2 : Real.sqrt 2 ≤ 71 / 50 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  -- Assemble the lower-bound polynomial in `s ≥ 0` with strictly positive coefficients:
  have h20 : antipodalH 20 u =
      2 * (1 + u / 19) ^ 19 * (u - 1) - (40 / 19 : ℝ) * u ^ 2 - 2 -
        (36 / 361 : ℝ) * Real.sqrt 2 * u ^ 3 := by
    unfold antipodalH
    norm_num only
    ring
  rw [h20]
  have hterm1 :
      2 * ((561 / 125 : ℝ) * (a ^ 3 + 19 * a ^ 2 * (s / 19) +
        171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3)) * (u - 1) ≤
      2 * (1 + u / 19) ^ 19 * (u - 1) := by
    have hu1_nn : 0 ≤ u - 1 := by linarith
    have := mul_le_mul_of_nonneg_right hpow19 hu1_nn
    linarith
  have hterm3 :
      (36 / 361 : ℝ) * Real.sqrt 2 * u ^ 3 ≤ (36 / 361 : ℝ) * (71 / 50 : ℝ) * u ^ 3 := by
    have hu3_nn : 0 ≤ u ^ 3 := by positivity
    have hcoef : (36 / 361 : ℝ) * Real.sqrt 2 ≤ (36 / 361 : ℝ) * (71 / 50 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right hcoef hu3_nn
  have hpoly_id :
      2 * ((561 / 125 : ℝ) * (a ^ 3 + 19 * a ^ 2 * (s / 19) +
        171 * a * (s / 19) ^ 2 + 969 * (s / 19) ^ 3)) * (u - 1) -
        (40 / 19 : ℝ) * u ^ 2 - 2 - (36 / 361 : ℝ) * (71 / 50 : ℝ) * u ^ 3 =
      (2630211842421 / 42868750000000 : ℝ) +
        (64080069977 / 5358593750 : ℝ) * s +
        (270597659 / 22562500 : ℝ) * s ^ 2 +
        (1270692 / 225625 : ℝ) * s ^ 3 +
        (57222 / 45125 : ℝ) * s ^ 4 := by
    rw [hu_eq]; dsimp only [a]; ring
  have hpoly_pos :
      0 < (2630211842421 / 42868750000000 : ℝ) +
        (64080069977 / 5358593750 : ℝ) * s +
        (270597659 / 22562500 : ℝ) * s ^ 2 +
        (1270692 / 225625 : ℝ) * s ^ 3 +
        (57222 / 45125 : ℝ) * s ^ 4 := by
    positivity
  linarith

/-- Monotonicity of `(1 + u / m) ^ m` in `m ≥ 1` for `u ≥ 0` via weighted AM–GM. -/
theorem one_add_div_pow_step {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u / (m : ℝ)) ^ m ≤ (1 + u / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
  let f : Fin (m + 1) → ℝ := fun k => if k = Fin.last m then 1 else 1 + u / (m : ℝ)
  let wt : Fin (m + 1) → ℝ := fun _ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hf_nn : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ f k := by
    intro k _; dsimp only [f]; split_ifs <;> positivity
  have hwt_nn : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ wt k := fun _ _ => by
    dsimp only [wt]; positivity
  have hwt_sum : ∑ k : Fin (m + 1), wt k = 1 := by
    dsimp only [wt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm1_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ wt f hwt_nn hwt_sum hf_nn
  have hlhs_nn : 0 ≤ ∏ k : Fin (m + 1), (f k) ^ (wt k) :=
    Finset.prod_nonneg (fun k hk => Real.rpow_nonneg (hf_nn k hk) _)
  have hpow := pow_le_pow_left₀ hlhs_nn hamgm (m + 1)
  have hlhs_eq : (∏ k : Fin (m + 1), (f k) ^ (wt k)) ^ (m + 1) = (1 + u / (m : ℝ)) ^ m := by
    rw [← Finset.prod_pow]
    have hterm : ∀ k : Fin (m + 1), ((f k) ^ (wt k)) ^ (m + 1) = f k := by
      intro k
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn k (Finset.mem_univ k))]
      dsimp only [wt]
      have hmul : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) = 1 := by field_simp [hm1_ne]
      rw [hmul, Real.rpow_one]
    simp_rw [hterm]
    rw [Fin.prod_univ_castSucc]
    have hlast : f (Fin.last m) = 1 := by simp [f]
    have hinit : ∏ i : Fin m, f i.castSucc = (1 + u / (m : ℝ)) ^ m := by
      have hcongr : ∀ i : Fin m, f i.castSucc = 1 + u / (m : ℝ) := by
        intro i; simp [f, Fin.castSucc_ne_last i]
      simp_rw [hcongr]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hlast, hinit, mul_one]
  have hrhs_eq : ∑ k : Fin (m + 1), wt k * f k = 1 + u / ((m + 1 : ℕ) : ℝ) := by
    dsimp only [wt]
    rw [← Finset.mul_sum, Fin.sum_univ_castSucc]
    have hlast : f (Fin.last m) = 1 := by simp [f]
    have hinit : ∑ i : Fin m, f i.castSucc = (m : ℝ) * (1 + u / (m : ℝ)) := by
      have hcongr : ∀ i : Fin m, f i.castSucc = 1 + u / (m : ℝ) := by
        intro i; simp [f, Fin.castSucc_ne_last i]
      simp_rw [hcongr]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hlast, hinit]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    field_simp [hm_ne, hm1_ne]
    rw [hcast]; ring
  rw [hlhs_eq, hrhs_eq] at hpow
  exact hpow

private lemma one_add_div_pow_mono {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    {u : ℝ} (hu : 0 ≤ u) :
    (1 + u / (m₁ : ℝ)) ^ m₁ ≤ (1 + u / (m₂ : ℝ)) ^ m₂ := by
  induction m₂ with
  | zero => omega
  | succ k ih =>
    by_cases hEq : m₁ = k + 1
    · subst hEq; exact le_rfl
    · exact le_trans (ih (by omega)) (one_add_div_pow_step (by omega) hu)

/-- **All-`n ≥ 20` Antipodal Positivity** (Theorem 1.5(3)):
    For every `n ≥ 20` and every `u ≥ 187 / 100`, `antipodalH 20 u ≤ antipodalH n u`
    and hence `0 < antipodalH n u`. -/
theorem antipodalH_pos_of_ge_20 {n : ℕ} (hn : 20 ≤ n) {u : ℝ} (hu : (187 / 100 : ℝ) ≤ u) :
    antipodalH 20 u ≤ antipodalH n u ∧ 0 < antipodalH n u := by
  have hmono : antipodalH 20 u ≤ antipodalH n u := by
    have h20 : antipodalH 20 u =
        2 * (1 + u / 19) ^ 19 * (u - 1) - (40 / 19 : ℝ) * u ^ 2 - 2 -
          (2 * Real.sqrt 2 * 18 / 19 ^ 2) * u ^ 3 := by
      unfold antipodalH
      norm_num only
    rw [h20]
    unfold antipodalH
    have hn_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm_r : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h : (n - 1 : ℕ) + 1 = n := by omega
      have hc : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
      linarith
    have hm2_r : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      have h : (n - 2 : ℕ) + 2 = n := by omega
      have hc : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast h
      linarith
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
    have hpow : (1 + u / 19) ^ 19 ≤ (1 + u / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
      have h := one_add_div_pow_mono (show 1 ≤ 19 by omega) (show 19 ≤ n - 1 by omega)
        (by linarith : 0 ≤ u)
      simpa using h
    have ht1 : 2 * (1 + u / 19) ^ 19 * (u - 1) ≤
        2 * (1 + u / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * (u - 1) := by
      have hu1_nn : 0 ≤ u - 1 := by linarith
      have := mul_le_mul_of_nonneg_right hpow hu1_nn
      linarith
    have ht2 : (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * u ^ 2 ≤ (40 / 19 : ℝ) * u ^ 2 := by
      have hcoef : 2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 40 / 19 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 19)]
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
    have ht3 :
        (2 * Real.sqrt 2 * ((n - 2 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2)) * u ^ 3 ≤
          (2 * Real.sqrt 2 * 18 / 19 ^ 2) * u ^ 3 := by
      have hfrac : ((n - 2 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) ≤ 18 / 19 ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by norm_num : (0 : ℝ) < 19 ^ 2)]
        rw [hm_r, hm2_r]
        have hid : 18 * ((n : ℝ) - 1) ^ 2 - 19 ^ 2 * ((n : ℝ) - 2) =
            18 * ((n : ℝ) - 20) ^ 2 + 323 * ((n : ℝ) - 20) := by ring
        nlinarith [sq_nonneg ((n : ℝ) - 20)]
      have hcoef : 2 * Real.sqrt 2 * ((n - 2 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2) ≤
          2 * Real.sqrt 2 * 18 / 19 ^ 2 := by
        have hsqrt_nn : 0 ≤ 2 * Real.sqrt 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hfrac hsqrt_nn
        have hl : 2 * Real.sqrt 2 * (((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) =
            2 * Real.sqrt 2 * ((n - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
        have hr : 2 * Real.sqrt 2 * (18 / 19 ^ 2) = 2 * Real.sqrt 2 * 18 / 19 ^ 2 := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ u ^ 3)
    linarith
  exact ⟨hmono, lt_of_lt_of_le (antipodalH20_pos hu) hmono⟩

end DualSmaleAsymptotic
