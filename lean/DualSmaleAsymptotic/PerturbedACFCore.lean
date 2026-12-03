/-
  DualSmaleAsymptotic/PerturbedACFCore.lean

  Core algebraic and analytic theorems for Section 6 (v1.6 Wave-5 Perturbed 2D ACF,
  Theorem 6.6):
    1. Perturbed 2D ACF Koebe Algebra Identity (Theorem 6.6(3)):
         - Exact identity `(1 - ρ) ^ 2 / (1 + ρ) - (1 - 3 * ρ) = 4 * ρ ^ 2 / (1 + ρ) ≥ 0` (`ρ ≥ 0`).
         - Deduction: if `ρ ≥ 0` and `(1 - ρ) ^ 2 / (1 + ρ) ≤ 1 - δ`, then `δ / 3 ≤ ρ`.
         - Univalence-radius form: if `E ≥ 0`, `r_g > 0`, and `(1 - E / r_g) ^ 2 / (1 + E / r_g) ≤ 1 - δ`,
           then `(δ / 3) * r_g ≤ E`.
    2. Exact `K = 1` Sharp Constant (Theorem 6.6(4)):
         - Exact integral `∫ u in (0 : ℝ)..1, Real.exp (-x * u) = (1 - Real.exp (-x)) / x` (`x > 0`).
         - Elementary strict exponential inequality `1 + x < Real.exp x` and `0 < 1 - (1 + x) * Real.exp (-x)`
           for `x > 0`.
         - Exact derivative and strict monotonicity of `k1SharpFun x := 1 - (1 - Real.exp (-x)) / x`
           on `(0, ∞)`.
         - Strict lower bound `2 * Real.exp (-1 / 2) - 1 < 1 - (1 - Real.exp (-x)) / x` for `x > 1 / 2`.
         - Exact unit-disk equivalence `‖c‖ < 1 ↔ 1 / 2 < ((1 - c)⁻¹).re` (`c ≠ 1`).
    3. All-`K` Small-`S` Harmonic Sum Lower Bound & Finite-Radius 2D ACF Identity (Theorem 6.6(5)):
         - Exact algebraic deduction: if `0 ≤ S < 1`, `0 ≤ δ`, and `δ ≤ S / (1 - S)`,
           then `δ / (1 + δ) ≤ S`.
         - Exact finite-horizon Laplace perturbation integral
           `∫ t in (0 : ℝ)..T, Real.exp (-t) * (Real.exp (S * t) - 1) ≤ S / (1 - S)`.
         - Exact finite-radius 2D ACF integral identities for `J₁(α) = α - (1 / 2) * sin (2 * α)`
           and `J₂(α) = π - α + (1 / 2) * sin (2 * α)`:
             `J₁(α) + J₂(α) = π`, `J₁(α) * J₂(α) ≤ π ^ 2 / 4`,
             `∫ θ in (0 : ℝ)..α, 2 * sin θ ^ 2 = J₁(α)`,
             `∫ θ in α..π, 2 * sin θ ^ 2 = J₂(α)`.
-/

import DualSmaleAsymptotic.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Perturbed 2D ACF Koebe Algebra Identity (Theorem 6.6(3)) -/

/-- **Perturbed 2D ACF Koebe Algebra Identity** (Theorem 6.6(3)):
    For every `ρ ≥ 0`,
      `(1 - ρ) ^ 2 / (1 + ρ) - (1 - 3 * ρ) = 4 * ρ ^ 2 / (1 + ρ) ≥ 0`. -/
theorem koebe_perturbed_acf_identity {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 - ρ) ^ 2 / (1 + ρ) - (1 - 3 * ρ) = 4 * ρ ^ 2 / (1 + ρ) ∧
    0 ≤ 4 * ρ ^ 2 / (1 + ρ) := by
  have hden_pos : 0 < 1 + ρ := by linarith
  have hden_ne : 1 + ρ ≠ 0 := ne_of_gt hden_pos
  refine ⟨?_, div_nonneg (by positivity) (le_of_lt hden_pos)⟩
  apply mul_right_cancel₀ hden_ne
  have h1 : ((1 - ρ) ^ 2 / (1 + ρ)) * (1 + ρ) = (1 - ρ) ^ 2 := div_mul_cancel₀ _ hden_ne
  have h2 : (4 * ρ ^ 2 / (1 + ρ)) * (1 + ρ) = 4 * ρ ^ 2 := div_mul_cancel₀ _ hden_ne
  linear_combination h1 - h2

/-- **Perturbed 2D ACF Koebe Lower Bound** (Theorem 6.6(3)):
    If `ρ ≥ 0` and `(1 - ρ) ^ 2 / (1 + ρ) ≤ 1 - δ`, then `δ / 3 ≤ ρ`. -/
theorem koebe_perturbed_acf_lower_bound {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hle : (1 - ρ) ^ 2 / (1 + ρ) ≤ 1 - δ) :
    δ / 3 ≤ ρ := by
  have hid := koebe_perturbed_acf_identity hρ
  linarith [hid.1, hid.2]

/-- Univalence-radius form of Theorem 6.6(3):
    If `0 ≤ E`, `0 < r_g`, and `(1 - E / r_g) ^ 2 / (1 + E / r_g) ≤ 1 - δ`,
    then `(δ / 3) * r_g ≤ E`. -/
theorem perturbed_acf_critical_gap_bound {E r_g δ : ℝ}
    (hE : 0 ≤ E) (hr : 0 < r_g)
    (hkoebe : (1 - E / r_g) ^ 2 / (1 + E / r_g) ≤ 1 - δ) :
    (δ / 3) * r_g ≤ E := by
  have hρ := koebe_perturbed_acf_lower_bound (div_nonneg hE (le_of_lt hr)) hkoebe
  exact (le_div_iff₀ hr).mp hρ

/-! ### Part 2: Exact `K = 1` Sharp Constant (Theorem 6.6(4)) -/

/-- Exact exponential integral `∫ u in (0 : ℝ)..1, Real.exp (-x * u) = (1 - Real.exp (-x)) / x`
    for `x > 0` (Theorem 6.6(4)). -/
theorem integral_exp_neg_mul {x : ℝ} (hx : 0 < x) :
    ∫ u in (0 : ℝ)..1, Real.exp (-x * u) = (1 - Real.exp (-x)) / x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -(Real.exp (-x * s)) / x) (Real.exp (-x * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ => -x * s) (-x) u :=
      ((hasDerivAt_id' u).const_mul (-x)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-x * s)) (Real.exp (-x * u) * (-x)) u :=
      hlin.exp
    refine (hexp.neg.div_const x).congr_deriv ?_
    have hnum : -(Real.exp (-x * u) * (-x)) = Real.exp (-x * u) * x := by ring
    rw [hnum, mul_div_cancel_right₀ _ hx_ne]
  have hcont : Continuous (fun u : ℝ => Real.exp (-x * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

/-- Elementary strict exponential inequality `1 + x < Real.exp x` for `x > 0`,
    proved directly from `Real.add_one_le_exp (x / 2)`. -/
theorem one_add_lt_exp_of_pos {x : ℝ} (hx : 0 < x) :
    1 + x < Real.exp x := by
  have hhalf : 1 + x / 2 ≤ Real.exp (x / 2) := by
    have h := Real.add_one_le_exp (x / 2)
    linarith
  have hsq : (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hhalf 2
  have hexp_sq : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [hexp_sq] at hsq
  have hx2_pos : 0 < x ^ 2 / 4 := by positivity
  have hexp_id : (1 + x / 2) ^ 2 = 1 + x + x ^ 2 / 4 := by ring
  linarith

/-- Strict positivity `0 < 1 - (1 + x) * Real.exp (-x)` for `x > 0`. -/
theorem one_sub_one_add_mul_exp_neg_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 - (1 + x) * Real.exp (-x) := by
  have hlt : 1 + x < Real.exp x := one_add_lt_exp_of_pos hx
  have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-x))
  rw [Real.exp_neg, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))] at hmul
  rw [Real.exp_neg]
  linarith

/-- The `K = 1` sharp lower-bound profile function `k1SharpFun x = 1 - (1 - exp (-x)) / x`. -/
noncomputable def k1SharpFun (x : ℝ) : ℝ :=
  1 - (1 - Real.exp (-x)) / x

/-- Exact derivative of `k1SharpFun` for `x ≠ 0` (Theorem 6.6(4)):
    `d/dx (1 - (1 - exp (-x)) / x) = (1 - (1 + x) * exp (-x)) / x ^ 2`. -/
theorem hasDerivAt_k1SharpFun {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt k1SharpFun ((1 - (1 + x) * Real.exp (-x)) / x ^ 2) x := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_id' x).neg.exp
  have hnum : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hexp).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun s : ℝ => (1 - Real.exp (-s)) / s)
      ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
    hnum.div (hasDerivAt_id' x) hx
  unfold k1SharpFun
  exact ((hasDerivAt_const x (1 : ℝ)).sub hdiv).congr_deriv (by ring)

/-- Auxiliary monotonicity of `t ↦ 1 - (1 + t) * exp (-t)` on `[x₁, ∞)` (`x₁ > 0`). -/
private lemma one_sub_one_add_mul_exp_neg_mono {x₁ t : ℝ} (hx₁ : 0 < x₁) (hxt : x₁ ≤ t) :
    1 - (1 + x₁) * Real.exp (-x₁) ≤ 1 - (1 + t) * Real.exp (-t) := by
  let φ : ℝ → ℝ := fun s => 1 - (1 + s) * Real.exp (-s)
  have hderiv : ∀ s ∈ Set.uIcc x₁ t, HasDerivAt φ (s * Real.exp (-s)) s := by
    intro s _
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_id' s).neg.exp
    have hmul := h1.mul h2
    exact ((hasDerivAt_const s (1 : ℝ)).sub hmul).congr_deriv (by ring)
  have hcont : Continuous (fun s : ℝ => s * Real.exp (-s)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x₁ t)
  have hnn : 0 ≤ ∫ s in x₁..t, s * Real.exp (-s) := by
    refine intervalIntegral.integral_nonneg hxt ?_
    intro s hs
    exact mul_nonneg (by linarith [hs.1]) (le_of_lt (Real.exp_pos (-s)))
  dsimp only [φ] at hftc
  linarith

/-- **Strict Monotonicity of `k1SharpFun` on `(0, ∞)`** (Theorem 6.6(4)):
    If `0 < x₁ < x₂`, then `k1SharpFun x₁ < k1SharpFun x₂`. -/
theorem k1SharpFun_strictMonoOn {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (h12 : x₁ < x₂) :
    k1SharpFun x₁ < k1SharpFun x₂ := by
  have hx₂ : 0 < x₂ := lt_trans hx₁ h12
  have huicc : ∀ t ∈ Set.uIcc x₁ x₂, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt h12)] at ht
    linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc x₁ x₂,
      HasDerivAt k1SharpFun ((1 - (1 + t) * Real.exp (-t)) / t ^ 2) t :=
    fun t ht => hasDerivAt_k1SharpFun (ne_of_gt (huicc t ht))
  have hcont_num : Continuous (fun t : ℝ => 1 - (1 + t) * Real.exp (-t)) := by fun_prop
  have hcont_rhs : ContinuousOn (fun t : ℝ => (1 - (1 + t) * Real.exp (-t)) / t ^ 2)
      (Set.uIcc x₁ x₂) :=
    hcont_num.continuousOn.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (huicc t ht)))
  set c : ℝ := (1 - (1 + x₁) * Real.exp (-x₁)) / x₂ ^ 2
  have hc_pos : 0 < c := div_pos (one_sub_one_add_mul_exp_neg_pos hx₁) (sq_pos_of_pos hx₂)
  have hpt : ∀ t ∈ Set.Icc x₁ x₂, c ≤ (1 - (1 + t) * Real.exp (-t)) / t ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hnum_le : 1 - (1 + x₁) * Real.exp (-x₁) ≤ 1 - (1 + t) * Real.exp (-t) :=
      one_sub_one_add_mul_exp_neg_mono hx₁ ht.1
    have hnum_nn : 0 ≤ 1 - (1 + t) * Real.exp (-t) :=
      le_of_lt (one_sub_one_add_mul_exp_neg_pos ht_pos)
    have ht2_le : t ^ 2 ≤ x₂ ^ 2 := pow_le_pow_left₀ (le_of_lt ht_pos) ht.2 2
    have hstep1 : c ≤ (1 - (1 + t) * Real.exp (-t)) / x₂ ^ 2 :=
      div_le_div_of_nonneg_right hnum_le (sq_nonneg x₂)
    have hstep2 : (1 - (1 + t) * Real.exp (-t)) / x₂ ^ 2 ≤
        (1 - (1 + t) * Real.exp (-t)) / t ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hx₂) (sq_pos_of_pos ht_pos)]
      exact mul_le_mul_of_nonneg_left ht2_le hnum_nn
    exact le_trans hstep1 hstep2
  have hcont_c : Continuous (fun _ : ℝ => c) := continuous_const
  have hint_rhs : IntervalIntegrable (fun t : ℝ => (1 - (1 + t) * Real.exp (-t)) / t ^ 2)
      MeasureTheory.volume x₁ x₂ := hcont_rhs.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (le_of_lt h12)
    (hcont_c.intervalIntegrable x₁ x₂) hint_rhs hpt
  have hftc_rhs := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs
  have hftc_lhs : ∫ _t in x₁..x₂, c = c * x₂ - c * x₁ := by
    have hdc : ∀ t ∈ Set.uIcc x₁ x₂, HasDerivAt (fun s : ℝ => c * s) c t := fun t _ =>
      ((hasDerivAt_id' t).const_mul c).congr_deriv (by ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdc (hcont_c.intervalIntegrable x₁ x₂)
  have hpos : 0 < c * x₂ - c * x₁ := by
    rw [← mul_sub]
    exact mul_pos hc_pos (by linarith)
  linarith

/-- **Sharp `K = 1` Constant Lower Bound** (Theorem 6.6(4)):
    For every `x > 1 / 2`, `2 * Real.exp (-1 / 2) - 1 < 1 - (1 - Real.exp (-x)) / x`. -/
theorem k1SharpFun_gt_at_half {x : ℝ} (hx : (1 / 2 : ℝ) < x) :
    2 * Real.exp (-(1 / 2 : ℝ)) - 1 < 1 - (1 - Real.exp (-x)) / x := by
  have hmono := k1SharpFun_strictMonoOn (by norm_num : (0 : ℝ) < 1 / 2) hx
  have hhalf : k1SharpFun (1 / 2) = 2 * Real.exp (-(1 / 2 : ℝ)) - 1 := by
    unfold k1SharpFun
    ring
  unfold k1SharpFun at hmono
  linarith

/-- **Exact Unit-Disk Half-Plane Equivalence** (Theorem 6.6(4)):
    For every `c : ℂ` with `c ≠ 1`, `‖c‖ < 1 ↔ 1 / 2 < ((1 - c)⁻¹).re`. -/
theorem norm_lt_one_iff_half_lt_re_inv_one_sub {c : ℂ} (hc : c ≠ 1) :
    ‖c‖ < 1 ↔ (1 / 2 : ℝ) < ((1 - c)⁻¹).re := by
  have h1c_ne : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have h1c_sq_pos : 0 < ‖1 - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1c_ne)
  have h1c_sq_ne_c : ((‖1 - c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h1c_sq_pos
  have hmul_conj : (1 - c) * starRingEnd ℂ (1 - c) = ((‖1 - c‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hinv_eq : (1 - c)⁻¹ = starRingEnd ℂ (1 - c) / ((‖1 - c‖ ^ 2 : ℝ) : ℂ) := by
    rw [← one_div, div_eq_div_iff h1c_ne h1c_sq_ne_c, one_mul, mul_comm, hmul_conj]
  have hre_inv : ((1 - c)⁻¹).re = (1 - c.re) / ‖1 - c‖ ^ 2 := by
    rw [hinv_eq, Complex.div_ofReal_re, Complex.conj_re, Complex.sub_re, Complex.one_re]
  have hnorm_id : ‖1 - c‖ ^ 2 = 1 - 2 * c.re + ‖c‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub]
    ring
  rw [hre_inv, lt_div_iff₀ h1c_sq_pos, hnorm_id]
  constructor
  · intro hlt
    have hsq : ‖c‖ ^ 2 < 1 := by
      calc ‖c‖ ^ 2 = ‖c‖ * ‖c‖ := sq ‖c‖
        _ < 1 * 1 := mul_lt_mul'' hlt hlt (norm_nonneg c) (norm_nonneg c)
        _ = 1 := one_mul 1
    linarith
  · intro hre
    have hsq : ‖c‖ ^ 2 < 1 := by linarith
    refine lt_of_not_ge (fun hge => ?_)
    have : 1 ≤ ‖c‖ ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ‖c‖ * ‖c‖ := mul_le_mul hge hge zero_le_one (norm_nonneg c)
        _ = ‖c‖ ^ 2 := (sq ‖c‖).symm
    linarith

/-- Combined `K = 1` sharp bound for any `c ∈ 𝔻` (`‖c‖ < 1`):
    `2 * exp (-1 / 2) - 1 < 1 - ∫ u in 0..1, exp (-Re((1 - c)⁻¹) * u)`. -/
theorem k1_sharp_constant_of_norm_lt_one {c : ℂ} (hc : ‖c‖ < 1) :
    2 * Real.exp (-(1 / 2 : ℝ)) - 1 <
      1 - ∫ u in (0 : ℝ)..1, Real.exp (-((1 - c)⁻¹).re * u) := by
  have hc1 : c ≠ 1 := by
    intro h; rw [h, norm_one] at hc; linarith
  have hre : (1 / 2 : ℝ) < ((1 - c)⁻¹).re :=
    (norm_lt_one_iff_half_lt_re_inv_one_sub hc1).mp hc
  rw [integral_exp_neg_mul (by linarith : 0 < ((1 - c)⁻¹).re)]
  exact k1SharpFun_gt_at_half hre

/-! ### Part 3: All-`K` Small-`S` Harmonic Sum Bound & Finite-Radius 2D ACF Identity (Theorem 6.6(5)) -/

/-- **All-`K` Small-`S` Harmonic Sum Lower Bound** (Theorem 6.6(5)):
    If `0 ≤ S < 1`, `0 ≤ δ`, and `δ ≤ S / (1 - S)`, then `δ / (1 + δ) ≤ S`. -/
theorem small_S_harmonic_sum_lower_bound {S δ : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S < 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ S / (1 - S)) :
    δ / (1 + δ) ≤ S := by
  have h1mS : 0 < 1 - S := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have hmul : δ * (1 - S) ≤ S := (le_div_iff₀ h1mS).mp hδ
  have hrearr : δ ≤ S * (1 + δ) := by
    have hid : S * (1 + δ) - δ = S - δ * (1 - S) := by ring
    linarith
  exact (div_le_iff₀ h1pδ).mpr hrearr

/-- Exact finite-horizon Laplace perturbation integral used in Theorem 6.6(5):
    for `S < 1` and any `T : ℝ`,
      `∫ t in (0 : ℝ)..T, Real.exp (-t) * (Real.exp (S * t) - 1) =
        (1 - Real.exp (-(1 - S) * T)) / (1 - S) - (1 - Real.exp (-T))`. -/
theorem integral_exp_decay_perturbation {S : ℝ} (hS1 : S < 1) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-t) * (Real.exp (S * t) - 1) =
      (1 - Real.exp (-(1 - S) * T)) / (1 - S) - (1 - Real.exp (-T)) := by
  have h1mS_ne : 1 - S ≠ 0 := ne_of_gt (by linarith : 0 < 1 - S)
  let F : ℝ → ℝ := fun t => -(Real.exp (-(1 - S) * t)) / (1 - S) + Real.exp (-t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Real.exp (-t) * (Real.exp (S * t) - 1)) t := by
    intro t _
    have hlin1 : HasDerivAt (fun s : ℝ => -(1 - S) * s) (-(1 - S)) t :=
      ((hasDerivAt_id' t).const_mul (-(1 - S))).congr_deriv (by ring)
    have hpart1 : HasDerivAt (fun s : ℝ => -(Real.exp (-(1 - S) * s)) / (1 - S))
        (Real.exp (-(1 - S) * t)) t := by
      refine (hlin1.exp.neg.div_const (1 - S)).congr_deriv ?_
      have hnum : -(Real.exp (-(1 - S) * t) * -(1 - S)) = Real.exp (-(1 - S) * t) * (1 - S) := by
        ring
      rw [hnum, mul_div_cancel_right₀ _ h1mS_ne]
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
    have hpart2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
      hneg.exp.congr_deriv (by ring)
    refine (hpart1.add hpart2).congr_deriv ?_
    have hexp_mul : Real.exp (-t) * Real.exp (S * t) = Real.exp (-(1 - S) * t) := by
      rw [← Real.exp_add]
      congr 1; ring
    rw [mul_sub, mul_one, hexp_mul]
    ring
  have hcont : Continuous (fun t : ℝ => Real.exp (-t) * (Real.exp (S * t) - 1)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  dsimp only [F]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Uniform upper bound `∫ t in (0 : ℝ)..T, exp (-t) * (exp (S * t) - 1) ≤ S / (1 - S)`
    for all `0 ≤ S < 1` and `0 ≤ T` (Theorem 6.6(5)). -/
theorem integral_exp_decay_perturbation_le {S T : ℝ} (hS0 : 0 ≤ S) (hS1 : S < 1) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-t) * (Real.exp (S * t) - 1) ≤ S / (1 - S) := by
  rw [integral_exp_decay_perturbation hS1 T]
  have h1mS_pos : 0 < 1 - S := by linarith
  have h1mS_le : 1 - S ≤ 1 := by linarith
  have hexp_le : Real.exp (-T) ≤ Real.exp (-(1 - S) * T) := by
    apply Real.exp_le_exp.mpr
    have hST : 0 ≤ S * T := mul_nonneg hS0 hT
    have hid : -(1 - S) * T - (-T) = S * T := by ring
    linarith
  have hdiv_ge : Real.exp (-(1 - S) * T) ≤ Real.exp (-(1 - S) * T) / (1 - S) := by
    rw [le_div_iff₀ h1mS_pos]
    have h := mul_le_mul_of_nonneg_left h1mS_le (le_of_lt (Real.exp_pos (-(1 - S) * T)))
    rwa [mul_one] at h
  have hsplit : (1 - Real.exp (-(1 - S) * T)) / (1 - S) - (1 - Real.exp (-T)) =
      S / (1 - S) + (Real.exp (-T) - Real.exp (-(1 - S) * T) / (1 - S)) := by
    apply mul_right_cancel₀ (ne_of_gt h1mS_pos)
    have h1 : ((1 - Real.exp (-(1 - S) * T)) / (1 - S)) * (1 - S) =
        1 - Real.exp (-(1 - S) * T) := div_mul_cancel₀ _ (ne_of_gt h1mS_pos)
    have h2 : (S / (1 - S)) * (1 - S) = S := div_mul_cancel₀ _ (ne_of_gt h1mS_pos)
    have h3 : (Real.exp (-(1 - S) * T) / (1 - S)) * (1 - S) = Real.exp (-(1 - S) * T) :=
      div_mul_cancel₀ _ (ne_of_gt h1mS_pos)
    linear_combination h1 - h2 + h3
  linarith

/-- First finite-radius 2D ACF angular integral `J₁(α) = α - (1 / 2) * sin (2 * α)`. -/
noncomputable def finiteRadiusJ1 (α : ℝ) : ℝ :=
  α - (1 / 2 : ℝ) * Real.sin (2 * α)

/-- Second finite-radius 2D ACF angular integral `J₂(α) = π - α + (1 / 2) * sin (2 * α)`. -/
noncomputable def finiteRadiusJ2 (α : ℝ) : ℝ :=
  Real.pi - α + (1 / 2 : ℝ) * Real.sin (2 * α)

/-- **Exact Finite-Radius 2D ACF Sum Identity** (Theorem 6.6(5)):
    `J₁(α) + J₂(α) = π` for every `α : ℝ`. -/
theorem finiteRadiusJ1_add_J2 (α : ℝ) :
    finiteRadiusJ1 α + finiteRadiusJ2 α = Real.pi := by
  unfold finiteRadiusJ1 finiteRadiusJ2
  ring

/-- **Exact Finite-Radius 2D ACF AM–GM Product Bound** (Theorem 6.6(5)):
    `J₁(α) * J₂(α) ≤ π ^ 2 / 4` for every `α : ℝ`. -/
theorem finiteRadiusJ1_mul_J2_le (α : ℝ) :
    finiteRadiusJ1 α * finiteRadiusJ2 α ≤ Real.pi ^ 2 / 4 := by
  have hsum := finiteRadiusJ1_add_J2 α
  have hdiff : Real.pi ^ 2 / 4 - finiteRadiusJ1 α * finiteRadiusJ2 α =
      (finiteRadiusJ1 α - finiteRadiusJ2 α) ^ 2 / 4 := by
    rw [← hsum]; ring
  have hnn : 0 ≤ (finiteRadiusJ1 α - finiteRadiusJ2 α) ^ 2 / 4 := by positivity
  linarith

/-- Shared derivative for `θ ↦ θ - (1 / 2) * sin (2 * θ)` with derivative `2 * sin θ ^ 2`. -/
private lemma hasDerivAt_finiteRadiusJ1 (θ : ℝ) :
    HasDerivAt (fun s : ℝ => s - (1 / 2 : ℝ) * Real.sin (2 * s)) (2 * Real.sin θ ^ 2) θ := by
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 θ :=
    ((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ := h2.sin
  refine ((hasDerivAt_id' θ).sub (hsin.const_mul (1 / 2 : ℝ))).congr_deriv ?_
  have h2θ : 2 * θ = θ + θ := by ring
  rw [h2θ, Real.cos_add]
  have htrig := Real.cos_sq_add_sin_sq θ
  linear_combination -htrig

/-- Exact integral representation `∫ θ in (0 : ℝ)..α, 2 * sin θ ^ 2 = finiteRadiusJ1 α`. -/
theorem integral_two_sin_sq_eq_J1 (α : ℝ) :
    ∫ θ in (0 : ℝ)..α, 2 * Real.sin θ ^ 2 = finiteRadiusJ1 α := by
  have hcont : Continuous (fun θ : ℝ => 2 * Real.sin θ ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_finiteRadiusJ1 θ)
    (hcont.intervalIntegrable 0 α)]
  unfold finiteRadiusJ1
  simp [Real.sin_zero]

/-- Exact integral representation `∫ θ in α..π, 2 * sin θ ^ 2 = finiteRadiusJ2 α`. -/
theorem integral_two_sin_sq_eq_J2 (α : ℝ) :
    ∫ θ in α..Real.pi, 2 * Real.sin θ ^ 2 = finiteRadiusJ2 α := by
  have hcont : Continuous (fun θ : ℝ => 2 * Real.sin θ ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_finiteRadiusJ1 θ)
    (hcont.intervalIntegrable α Real.pi)]
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := by
    rw [show 2 * Real.pi = Real.pi + Real.pi by ring, Real.sin_add, Real.sin_pi]
    ring
  unfold finiteRadiusJ2
  rw [hsin2pi]
  ring

end DualSmaleAsymptotic
