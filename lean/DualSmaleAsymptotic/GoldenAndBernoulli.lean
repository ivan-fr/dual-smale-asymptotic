/-
  DualSmaleAsymptotic/GoldenAndBernoulli.lean

  Exact analytic inequalities for Section 6 of the Asymptotic Dual Smale Mean Value Conjecture:
    1. Exact Golden Inequality (Lemma 6.2(1)):
         for every `w : ℂ` with `w ≠ 0` and `w ≠ 1`,
           `‖w‖ ^ 2 * Real.log ‖1 - (1 : ℂ) / w‖ - (1 / 2 : ℝ) ≤ -w.re`.
    2. Exact Log-Square Bound (Lemma 6.2(2)):
         for every `x : ℝ` with `0 < x` and `x ≤ 1`,
           `x ^ 2 * Real.log (3 / x) ≤ Real.log 3`.
    3. 2-Line Exact Real-Positive Bernoulli Bound (Theorem 6.5(2)):
         - Pointwise Bernoulli via weighted AM–GM:
             for `0 ≤ w ≤ 1` and `0 ≤ t ≤ 1`, `(1 - t) ^ w ≤ 1 - w * t`.
         - Finite product bound:
             for `w : Fin m → ℝ` with `∀ k, 0 < w k ∧ w k ≤ 1`, `D = ∑ k, w k`,
             and `t ∈ [0, 1]`, `(1 - t) ^ D ≤ ∏ k, (1 - w k * t)`.
         - Exact integral evaluation and lower bound:
             `∫ t in (0 : ℝ)..1, (1 - t) ^ D = 1 / (1 + D)`, hence
             `(n : ℝ) / (1 + D) ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1, ∏ k, (1 - w k * t)`.
-/

import DualSmaleAsymptotic.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Exact Golden Inequality (Lemma 6.2(1)) -/

/-- Elementary logarithm upper bound `log y ≤ y - 1` for `y > 0`, derived directly
    from `Real.add_one_le_exp`. -/
private lemma log_le_sub_one_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (Real.log y)
  rw [Real.exp_log hy] at h
  linarith

/-- **Exact Golden Inequality** (Lemma 6.2(1)):
    For every `w : ℂ` with `w ≠ 0` and `w ≠ 1`,
      `‖w‖ ^ 2 * Real.log ‖1 - (1 : ℂ) / w‖ - (1 / 2 : ℝ) ≤ -w.re`. -/
theorem golden_inequality {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ‖w‖ ^ 2 * Real.log ‖1 - (1 : ℂ) / w‖ - (1 / 2 : ℝ) ≤ -w.re := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
  have hsub : (1 : ℂ) - (1 : ℂ) / w = (w - 1) / w := by
    rw [sub_div, div_self hw0]
  have h1w_pos : 0 < ‖(1 : ℂ) - (1 : ℂ) / w‖ := by
    rw [hsub, norm_div]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw1)) hw_pos
  have h1w_sq : ‖(1 : ℂ) - (1 : ℂ) / w‖ ^ 2 = ‖w - 1‖ ^ 2 / ‖w‖ ^ 2 := by
    rw [hsub, norm_div, div_pow]
  have hw1_sq : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re + 1 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    ring
  have hlog_sq : Real.log (‖(1 : ℂ) - (1 : ℂ) / w‖ ^ 2) ≤ ‖(1 : ℂ) - (1 : ℂ) / w‖ ^ 2 - 1 :=
    log_le_sub_one_pos (sq_pos_of_pos h1w_pos)
  rw [sq, Real.log_mul (ne_of_gt h1w_pos) (ne_of_gt h1w_pos), ← sq, h1w_sq] at hlog_sq
  have hmul := mul_le_mul_of_nonneg_left hlog_sq (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 / 2)
  have hlhs : (‖w‖ ^ 2 / 2) * (Real.log ‖(1 : ℂ) - (1 : ℂ) / w‖ + Real.log ‖(1 : ℂ) - (1 : ℂ) / w‖) =
      ‖w‖ ^ 2 * Real.log ‖(1 : ℂ) - (1 : ℂ) / w‖ := by ring
  have hrhs : (‖w‖ ^ 2 / 2) * (‖w - 1‖ ^ 2 / ‖w‖ ^ 2 - 1) = (1 / 2 : ℝ) - w.re := by
    rw [hw1_sq]
    have hnum : ((‖w‖ ^ 2 - 2 * w.re + 1) / ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2 = 1 - 2 * w.re := by
      rw [sub_mul, div_mul_cancel₀ _ hw_sq_ne, one_mul]
      ring
    have hmul_eq : (‖w‖ ^ 2 / 2) * ((‖w‖ ^ 2 - 2 * w.re + 1) / ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2 =
        ((1 / 2 : ℝ) - w.re) * ‖w‖ ^ 2 := by
      calc (‖w‖ ^ 2 / 2) * ((‖w‖ ^ 2 - 2 * w.re + 1) / ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2
          = (‖w‖ ^ 2 / 2) * (((‖w‖ ^ 2 - 2 * w.re + 1) / ‖w‖ ^ 2 - 1) * ‖w‖ ^ 2) := by ring
        _ = (‖w‖ ^ 2 / 2) * (1 - 2 * w.re) := by rw [hnum]
        _ = ((1 / 2 : ℝ) - w.re) * ‖w‖ ^ 2 := by ring
    exact mul_right_cancel₀ hw_sq_ne hmul_eq
  linarith

/-! ### Part 2: Exact Log-Square Bound (Lemma 6.2(2)) -/

/-- Elementary lower bound `1 / 2 ≤ Real.log 3`, proved via `Real.add_one_le_exp (-1 / 2)`. -/
lemma half_le_log_three : (1 / 2 : ℝ) ≤ Real.log 3 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  rw [Real.exp_neg] at hexp_neg
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hexp_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_neg (le_of_lt hexp_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hmul
    linarith
  have hexp_le_three : Real.exp (1 / 2 : ℝ) ≤ 3 := by linarith
  have hlog := Real.log_le_log hexp_pos hexp_le_three
  rwa [Real.log_exp] at hlog

/-- **Exact Log-Square Bound** (Lemma 6.2(2)):
    For every `x : ℝ` with `0 < x` and `x ≤ 1`,
      `x ^ 2 * Real.log (3 / x) ≤ Real.log 3`. -/
theorem log_square_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ 2 * Real.log (3 / x) ≤ Real.log 3 := by
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx_sq_ne : x ^ 2 ≠ 0 := ne_of_gt hx_sq_pos
  have hlog_inv : Real.log ((x ^ 2)⁻¹) ≤ (x ^ 2)⁻¹ - 1 :=
    log_le_sub_one_pos (inv_pos.mpr hx_sq_pos)
  rw [Real.log_inv, sq, Real.log_mul (ne_of_gt hx0) (ne_of_gt hx0), ← sq] at hlog_inv
  have hmul := mul_le_mul_of_nonneg_left hlog_inv (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)
  have hlhs : (x ^ 2 / 2) * -(Real.log x + Real.log x) = -(x ^ 2 * Real.log x) := by ring
  have hrhs : (x ^ 2 / 2) * ((x ^ 2)⁻¹ - 1) = (1 - x ^ 2) / 2 := by
    rw [mul_sub, mul_one]
    have hinv : (x ^ 2 / 2) * (x ^ 2)⁻¹ = 1 / 2 := by
      have h1 : (x ^ 2 / 2) * (x ^ 2)⁻¹ = (x ^ 2 * (x ^ 2)⁻¹) / 2 := by ring
      rw [h1, mul_inv_cancel₀ hx_sq_ne]
    rw [hinv]
    ring
  have hneg_log : -(x ^ 2 * Real.log x) ≤ (1 - x ^ 2) / 2 := by linarith
  have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hhalf_le : (1 - x ^ 2) / 2 ≤ (1 - x ^ 2) * Real.log 3 := by
    have h1 := mul_le_mul_of_nonneg_left half_le_log_three h1mx2_nn
    linarith
  have hdiv : Real.log (3 / x) = Real.log 3 - Real.log x :=
    Real.log_div (by norm_num) (ne_of_gt hx0)
  rw [hdiv]
  nlinarith

/-! ### Part 3: 2-Line Exact Real-Positive Bernoulli Bound (Theorem 6.5(2)) -/

/-- **Pointwise Bernoulli Inequality** (via 2-term weighted AM–GM):
    For `0 ≤ w ≤ 1` and `0 ≤ t ≤ 1`, `(1 - t) ^ w ≤ 1 - w * t`. -/
theorem bernoulli_rpow_le {w t : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ w ≤ 1 - w * t := by
  let wt : Fin 2 → ℝ := fun i => if i = 0 then w else 1 - w
  let f : Fin 2 → ℝ := fun i => if i = 0 then 1 - t else 1
  have hwt_nn : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ wt k := by
    intro k _; dsimp only [wt]; split_ifs <;> linarith
  have hf_nn : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f k := by
    intro k _; dsimp only [f]; split_ifs <;> linarith
  have h0 : (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) := by decide
  have h1 : (Fin.last 1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have hwt_sum : ∑ k : Fin 2, wt k = 1 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
    dsimp only [wt]
    rw [h0, if_pos rfl, if_neg h1]
    ring
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ wt f hwt_nn hwt_sum hf_nn
  have hlhs : ∏ k : Fin 2, (f k) ^ (wt k) = (1 - t) ^ w := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
    dsimp only [f, wt]
    rw [h0, if_pos rfl, if_neg h1, Real.one_rpow, mul_one]
  have hrhs : ∑ k : Fin 2, wt k * f k = 1 - w * t := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
    dsimp only [f, wt]
    rw [h0, if_pos rfl, if_neg h1]
    ring
  rw [hlhs, hrhs] at hamgm
  exact hamgm

private lemma prod_le_prod_real_gb {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ k ∈ s, 0 ≤ f k) (hfg : ∀ k ∈ s, f k ≤ g k) :
    ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hfs : 0 ≤ ∏ k ∈ s, f k :=
      Finset.prod_nonneg (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hih : ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k :=
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
         (fun k hk => hfg k (Finset.mem_insert_of_mem hk))
    exact mul_le_mul hfga hih hfs hga

private lemma rpow_sum_eq_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {x : ℝ} (hx : 0 < x) (a : ι → ℝ) :
    x ^ (∑ k ∈ s, a k) = ∏ k ∈ s, x ^ (a k) := by
  induction s using Finset.induction_on with
  | empty => simp [Real.rpow_zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.rpow_add hx, ih]

/-- **Product Bernoulli Lower Bound** (Theorem 6.5(2)):
    For `w : Fin m → ℝ` with `∀ k, 0 < w k ∧ w k ≤ 1` and `D = ∑ k, w k`,
    for every `t ∈ [0, 1]`, `(1 - t) ^ D ≤ ∏ k, (1 - w k * t)`. -/
theorem bernoulli_prod_lower_bound {m : ℕ} (w : Fin m → ℝ)
    (hw : ∀ k : Fin m, 0 < w k ∧ w k ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ (∑ k : Fin m, w k) ≤ ∏ k : Fin m, (1 - w k * t) := by
  by_cases ht_eq : t = 1
  · subst ht_eq
    rw [sub_self]
    by_cases hm : m = 0
    · subst hm
      simp [Real.rpow_zero]
    · have hD_pos : 0 < ∑ k : Fin m, w k := by
        have h0 : (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) :=
          Finset.mem_univ _
        have hsum_ge := Finset.single_le_sum (fun k _ => le_of_lt (hw k).1) h0
        linarith [(hw ⟨0, Nat.pos_of_ne_zero hm⟩).1]
      rw [Real.zero_rpow (ne_of_gt hD_pos)]
      apply Finset.prod_nonneg
      intro k _
      have := (hw k).2
      linarith
  · have h1mt_pos : 0 < 1 - t := by
      have : t < 1 := lt_of_le_of_ne ht1 ht_eq
      linarith
    rw [rpow_sum_eq_prod_rpow Finset.univ h1mt_pos w]
    exact prod_le_prod_real_gb Finset.univ
      (fun k => (1 - t) ^ (w k)) (fun k => 1 - w k * t)
      (fun k _ => Real.rpow_nonneg (le_of_lt h1mt_pos) (w k))
      (fun k _ => bernoulli_rpow_le (le_of_lt (hw k).1) (hw k).2 ht0 ht1)

/-- Exact closed-form integral `∫ t in (0 : ℝ)..1, (1 - t) ^ D = 1 / (1 + D)` for `0 ≤ D`. -/
theorem integral_one_sub_rpow {D : ℝ} (hD : 0 ≤ D) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ D = 1 / (1 + D) := by
  have hD1_pos : 0 < D + 1 := by linarith
  have hD1_ne : D + 1 ≠ 0 := ne_of_gt hD1_pos
  let F : ℝ → ℝ := fun s => -((1 - s) ^ (D + 1)) / (D + 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) ^ D) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hpow0 : HasDerivAt (fun x : ℝ => x ^ (D + 1))
        ((D + 1) * (1 - t) ^ ((D + 1) - 1)) (1 - t) :=
      Real.hasDerivAt_rpow_const (Or.inr (by linarith : (1 : ℝ) ≤ D + 1))
    have hrpow : HasDerivAt (fun s : ℝ => (1 - s) ^ (D + 1))
        ((D + 1) * (1 - t) ^ ((D + 1) - 1) * (-1)) t :=
      hpow0.comp t hlin
    have hF : HasDerivAt F (-((D + 1) * (1 - t) ^ ((D + 1) - 1) * (-1)) / (D + 1)) t :=
      hrpow.neg.div_const (D + 1)
    refine hF.congr_deriv ?_
    rw [add_sub_cancel_right]
    have hnum : -((D + 1) * (1 - t) ^ D * (-1)) = (1 - t) ^ D * (D + 1) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hD1_ne]
  have hcont : Continuous (fun t : ℝ => (1 - t) ^ D) :=
    (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hD)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [hftc]
  dsimp only [F]
  rw [sub_self, Real.zero_rpow hD1_ne, neg_zero, zero_div, sub_zero, Real.one_rpow]
  ring

/-- **2-Line Exact Real-Positive Bernoulli Integral Bound** (Theorem 6.5(2)):
    For `w : Fin (n - 1) → ℝ` with `∀ k, 0 < w k ∧ w k ≤ 1` and `D = ∑ k, w k`,
      `(n : ℝ) / (1 + D) ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1, ∏ k, (1 - w k * t)`. -/
theorem real_positive_bernoulli_bound {n : ℕ} (w : Fin (n - 1) → ℝ)
    (hw : ∀ k : Fin (n - 1), 0 < w k ∧ w k ≤ 1) :
    let D : ℝ := ∑ k : Fin (n - 1), w k
    (n : ℝ) / (1 + D) ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1, ∏ k : Fin (n - 1), (1 - w k * t) := by
  intro D
  have hD_nn : 0 ≤ D := Finset.sum_nonneg (fun k _ => le_of_lt (hw k).1)
  have hcont_lhs : Continuous (fun t : ℝ => (1 - t) ^ D) :=
    (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hD_nn)
  have hcont_rhs : Continuous (fun t : ℝ => ∏ k : Fin (n - 1), (1 - w k * t)) :=
    continuous_finset_prod Finset.univ
      (fun k _ => continuous_const.sub (continuous_const.mul continuous_id))
  have hmono : ∫ t in (0 : ℝ)..1, (1 - t) ^ D ≤
      ∫ t in (0 : ℝ)..1, ∏ k : Fin (n - 1), (1 - w k * t) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1)
      (fun t ht => bernoulli_prod_lower_bound w hw ht.1 ht.2)
  rw [integral_one_sub_rpow hD_nn] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)
  rwa [mul_one_div] at hmul

/-- Strict `> 1` corollary of the Real-Positive Bernoulli Bound whenever `1 + D < n`. -/
theorem real_positive_bernoulli_gt_one {n : ℕ} (w : Fin (n - 1) → ℝ)
    (hw : ∀ k : Fin (n - 1), 0 < w k ∧ w k ≤ 1)
    (hD_lt : 1 + ∑ k : Fin (n - 1), w k < (n : ℝ)) :
    1 < (n : ℝ) * ∫ t in (0 : ℝ)..1, ∏ k : Fin (n - 1), (1 - w k * t) := by
  have hD_nn : 0 ≤ ∑ k : Fin (n - 1), w k := Finset.sum_nonneg (fun k _ => le_of_lt (hw k).1)
  have hden_pos : 0 < 1 + ∑ k : Fin (n - 1), w k := by linarith
  have hgt : 1 < (n : ℝ) / (1 + ∑ k : Fin (n - 1), w k) := (one_lt_div hden_pos).mpr hD_lt
  have hbound := real_positive_bernoulli_bound w hw
  dsimp only at hbound
  exact lt_of_lt_of_le hgt hbound

end DualSmaleAsymptotic
