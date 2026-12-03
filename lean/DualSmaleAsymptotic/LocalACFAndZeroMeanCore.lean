/-
  DualSmaleAsymptotic/LocalACFAndZeroMeanCore.lean

  Pure-kernel Lean 4.36.0 formalization of Report 32 Parts II & III (Wave-11 Final δ₀ v2.0 Endgame,
  Theorems W11-2A, W11-2D, W11-3A, W11-3B, & W11-3C):
    1. Theorem W11-2A — Local 2D ACF Constant & Koebe Growth Threshold:
         - Conjugate product `(5 - 2√6) * (5 + 2√6) = 1`, `0 < 5 - 2√6`, `5 + 2√6 < 10`.
         - Exact Koebe Growth quadratic threshold: `u ∈ (0, 1)` and `1 / 8 ≤ u / (1 - u) ^ 2`
           force `5 - 2√6 ≤ u` and `(5 + 2√6)⁻¹ ≤ u`.
         - Pure-kernel Taylor proof of `Real.log (5 + 2√6) < 23 / 10` (via `(exp (23 / 50)) ^ 5`)
           and the exact Local 2D ACF constant bound
           `4 * 256 * 144 * (Real.log (5 + 2√6)) ^ 2 < 30 ^ 4`.
         - Exact fourth-root Caccioppoli extraction `D ≤ 30 * √M₂` and Local 2D ACF trapping
           contradiction once `14400 * M₂ < R₀ ^ 2 * exp (6 * K)`.
    2. Theorem W11-2D — LHP Explosion Concavity & Universal `K / (K_- + 1) ≥ 1 / 2`:
         - Universal `1 / 2 ≤ K / (K_- + 1)` for `1 ≤ K_- ≤ K`.
         - Quantitative FTC positivity `(x - 1) ^ 2 / (2 * x) ≤ x - 1 - log x` and `0 < x - 1 - log x`
           for all `x > 1`.
         - Exact maximum value `lhpConcave b₁ Km (1 - Km / b₁) = (x - 1 - log x) * Km > 0`,
           exact quadratic lower envelope on `[0, 1 - Km / b₁]` (via `log_one_add_ge_sub_half_sq`),
           and integrated exponential explosion lower bound over `[s_* - √Km / b₁, s_*]`.
    3. Theorem W11-3A — Twin 100%-Sharp Zero-Mean Derivative & Phase Inequalities:
         - Exact chord concavity inequality for `log (1 - x)` on `[-t, t]` via two-integral FTC.
         - Finite zero-mean sum inequality `(m / 2) * log (1 - t ^ 2) ≤ ∑ log (1 - x_k)` and
           full complex 100%-sharp derivative modulus theorem
           `(1 - ‖z‖ ^ 2) ^ m ≤ ∏ k, ‖1 - w k * z‖ ^ 2 = ‖∏ k, (1 - w k * z)‖ ^ 2`.
         - Quantitative FTC arctangent bounds `arctan u < u` and `u / (1 + u ^ 2) < arctan u` for
           `u > 0`, yielding the supporting-hyperplane second-derivative negativities
           `h''(θ₁) < 0` and `h''(θ₁ + π) < 0`.
    4. Theorem W11-3B — `U₃ = 2` Exact Integral & Lock 3 / Carathéodory Certificates:
         - Exact `3 * ∫ t in 0..1, (1 - t ^ 2) = 2`, bounded-aspect-ratio zero-mean closure
           (`L / ζ₀ < 2 → M_n > 1`), Master Lock 3 `n = 15` crossing certificate (`4 ^ 15 < (9 / 2) ^ 14`)
           + exact `n = 13` odd-degree floor (`(4096 / 924) ^ 12 < 4 ^ 13`), and Carathéodory `n = 6`
           crossing certificate (`4 ^ 6 < 27 * (14 / 5) ^ 5` and `1 < (√3 / 4) * U ^ (5 / 6)`).
    5. Theorem W11-3C — 3-Line Induction Lemma & Unconditional All-`P` Zero-Mean Closure (`n = 3..7`):
         - Recursive `zeroMeanF m r` with exact erase-sum representation and 3-line induction proof
           `zeroMeanF m r ≤ 1 - ∏ k, r k ^ 2` for all `r k ∈ [0, 1]`.
         - Exact `elemSym m w m` & `elemSym m w (m - 1)` characterizations and the full complex
           theorem `‖elemSym m w (m - 1) + elemSym m w m‖ ≤ 1 - ‖elemSym m w m‖ ^ 2 ≤ 1` whenever
           `∑ w_j = -1` and `∀ j, ‖w_j‖ ≤ 1`.
         - Exact `n = 7` quadratic maximum identity `17 / 294 - ((1 - u ^ 2) / 30 + 2 u / 35) =
           (7 u - 6) ^ 2 / 1470 ≥ 0`, and explicit unconditional all-`P` zero-mean closure bounds
           for `n = 3, 4, 5, 6, 7` (`2`, `7 / 3`, `9 / 4`, `21 / 10`, `178 / 105 > 1`).
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.RealAndKStarCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Helpers -/

/-- Degree-3 Taylor lower bound `1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x` for `x ≥ 0`,
    proved via iterated FTC using `Real.hasDerivAt_exp`. -/
private lemma acf_exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2))
          (Real.exp t - (1 + t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      have hp := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp t])
    have h0 : Real.exp (0 : ℝ) - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2) = 0 := by simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
        (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    have hp := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq).add hcu
    exact (hexp.sub hp).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2)) := by fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp t - (1 + t + t ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => by linarith [h2 t ht.1])
  have h0 : Real.exp (0 : ℝ) - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6) = 0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

private lemma acf_exp_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    Real.exp (∑ k ∈ s, f k) = ∏ k ∈ s, Real.exp (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [Real.exp_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.exp_add, ih]

private lemma acf_prod_erase_last {α : Type*} [CommMonoid α] (m : ℕ) (f : Fin (m + 1) → α) :
    ∏ k ∈ Finset.univ.erase (Fin.last m), f k = ∏ i : Fin m, f i.castSucc := by
  have hset : (Finset.univ.erase (Fin.last m) : Finset (Fin (m + 1))) =
      Finset.univ.image Fin.castSucc := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · constructor
      · intro h
        exact absurd rfl (Finset.mem_erase.mp h).1
      · intro h
        rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        exact absurd hi (Fin.castSucc_ne_last i)
    · intro i
      constructor
      · intro _
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · intro _
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
  rw [hset, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective m h)]

private lemma acf_prod_erase_castSucc {α : Type*} [CommMonoid α] (m : ℕ)
    (f : Fin (m + 1) → α) (i : Fin m) :
    ∏ k ∈ Finset.univ.erase i.castSucc, f k =
      f (Fin.last m) * ∏ l ∈ Finset.univ.erase i, f l.castSucc := by
  have hnotmem : Fin.last m ∉ (Finset.univ.erase i).image Fin.castSucc := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨l, _, hl⟩
    exact Fin.castSucc_ne_last l hl
  have hset : (Finset.univ.erase i.castSucc : Finset (Fin (m + 1))) =
      insert (Fin.last m) ((Finset.univ.erase i).image Fin.castSucc) := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · constructor
      · intro _
        exact Finset.mem_insert_self _ _
      · intro _
        exact Finset.mem_erase.mpr ⟨Ne.symm (Fin.castSucc_ne_last i), Finset.mem_univ _⟩
    · intro l
      constructor
      · intro h
        have hne : l.castSucc ≠ i.castSucc := (Finset.mem_erase.mp h).1
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, ?_, rfl⟩)
        exact Finset.mem_erase.mpr ⟨fun heq => hne (by rw [heq]), Finset.mem_univ l⟩
      · intro h
        rcases Finset.mem_insert.mp h with hlast | himg
        · exact absurd hlast (Fin.castSucc_ne_last l)
        · rcases Finset.mem_image.mp himg with ⟨a, ha, heq⟩
          have hal : a = l := Fin.castSucc_injective m heq
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hli
          exact (Finset.mem_erase.mp ha).1 (hal.trans (Fin.castSucc_injective m hli))
  rw [hset, Finset.prod_insert hnotmem,
    Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective m h)]

private lemma acf_star_mul_self (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

private lemma acf_mul_prod_erase {α : Type*} [CommMonoid α] {m : ℕ}
    (f : Fin m → α) (j : Fin m) :
    f j * ∏ k ∈ Finset.univ.erase j, f k = ∏ k : Fin m, f k :=
  Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)

private lemma acf_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hf1 : ∀ k ∈ s, f k ≤ 1) :
    ∏ k ∈ s, f k ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a t)
    have hft0 : 0 ≤ ∏ k ∈ t, f k :=
      Finset.prod_nonneg (fun k hk => hf0 k (Finset.mem_insert_of_mem hk))
    have hft1 : ∏ k ∈ t, f k ≤ 1 :=
      ih (fun k hk => hf0 k (Finset.mem_insert_of_mem hk))
         (fun k hk => hf1 k (Finset.mem_insert_of_mem hk))
    calc f a * ∏ k ∈ t, f k ≤ 1 * 1 := mul_le_mul hfa1 hft1 hft0 (by norm_num)
      _ = 1 := one_mul 1

private lemma acf_inv_le_inv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  have h1 : b⁻¹ * (a * b) = a := by
    calc b⁻¹ * (a * b) = (b⁻¹ * b) * a := by ring
      _ = 1 * a := by rw [inv_mul_cancel₀ (ne_of_gt hb)]
      _ = a := one_mul a
  have h2 : a⁻¹ * (a * b) = b := by
    calc a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring
      _ = 1 * b := by rw [inv_mul_cancel₀ (ne_of_gt ha)]
      _ = b := one_mul b
  exact le_of_mul_le_mul_right (by linarith) (mul_pos ha hb)

private lemma acf_norm_sub_ge (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := by
  have htri : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a - b) + b‖ := by congr 1; ring
      _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
  linarith

/-! ### Part 1: Theorem W11-2A — Local 2D ACF Constant & Koebe Growth Threshold -/

/-- **Koebe Growth Conjugate Product & Bounds** (Report 32, Theorem W11-2A):
    `(5 - 2√6) * (5 + 2√6) = 1`, `0 < 5 - 2√6`, and `5 + 2√6 < 10`. -/
theorem koebe_growth_conjugate_product :
    (5 - 2 * Real.sqrt 6) * (5 + 2 * Real.sqrt 6) = 1 ∧
    0 < 5 - 2 * Real.sqrt 6 ∧
    5 + 2 * Real.sqrt 6 < 10 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hprod : (5 - 2 * Real.sqrt 6) * (5 + 2 * Real.sqrt 6) = 1 := by
    calc (5 - 2 * Real.sqrt 6) * (5 + 2 * Real.sqrt 6)
        = 25 - 4 * Real.sqrt 6 ^ 2 := by ring
      _ = 25 - 4 * 6 := by rw [hsq6]
      _ = 1 := by norm_num
  have hsqrt_lt : Real.sqrt 6 < 5 / 2 := by
    have hsq : (6 : ℝ) < (5 / 2 : ℝ) ^ 2 := by norm_num
    have hlt := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at hlt
  exact ⟨hprod, by linarith, by linarith⟩

/-- **Exact Koebe Growth Quadratic Threshold** (Report 32, Theorem W11-2A):
    For every `u ∈ (0, 1)` satisfying `1 / 8 ≤ u / (1 - u) ^ 2`,
      `5 - 2 * Real.sqrt 6 ≤ u` and `(5 + 2 * Real.sqrt 6)⁻¹ ≤ u`. -/
theorem koebe_growth_threshold_lower_bound {u : ℝ} (_hu0 : 0 < u) (hu1 : u < 1)
    (hkoebe : (1 / 8 : ℝ) ≤ u / (1 - u) ^ 2) :
    5 - 2 * Real.sqrt 6 ≤ u ∧ (5 + 2 * Real.sqrt 6)⁻¹ ≤ u := by
  have h1mu_pos : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul := (le_div_iff₀ h1mu_pos).mp hkoebe
  have hquad : u ^ 2 - 10 * u + 1 ≤ 0 := by linarith
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hfac : (u - (5 - 2 * Real.sqrt 6)) * (u - (5 + 2 * Real.sqrt 6)) =
      u ^ 2 - 10 * u + 1 := by
    calc (u - (5 - 2 * Real.sqrt 6)) * (u - (5 + 2 * Real.sqrt 6))
        = u ^ 2 - 10 * u + (25 - 4 * Real.sqrt 6 ^ 2) := by ring
      _ = u ^ 2 - 10 * u + (25 - 4 * 6) := by rw [hsq6]
      _ = u ^ 2 - 10 * u + 1 := by ring
  have hprod_le : (u - (5 - 2 * Real.sqrt 6)) * (u - (5 + 2 * Real.sqrt 6)) ≤ 0 := by
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hneg : u - (5 + 2 * Real.sqrt 6) < 0 := by linarith
  have hge : 5 - 2 * Real.sqrt 6 ≤ u := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (u - (5 - 2 * Real.sqrt 6)) * (u - (5 + 2 * Real.sqrt 6)) :=
      mul_pos_of_neg_of_neg (by linarith) hneg
    linarith
  have hinv_eq : (5 + 2 * Real.sqrt 6)⁻¹ = 5 - 2 * Real.sqrt 6 := by
    have hpos : 0 < 5 + 2 * Real.sqrt 6 := by linarith
    apply mul_right_cancel₀ (ne_of_gt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos), koebe_growth_conjugate_product.1]
  exact ⟨hge, by rw [hinv_eq]; exact hge⟩

/-- **Certified Upper Bound `Real.log (5 + 2√6) < 23 / 10`** (Report 32, Theorem W11-2A):
    Proved purely in-kernel via `5 + 2√6 < 99 / 10 < (1 + x + x ^ 2 / 2 + x ^ 3 / 6) ^ 5 ≤ exp (23 / 10)`
    at `x = 23 / 50`. -/
theorem log_five_add_two_sqrt_six_lt :
    Real.log (5 + 2 * Real.sqrt 6) < 23 / 10 := by
  have hsqrt6 : Real.sqrt 6 < 245 / 100 := by
    have hsq : (6 : ℝ) < (245 / 100 : ℝ) ^ 2 := by norm_num
    have hlt := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)] at hlt
  have hlt99 : 5 + 2 * Real.sqrt 6 < 99 / 10 := by linarith
  have ht3 : 1 + (23 / 50 : ℝ) + (23 / 50 : ℝ) ^ 2 / 2 + (23 / 50 : ℝ) ^ 3 / 6 ≤
      Real.exp (23 / 50) := acf_exp_taylor3_le (by norm_num)
  have hpow5 : (1 + (23 / 50 : ℝ) + (23 / 50 : ℝ) ^ 2 / 2 + (23 / 50 : ℝ) ^ 3 / 6) ^ 5 ≤
      (Real.exp (23 / 50)) ^ 5 := pow_le_pow_left₀ (by norm_num) ht3 5
  have hexp5 : (Real.exp (23 / 50 : ℝ)) ^ 5 = Real.exp (23 / 10 : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hnum : (99 / 10 : ℝ) <
      (1 + (23 / 50 : ℝ) + (23 / 50 : ℝ) ^ 2 / 2 + (23 / 50 : ℝ) ^ 3 / 6) ^ 5 := by norm_num
  have hexp_gt : 5 + 2 * Real.sqrt 6 < Real.exp (23 / 10) := by linarith
  have hpos : 0 < 5 + 2 * Real.sqrt 6 := by
    have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    linarith
  have hlog := Real.log_lt_log hpos hexp_gt
  rwa [Real.log_exp] at hlog

/-- **Exact Local 2D ACF Constant Bracket `C_loc ^ 4 < 30 ^ 4`** (Report 32, Theorem W11-2A):
    `4 * 256 * 144 * (Real.log (5 + 2√6)) ^ 2 < 30 ^ 4`. -/
theorem local_acf_const_fourth_pow_lt :
    (4 : ℝ) * 256 * 144 * (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 < (30 : ℝ) ^ 4 := by
  have hlog_nn : 0 ≤ Real.log (5 + 2 * Real.sqrt 6) := by
    have hge1 : (1 : ℝ) ≤ 5 + 2 * Real.sqrt 6 := by
      have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
      linarith
    have h := Real.log_le_log zero_lt_one hge1
    rwa [Real.log_one] at h
  have hlog_lt : Real.log (5 + 2 * Real.sqrt 6) < 23 / 10 := log_five_add_two_sqrt_six_lt
  have hsq_lt : (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 < (23 / 10 : ℝ) ^ 2 := by
    have hdiff : 0 < ((23 / 10 : ℝ) - Real.log (5 + 2 * Real.sqrt 6)) *
        ((23 / 10 : ℝ) + Real.log (5 + 2 * Real.sqrt 6)) :=
      mul_pos (by linarith) (by linarith)
    have hid : (23 / 10 : ℝ) ^ 2 - (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 =
        ((23 / 10 : ℝ) - Real.log (5 + 2 * Real.sqrt 6)) *
          ((23 / 10 : ℝ) + Real.log (5 + 2 * Real.sqrt 6)) := by ring
    linarith
  have hmul : (4 : ℝ) * 256 * 144 * (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 <
      (4 : ℝ) * 256 * 144 * (23 / 10 : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt (by norm_num)
  have hnum : (4 : ℝ) * 256 * 144 * (23 / 10 : ℝ) ^ 2 < (30 : ℝ) ^ 4 := by norm_num
  linarith

/-- **Local 2D ACF Fourth-Root Caccioppoli Bound** (Report 32, Theorem W11-2A Eq. (7)):
    Whenever `0 ≤ D`, `0 ≤ M₂`, and
      `D ^ 4 ≤ (4 * 256 * 144 * (Real.log (5 + 2√6)) ^ 2) * M₂ ^ 2`,
    we obtain `D ≤ 30 * Real.sqrt M₂`. -/
theorem local_acf_caccioppoli_bound {D M₂ : ℝ} (hD : 0 ≤ D) (hM₂ : 0 ≤ M₂)
    (hacf : D ^ 4 ≤ (4 : ℝ) * 256 * 144 * (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 * M₂ ^ 2) :
    D ≤ 30 * Real.sqrt M₂ := by
  have hC : (4 : ℝ) * 256 * 144 * (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 ≤ (30 : ℝ) ^ 4 :=
    le_of_lt local_acf_const_fourth_pow_lt
  have hpow4_le : D ^ 4 ≤ (30 * Real.sqrt M₂) ^ 4 := by
    have hmul : (4 : ℝ) * 256 * 144 * (Real.log (5 + 2 * Real.sqrt 6)) ^ 2 * M₂ ^ 2 ≤
        (30 : ℝ) ^ 4 * M₂ ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg M₂)
    have hrhs : (30 * Real.sqrt M₂) ^ 4 = (30 : ℝ) ^ 4 * M₂ ^ 2 := by
      calc (30 * Real.sqrt M₂) ^ 4 = (30 : ℝ) ^ 4 * ((Real.sqrt M₂) ^ 2) ^ 2 := by ring
        _ = (30 : ℝ) ^ 4 * M₂ ^ 2 := by rw [Real.sq_sqrt hM₂]
    linarith
  by_contra hlt
  push Not at hlt
  have hr_nn : 0 ≤ 30 * Real.sqrt M₂ := mul_nonneg (by norm_num) (Real.sqrt_nonneg M₂)
  have hsq_lt : (30 * Real.sqrt M₂) ^ 2 < D ^ 2 := by
    have h1 : 0 < (D - 30 * Real.sqrt M₂) * (D + 30 * Real.sqrt M₂) :=
      mul_pos (by linarith) (by linarith)
    have hid : D ^ 2 - (30 * Real.sqrt M₂) ^ 2 =
        (D - 30 * Real.sqrt M₂) * (D + 30 * Real.sqrt M₂) := by ring
    linarith
  have hpow4_lt : (30 * Real.sqrt M₂) ^ 4 < D ^ 4 := by
    have h1 : 0 < (D ^ 2 - (30 * Real.sqrt M₂) ^ 2) * (D ^ 2 + (30 * Real.sqrt M₂) ^ 2) :=
      mul_pos (by linarith) (by linarith [sq_nonneg (30 * Real.sqrt M₂)])
    have hid : D ^ 4 - (30 * Real.sqrt M₂) ^ 4 =
        (D ^ 2 - (30 * Real.sqrt M₂) ^ 2) * (D ^ 2 + (30 * Real.sqrt M₂) ^ 2) := by ring
    linarith
  linarith

/-- **Local 2D ACF Trapping Contradiction** (Report 32, Theorem W11-2B):
    If `R₀ > 0`, `M₂ ≥ 0`, `R₀ * exp (3 * K) ≤ zP'`, `zP' ≤ 120 * √M₂`, and
    `14400 * M₂ < R₀ ^ 2 * exp (6 * K)`, then `False`. -/
theorem local_acf_trapping_contradiction {R₀ M₂ K zP' : ℝ}
    (hR₀ : 0 < R₀) (hM₂ : 0 ≤ M₂)
    (hlo : R₀ * Real.exp (3 * K) ≤ zP')
    (hhi : zP' ≤ 120 * Real.sqrt M₂)
    (hgap : 14400 * M₂ < R₀ ^ 2 * Real.exp (6 * K)) : False := by
  have hle : R₀ * Real.exp (3 * K) ≤ 120 * Real.sqrt M₂ := le_trans hlo hhi
  have hnn : 0 ≤ R₀ * Real.exp (3 * K) := mul_nonneg (le_of_lt hR₀) (le_of_lt (Real.exp_pos _))
  have hsq : (R₀ * Real.exp (3 * K)) ^ 2 ≤ (120 * Real.sqrt M₂) ^ 2 :=
    pow_le_pow_left₀ hnn hle 2
  have hlhs : (R₀ * Real.exp (3 * K)) ^ 2 = R₀ ^ 2 * Real.exp (6 * K) := by
    rw [mul_pow, sq (Real.exp (3 * K)), ← Real.exp_add]
    congr 2
    ring
  have hrhs : (120 * Real.sqrt M₂) ^ 2 = 14400 * M₂ := by
    rw [mul_pow, Real.sq_sqrt hM₂]
    norm_num
  linarith

/-! ### Part 2: Theorem W11-2D — LHP Explosion Concavity & Universal `K / (K_- + 1) ≥ 1 / 2` -/

/-- **Universal Real-Coefficient LHP Floor `K / (K_- + 1) ≥ 1 / 2`** (Report 32, Theorem W11-2D Eq. (9)):
    For every `1 ≤ K_neg ≤ K`, `(1 / 2 : ℝ) ≤ (K : ℝ) / ((K_neg : ℝ) + 1)`. -/
theorem acf_q_lhp_universal_half_bound {K K_neg : ℕ} (h1 : 1 ≤ K_neg) (hle : K_neg ≤ K) :
    (1 / 2 : ℝ) ≤ (K : ℝ) / ((K_neg : ℝ) + 1) := by
  have h1_r : (1 : ℝ) ≤ (K_neg : ℝ) := by exact_mod_cast h1
  have hle_r : (K_neg : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (K_neg : ℝ) + 1)]
  linarith

/-- **Quantitative Strictly Positive Log-Gap `x - 1 - log x > 0` for `x > 1`**
    (Report 32, Theorem W11-2D Eq. (10)):
    For every `x > 1`, `(x - 1) ^ 2 / (2 * x) ≤ x - 1 - Real.log x` and `0 < x - 1 - Real.log x`. -/
theorem sub_one_sub_log_pos {x : ℝ} (hx : 1 < x) :
    (x - 1) ^ 2 / (2 * x) ≤ x - 1 - Real.log x ∧ 0 < x - 1 - Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun s : ℝ => (s - 1 - Real.log s) - (s - 1) ^ 2 / (2 * x))
        ((t - 1) / t - (t - 1) / x) t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hx)] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hlog : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hsub1 : HasDerivAt (fun s : ℝ => s - 1) 1 t :=
      ((hasDerivAt_id' t).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
    have hquad : HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / (2 * x)) ((t - 1) / x) t := by
      have hp : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t := by
        refine (hsub1.pow 2).congr_deriv ?_
        simp
      refine (hp.div_const (2 * x)).congr_deriv ?_
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx_ne)
      have h1 : ((2 * (t - 1)) / (2 * x)) * (2 * x) = 2 * (t - 1) :=
        div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx_ne)
      have h2 : ((t - 1) / x) * x = t - 1 := div_mul_cancel₀ _ hx_ne
      linear_combination h1 - 2 * h2
    refine ((hsub1.sub hlog).sub hquad).congr_deriv ?_
    apply mul_right_cancel₀ ht_ne
    have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_ne
    have h2 : ((t - 1) / t) * t = t - 1 := div_mul_cancel₀ _ ht_ne
    linear_combination -h1 - h2
  have hcont : ContinuousOn (fun t : ℝ => (t - 1) / t - (t - 1) / x) (Set.uIcc (1 : ℝ) x) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div (continuousOn_id.sub continuousOn_const) continuousOn_id ?_
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hx)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact ne_of_gt ht_pos
    · exact (continuousOn_id.sub continuousOn_const).div_const x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ t in (1 : ℝ)..x, ((t - 1) / t - (t - 1) / x) := by
    refine intervalIntegral.integral_nonneg (le_of_lt hx) ?_
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have htm1_nn : 0 ≤ t - 1 := by linarith [ht.1]
    have hle : (t - 1) / x ≤ (t - 1) / t := by
      rw [div_le_iff₀ hx_pos]
      have hstep : (t - 1) * t ≤ (t - 1) * x := mul_le_mul_of_nonneg_left ht.2 htm1_nn
      have hcancel : (t - 1) / t * x * t = (t - 1) * x := by
        calc (t - 1) / t * x * t = ((t - 1) / t * t) * x := by ring
          _ = (t - 1) * x := by rw [div_mul_cancel₀ _ (ne_of_gt ht_pos)]
      exact le_of_mul_le_mul_right (by linarith) ht_pos
    linarith
  have h1 : ((1 : ℝ) - 1 - Real.log 1) - ((1 : ℝ) - 1) ^ 2 / (2 * x) = 0 := by
    simp [Real.log_one]
  rw [h1, sub_zero] at hftc
  have hgap_pos : 0 < (x - 1) ^ 2 / (2 * x) := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Concave LHP-explosion log-integrand `f(s) = b₁ * s + Km * log (1 - s)`
    (Report 32, Theorem W11-2D). -/
noncomputable def lhpConcave (b₁ Km s : ℝ) : ℝ := b₁ * s + Km * Real.log (1 - s)

/-- **Exact Maximum of the LHP Explosion Log-Integrand** (Report 32, Theorem W11-2D Eq. (10)):
    For `0 < Km < b₁`, setting `s_* := 1 - Km / b₁` and `x := b₁ / Km`:
      `0 < s_* < 1`, `lhpConcave b₁ Km s_* = (x - 1 - Real.log x) * Km`, and `0 < lhpConcave b₁ Km s_*`. -/
theorem lhp_explosion_max_value {b₁ Km : ℝ} (hKm : 0 < Km) (hlt : Km < b₁) :
    let s_star : ℝ := 1 - Km / b₁
    let x : ℝ := b₁ / Km
    0 < s_star ∧ s_star < 1 ∧
    lhpConcave b₁ Km s_star = (x - 1 - Real.log x) * Km ∧
    0 < lhpConcave b₁ Km s_star := by
  dsimp only
  have hb₁_pos : 0 < b₁ := lt_trans hKm hlt
  have hratio_pos : 0 < Km / b₁ := div_pos hKm hb₁_pos
  have hratio_lt1 : Km / b₁ < 1 := (div_lt_one hb₁_pos).mpr hlt
  have hx_gt1 : 1 < b₁ / Km := (one_lt_div hKm).mpr hlt
  have hval : lhpConcave b₁ Km (1 - Km / b₁) = (b₁ / Km - 1 - Real.log (b₁ / Km)) * Km := by
    unfold lhpConcave
    have h1ms : 1 - (1 - Km / b₁) = Km / b₁ := by ring
    rw [h1ms, Real.log_div (ne_of_gt hKm) (ne_of_gt hb₁_pos),
      Real.log_div (ne_of_gt hb₁_pos) (ne_of_gt hKm)]
    have h1 : b₁ * (Km / b₁) = Km := by
      rw [mul_comm, div_mul_cancel₀ Km (ne_of_gt hb₁_pos)]
    have h2 : (b₁ / Km) * Km = b₁ := div_mul_cancel₀ b₁ (ne_of_gt hKm)
    linear_combination -h1 - h2
  have hpos : 0 < lhpConcave b₁ Km (1 - Km / b₁) := by
    rw [hval]
    exact mul_pos (sub_one_sub_log_pos hx_gt1).2 hKm
  exact ⟨by linarith, by linarith, hval, hpos⟩

/-- **Exact Quadratic Lower Envelope on `[0, 1 - Km / b₁]`** (Report 32, Theorem W11-2D):
    For `0 < Km < b₁` and every `s ∈ [0, 1 - Km / b₁]`,
      `lhpConcave b₁ Km (1 - Km / b₁) - (b₁ ^ 2 / (2 * Km)) * ((1 - Km / b₁) - s) ^ 2 ≤
        lhpConcave b₁ Km s`. -/
theorem lhp_explosion_taylor_window {b₁ Km s : ℝ} (hKm : 0 < Km) (hlt : Km < b₁)
    (_hs0 : 0 ≤ s) (hs_le : s ≤ 1 - Km / b₁) :
    lhpConcave b₁ Km (1 - Km / b₁) - (b₁ ^ 2 / (2 * Km)) * ((1 - Km / b₁) - s) ^ 2 ≤
      lhpConcave b₁ Km s := by
  have hb₁_pos : 0 < b₁ := lt_trans hKm hlt
  have hb₁_ne : b₁ ≠ 0 := ne_of_gt hb₁_pos
  have hKm_ne : Km ≠ 0 := ne_of_gt hKm
  set s_star : ℝ := 1 - Km / b₁
  set h : ℝ := s_star - s
  set y : ℝ := h * b₁ / Km
  have hh_nn : 0 ≤ h := by dsimp only [h, s_star]; linarith
  have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg hh_nn (le_of_lt hb₁_pos)) (le_of_lt hKm)
  have h1ms_star : 1 - s_star = Km / b₁ := by dsimp only [s_star]; ring
  have h1ms_eq : 1 - s = (Km / b₁) * (1 + y) := by
    dsimp only [y, h, s_star]
    apply mul_right_cancel₀ hb₁_ne
    have h1 : (Km / b₁) * b₁ = Km := div_mul_cancel₀ Km hb₁_ne
    have h2 : ((1 - Km / b₁ - s) * b₁ / Km) * Km = (1 - Km / b₁ - s) * b₁ :=
      div_mul_cancel₀ _ hKm_ne
    calc (1 - s) * b₁
        = Km + (1 - Km / b₁ - s) * b₁ := by linear_combination -h1
      _ = Km + ((1 - Km / b₁ - s) * b₁ / Km) * Km := by linear_combination -h2
      _ = Km * (1 + (1 - Km / b₁ - s) * b₁ / Km) := by ring
      _ = (Km / b₁) * (1 + (1 - Km / b₁ - s) * b₁ / Km) * b₁ := by
          linear_combination -(1 + (1 - Km / b₁ - s) * b₁ / Km) * h1
  have hlog_eq : Real.log (1 - s) = Real.log (1 - s_star) + Real.log (1 + y) := by
    rw [h1ms_eq, h1ms_star,
      Real.log_mul (ne_of_gt (div_pos hKm hb₁_pos)) (ne_of_gt (by linarith : 0 < 1 + y))]
  have hlog_lb : y - y ^ 2 / 2 ≤ Real.log (1 + y) := log_one_add_ge_sub_half_sq hy_nn
  have hdiff : lhpConcave b₁ Km s_star - lhpConcave b₁ Km s =
      Km * (y - Real.log (1 + y)) := by
    unfold lhpConcave
    rw [hlog_eq]
    have hbh : b₁ * (s_star - s) = Km * y := by
      dsimp only [y, h]
      rw [mul_comm Km, div_mul_cancel₀ _ hKm_ne]
      ring
    linear_combination hbh
  have hquad_eq : Km * (y ^ 2 / 2) = (b₁ ^ 2 / (2 * Km)) * h ^ 2 := by
    dsimp only [y]
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hKm_ne)
    have h1 : (h * b₁ / Km) * Km = h * b₁ := div_mul_cancel₀ _ hKm_ne
    have h2 : (b₁ ^ 2 / (2 * Km)) * (2 * Km) = b₁ ^ 2 :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hKm_ne)
    calc Km * ((h * b₁ / Km) ^ 2 / 2) * (2 * Km)
        = ((h * b₁ / Km) * Km) ^ 2 := by ring
      _ = (h * b₁) ^ 2 := by rw [h1]
      _ = b₁ ^ 2 * h ^ 2 := by ring
      _ = ((b₁ ^ 2 / (2 * Km)) * (2 * Km)) * h ^ 2 := by rw [h2]
      _ = (b₁ ^ 2 / (2 * Km)) * h ^ 2 * (2 * Km) := by ring
  have hstep : Km * (y - Real.log (1 + y)) ≤ Km * (y ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hKm)
  dsimp only [h, s_star] at hdiff hquad_eq
  linarith

/-- **Integrated Exponential Explosion Lower Bound** (Report 32, Theorem W11-2D Eq. (10)):
    Whenever `0 < Km` and `Km + Real.sqrt Km ≤ b₁`, setting `s_* := 1 - Km / b₁` and
    `h := Real.sqrt Km / b₁`, we have `0 ≤ s_* - h` and
      `(Real.sqrt Km / b₁) * Real.exp (lhpConcave b₁ Km s_* - 1 / 2) ≤
        ∫ s in (s_* - h)..s_*, Real.exp (lhpConcave b₁ Km s)`. -/
theorem lhp_explosion_integral_lower_bound {b₁ Km : ℝ} (hKm : 0 < Km)
    (hb₁ : Km + Real.sqrt Km ≤ b₁) :
    let s_star : ℝ := 1 - Km / b₁
    let h : ℝ := Real.sqrt Km / b₁
    0 ≤ s_star - h ∧
    h * Real.exp (lhpConcave b₁ Km s_star - 1 / 2) ≤
      ∫ s in (s_star - h)..s_star, Real.exp (lhpConcave b₁ Km s) := by
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt Km := Real.sqrt_pos.mpr hKm
  have hKm_lt : Km < b₁ := by linarith
  have hb₁_pos : 0 < b₁ := lt_trans hKm hKm_lt
  have hb₁_ne : b₁ ≠ 0 := ne_of_gt hb₁_pos
  have hKm_ne : Km ≠ 0 := ne_of_gt hKm
  set s_star : ℝ := 1 - Km / b₁
  set h : ℝ := Real.sqrt Km / b₁
  have hh_pos : 0 < h := div_pos hsqrt_pos hb₁_pos
  have ha_nn : 0 ≤ s_star - h := by
    dsimp only [s_star, h]
    have hdiv : (Km + Real.sqrt Km) / b₁ ≤ 1 := (div_le_one hb₁_pos).mpr hb₁
    have hsplit : (Km + Real.sqrt Km) / b₁ = Km / b₁ + Real.sqrt Km / b₁ := add_div _ _ _
    linarith
  have ha_le_b : s_star - h ≤ s_star := by linarith
  have hpt : ∀ s ∈ Set.Icc (s_star - h) s_star,
      Real.exp (lhpConcave b₁ Km s_star - 1 / 2) ≤ Real.exp (lhpConcave b₁ Km s) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans ha_nn hs.1
    have htw := lhp_explosion_taylor_window hKm hKm_lt hs0 hs.2
    have hdiff_nn : 0 ≤ s_star - s := by linarith [hs.2]
    have hdiff_le : s_star - s ≤ h := by linarith [hs.1]
    have hsq_le : (s_star - s) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hdiff_nn hdiff_le 2
    have hcoeff_nn : 0 ≤ b₁ ^ 2 / (2 * Km) := div_nonneg (sq_nonneg b₁) (by linarith)
    have hquad_le : (b₁ ^ 2 / (2 * Km)) * (s_star - s) ^ 2 ≤ 1 / 2 := by
      have h1 : (b₁ ^ 2 / (2 * Km)) * (s_star - s) ^ 2 ≤ (b₁ ^ 2 / (2 * Km)) * h ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hcoeff_nn
      have h2 : (b₁ ^ 2 / (2 * Km)) * h ^ 2 = 1 / 2 := by
        dsimp only [h]
        rw [div_pow, Real.sq_sqrt (le_of_lt hKm)]
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hKm_ne)
          (pow_ne_zero 2 hb₁_ne))
        have hc1 : (b₁ ^ 2 / (2 * Km)) * (2 * Km) = b₁ ^ 2 :=
          div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hKm_ne)
        have hc2 : (Km / b₁ ^ 2) * b₁ ^ 2 = Km := div_mul_cancel₀ _ (pow_ne_zero 2 hb₁_ne)
        calc (b₁ ^ 2 / (2 * Km)) * (Km / b₁ ^ 2) * (2 * Km * b₁ ^ 2)
            = ((b₁ ^ 2 / (2 * Km)) * (2 * Km)) * ((Km / b₁ ^ 2) * b₁ ^ 2) := by ring
          _ = b₁ ^ 2 * Km := by rw [hc1, hc2]
          _ = (1 / 2 : ℝ) * (2 * Km * b₁ ^ 2) := by ring
      linarith
    exact Real.exp_le_exp.mpr (by linarith)
  have hconst_int : ∫ _s in (s_star - h)..s_star, Real.exp (lhpConcave b₁ Km s_star - 1 / 2) =
      h * Real.exp (lhpConcave b₁ Km s_star - 1 / 2) := by
    have hd : ∀ t ∈ Set.uIcc (s_star - h) s_star,
        HasDerivAt (fun x : ℝ => x * Real.exp (lhpConcave b₁ Km s_star - 1 / 2))
          (Real.exp (lhpConcave b₁ Km s_star - 1 / 2)) t := by
      intro t _
      exact ((hasDerivAt_id' t).mul_const _).congr_deriv (by ring)
    have hc : Continuous (fun _t : ℝ => Real.exp (lhpConcave b₁ Km s_star - 1 / 2)) :=
      continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    ring
  have hcont_rhs : ContinuousOn (fun s : ℝ => Real.exp (lhpConcave b₁ Km s))
      (Set.uIcc (s_star - h) s_star) := by
    intro s hs
    rw [Set.uIcc_of_le ha_le_b] at hs
    have h1ms_pos : 0 < 1 - s := by
      have hratio : 0 < Km / b₁ := div_pos hKm hb₁_pos
      dsimp only [s_star] at hs
      linarith [hs.2]
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - s)⁻¹ * (-1)) s :=
      (Real.hasDerivAt_log (ne_of_gt h1ms_pos)).comp s hlin
    have hf : HasDerivAt (fun x : ℝ => lhpConcave b₁ Km x)
        (b₁ * 1 + Km * ((1 - s)⁻¹ * (-1))) s := by
      unfold lhpConcave
      exact ((hasDerivAt_id' s).const_mul b₁).add (hlog.const_mul Km)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (lhpConcave b₁ Km x))
        (Real.exp (lhpConcave b₁ Km s) * (b₁ * 1 + Km * ((1 - s)⁻¹ * (-1)))) s :=
      (Real.hasDerivAt_exp (lhpConcave b₁ Km s)).comp s hf
    exact hexp.continuousAt.continuousWithinAt
  have hcont_lhs : Continuous (fun _s : ℝ => Real.exp (lhpConcave b₁ Km s_star - 1 / 2)) :=
    continuous_const
  have hmono : ∫ _s in (s_star - h)..s_star, Real.exp (lhpConcave b₁ Km s_star - 1 / 2) ≤
      ∫ s in (s_star - h)..s_star, Real.exp (lhpConcave b₁ Km s) :=
    intervalIntegral.integral_mono_on ha_le_b
      (hcont_lhs.intervalIntegrable _ _) hcont_rhs.intervalIntegrable hpt
  exact ⟨ha_nn, by linarith⟩

/-! ### Part 3: Theorem W11-3A — Twin 100%-Sharp Zero-Mean Derivative & Phase Inequalities -/

/-- **Exact Concave Chord Inequality for `log (1 - x)` on `[-t, t]`** (Report 32, Theorem W11-3A):
    For `0 < t < 1` and every `x ∈ [-t, t]`,
      `((t + x) / (2 * t)) * Real.log (1 - t) + ((t - x) / (2 * t)) * Real.log (1 + t) ≤
        Real.log (1 - x)`.
    Proved directly via two-integral FTC using monotonicity of `s ↦ -1 / (1 - s)`. -/
theorem log_one_sub_chord_le {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hx_lo : -t ≤ x) (hx_hi : x ≤ t) :
    ((t + x) / (2 * t)) * Real.log (1 - t) + ((t - x) / (2 * t)) * Real.log (1 + t) ≤
      Real.log (1 - x) := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_ne : 1 - x ≠ 0 := ne_of_gt h1mx_pos
  have hderiv_log : ∀ s : ℝ, -t ≤ s → s ≤ t →
      HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - s)⁻¹) s := by
    intro s _ hst
    have h1ms_ne : 1 - s ≠ 0 := ne_of_gt (by linarith)
    have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log h1ms_ne).comp s hlin).congr_deriv (by ring)
  -- Integral 1 on `[-t, x]`: `(t + x) * (-(1 - x)⁻¹) ≤ log (1 - x) - log (1 + t)`.
  have h1 : (t + x) * (-(1 - x)⁻¹) ≤ Real.log (1 - x) - Real.log (1 + t) := by
    have hd1 : ∀ s ∈ Set.uIcc (-t) x,
        HasDerivAt (fun u : ℝ => Real.log (1 - u) - u * (-(1 - x)⁻¹))
          (-(1 - s)⁻¹ - (-(1 - x)⁻¹)) s := by
      intro s hs
      rw [Set.uIcc_of_le hx_lo] at hs
      have hlin : HasDerivAt (fun u : ℝ => u * (-(1 - x)⁻¹)) (-(1 - x)⁻¹) s :=
        ((hasDerivAt_id' s).mul_const _).congr_deriv (by ring)
      exact (hderiv_log s hs.1 (le_trans hs.2 hx_hi)).sub hlin
    have hc1 : ContinuousOn (fun s : ℝ => -(1 - s)⁻¹ - (-(1 - x)⁻¹)) (Set.uIcc (-t) x) := by
      intro s hs
      rw [Set.uIcc_of_le hx_lo] at hs
      have h1ms_ne : 1 - s ≠ 0 := ne_of_gt (by linarith [hs.2])
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hsub := ((hlin.inv h1ms_ne).neg).sub (hasDerivAt_const s (-(1 - x)⁻¹))
      exact hsub.continuousAt.continuousWithinAt
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
    have hnn1 : 0 ≤ ∫ s in (-t)..x, (-(1 - s)⁻¹ - (-(1 - x)⁻¹)) := by
      refine intervalIntegral.integral_nonneg hx_lo ?_
      intro s hs
      have h1ms_pos : 0 < 1 - s := by linarith [hs.2]
      have hinv : (1 - s)⁻¹ ≤ (1 - x)⁻¹ :=
        acf_inv_le_inv_of_pos h1mx_pos h1ms_pos (by linarith [hs.2])
      linarith
    have h1pt : 1 - (-t) = 1 + t := by ring
    rw [h1pt] at hftc1
    linarith
  -- Integral 2 on `[x, t]`: `log (1 - t) - log (1 - x) ≤ (t - x) * (-(1 - x)⁻¹)`.
  have h2 : Real.log (1 - t) - Real.log (1 - x) ≤ (t - x) * (-(1 - x)⁻¹) := by
    have hd2 : ∀ s ∈ Set.uIcc x t,
        HasDerivAt (fun u : ℝ => u * (-(1 - x)⁻¹) - Real.log (1 - u))
          ((-(1 - x)⁻¹) - (-(1 - s)⁻¹)) s := by
      intro s hs
      rw [Set.uIcc_of_le hx_hi] at hs
      have hlin : HasDerivAt (fun u : ℝ => u * (-(1 - x)⁻¹)) (-(1 - x)⁻¹) s :=
        ((hasDerivAt_id' s).mul_const _).congr_deriv (by ring)
      exact hlin.sub (hderiv_log s (le_trans hx_lo hs.1) hs.2)
    have hc2 : ContinuousOn (fun s : ℝ => (-(1 - x)⁻¹) - (-(1 - s)⁻¹)) (Set.uIcc x t) := by
      intro s hs
      rw [Set.uIcc_of_le hx_hi] at hs
      have h1ms_ne : 1 - s ≠ 0 := ne_of_gt (by linarith [hs.2])
      have hlin : HasDerivAt (fun u : ℝ => 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hsub := (hasDerivAt_const s (-(1 - x)⁻¹)).sub ((hlin.inv h1ms_ne).neg)
      exact hsub.continuousAt.continuousWithinAt
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable
    have hnn2 : 0 ≤ ∫ s in x..t, ((-(1 - x)⁻¹) - (-(1 - s)⁻¹)) := by
      refine intervalIntegral.integral_nonneg hx_hi ?_
      intro s hs
      have h1ms_pos : 0 < 1 - s := by linarith [hs.2]
      have hinv : (1 - x)⁻¹ ≤ (1 - s)⁻¹ :=
        acf_inv_le_inv_of_pos h1ms_pos h1mx_pos (by linarith [hs.1])
      linarith
    linarith
  -- Combine `(t - x) * h1` and `(t + x) * h2` to eliminate `-(1 - x)⁻¹`.
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ t - x)
  have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ t + x)
  have hcomb : (t + x) * Real.log (1 - t) + (t - x) * Real.log (1 + t) ≤
      (2 * t) * Real.log (1 - x) := by
    have hcancel : (t - x) * ((t + x) * (-(1 - x)⁻¹)) = (t + x) * ((t - x) * (-(1 - x)⁻¹)) := by
      ring
    linarith
  have h2t_pos : 0 < 2 * t := by linarith
  have h2t_ne : 2 * t ≠ 0 := ne_of_gt h2t_pos
  have hlhs_mul :
      (((t + x) / (2 * t)) * Real.log (1 - t) + ((t - x) / (2 * t)) * Real.log (1 + t)) *
        (2 * t) =
      (t + x) * Real.log (1 - t) + (t - x) * Real.log (1 + t) := by
    have hc1 : ((t + x) / (2 * t)) * (2 * t) = t + x := div_mul_cancel₀ _ h2t_ne
    have hc2 : ((t - x) / (2 * t)) * (2 * t) = t - x := div_mul_cancel₀ _ h2t_ne
    linear_combination Real.log (1 - t) * hc1 + Real.log (1 + t) * hc2
  exact le_of_mul_le_mul_right (by linarith) h2t_pos

/-- **Finite Zero-Mean Logarithmic Sum Lower Bound** (Report 32, Theorem W11-3A):
    For `0 < t < 1` and `x : Fin m → ℝ` with `∑ k, x k = 0` and `∀ k, |x k| ≤ t`:
      `((m : ℝ) / 2) * Real.log (1 - t ^ 2) ≤ ∑ k : Fin m, Real.log (1 - x k)`. -/
theorem zero_mean_log_one_sub_sum_ge {m : ℕ} (x : Fin m → ℝ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hsum : ∑ k : Fin m, x k = 0) (hbnd : ∀ k : Fin m, |x k| ≤ t) :
    ((m : ℝ) / 2) * Real.log (1 - t ^ 2) ≤ ∑ k : Fin m, Real.log (1 - x k) := by
  have h2t_ne : 2 * t ≠ 0 := ne_of_gt (by linarith)
  have hsum_le : ∑ k : Fin m,
      (((t + x k) / (2 * t)) * Real.log (1 - t) + ((t - x k) / (2 * t)) * Real.log (1 + t)) ≤
      ∑ k : Fin m, Real.log (1 - x k) := by
    refine Finset.sum_le_sum ?_
    intro k _
    have hab := abs_le.mp (hbnd k)
    exact log_one_sub_chord_le ht0 ht1 hab.1 hab.2
  have hrew : ∀ k : Fin m,
      ((t + x k) / (2 * t)) * Real.log (1 - t) + ((t - x k) / (2 * t)) * Real.log (1 + t) =
      (1 / 2 : ℝ) * (Real.log (1 - t) + Real.log (1 + t)) +
        x k * ((Real.log (1 - t) - Real.log (1 + t)) / (2 * t)) := by
    intro k
    apply mul_right_cancel₀ h2t_ne
    have h1 : ((t + x k) / (2 * t)) * (2 * t) = t + x k := div_mul_cancel₀ _ h2t_ne
    have h2 : ((t - x k) / (2 * t)) * (2 * t) = t - x k := div_mul_cancel₀ _ h2t_ne
    have h3 : ((Real.log (1 - t) - Real.log (1 + t)) / (2 * t)) * (2 * t) =
        Real.log (1 - t) - Real.log (1 + t) := div_mul_cancel₀ _ h2t_ne
    linear_combination Real.log (1 - t) * h1 + Real.log (1 + t) * h2 - x k * h3
  have hlhs_eq : ∑ k : Fin m,
      (((t + x k) / (2 * t)) * Real.log (1 - t) + ((t - x k) / (2 * t)) * Real.log (1 + t)) =
      ((m : ℝ) / 2) * Real.log (1 - t ^ 2) := by
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hsum, zero_mul, add_zero]
    have hlog_mul : Real.log (1 - t) + Real.log (1 + t) = Real.log (1 - t ^ 2) := by
      rw [← Real.log_mul (ne_of_gt (by linarith : 0 < 1 - t)) (ne_of_gt (by linarith : 0 < 1 + t))]
      congr 1
      ring
    rw [hlog_mul]
    ring
  linarith

/-- **100%-Sharp Complex Zero-Mean Derivative Modulus Lower Bound** (Report 32, Theorem W11-3A Eq. (11)):
    For every `m : ℕ`, `w : Fin m → ℂ` with `∑ k, w k = 0` and `∀ k, ‖w k‖ ≤ 1`, and every
    `z : ℂ` with `‖z‖ < 1`:
      `(1 - ‖z‖ ^ 2) ^ m ≤ ∏ k : Fin m, ‖1 - w k * z‖ ^ 2` and
      `(1 - ‖z‖ ^ 2) ^ m ≤ ‖∏ k : Fin m, (1 - w k * z)‖ ^ 2`. -/
theorem zero_mean_complex_deriv_norm_sq_ge {m : ℕ} (w : Fin m → ℂ) (z : ℂ)
    (hsum : ∑ k : Fin m, w k = 0) (hw : ∀ k : Fin m, ‖w k‖ ≤ 1) (hz : ‖z‖ < 1) :
    (1 - ‖z‖ ^ 2) ^ m ≤ ∏ k : Fin m, ‖1 - w k * z‖ ^ 2 ∧
    (1 - ‖z‖ ^ 2) ^ m ≤ ‖∏ k : Fin m, (1 - w k * z)‖ ^ 2 := by
  have hprod_eq : ‖∏ k : Fin m, (1 - w k * z)‖ ^ 2 = ∏ k : Fin m, ‖1 - w k * z‖ ^ 2 := by
    rw [norm_prod, Finset.prod_pow]
  suffices hmain : (1 - ‖z‖ ^ 2) ^ m ≤ ∏ k : Fin m, ‖1 - w k * z‖ ^ 2 from
    ⟨hmain, by rw [hprod_eq]; exact hmain⟩
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · set t : ℝ := ‖z‖
    have ht0 : 0 < t := norm_pos_iff.mpr hz0
    have ht1 : t < 1 := hz
    let x : Fin m → ℝ := fun k => (w k * z).re
    have hx_sum : ∑ k : Fin m, x k = 0 := by
      dsimp only [x]
      rw [← Complex.re_sum, ← Finset.sum_mul, hsum, zero_mul, Complex.zero_re]
    have hx_bnd : ∀ k : Fin m, |x k| ≤ t := by
      intro k
      dsimp only [x]
      calc |(w k * z).re| ≤ ‖w k * z‖ := Complex.abs_re_le_norm (w k * z)
        _ = ‖w k‖ * t := norm_mul (w k) z
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right (hw k) (le_of_lt ht0)
        _ = t := one_mul t
    have hlog_sum := zero_mean_log_one_sub_sum_ge x ht0 ht1 hx_sum hx_bnd
    have hpt_sq : ∀ k : Fin m, (1 - x k) ^ 2 ≤ ‖1 - w k * z‖ ^ 2 := by
      intro k
      dsimp only [x]
      have hid : ‖1 - w k * z‖ ^ 2 = (1 - (w k * z).re) ^ 2 + (w k * z).im ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
        ring
      have him_nn : 0 ≤ (w k * z).im ^ 2 := sq_nonneg _
      linarith
    have h1mx_pos : ∀ k : Fin m, 0 < 1 - x k := by
      intro k
      have hab := abs_le.mp (hx_bnd k)
      linarith
    have hlog_pt : ∀ k : Fin m, 2 * Real.log (1 - x k) ≤ Real.log (‖1 - w k * z‖ ^ 2) := by
      intro k
      have hpos_sq : 0 < (1 - x k) ^ 2 := sq_pos_of_pos (h1mx_pos k)
      have hle := Real.log_le_log hpos_sq (hpt_sq k)
      have hlog_sq : Real.log ((1 - x k) ^ 2) = 2 * Real.log (1 - x k) := by
        rw [sq, Real.log_mul (ne_of_gt (h1mx_pos k)) (ne_of_gt (h1mx_pos k))]
        ring
      linarith
    have hlog_tot : (m : ℝ) * Real.log (1 - t ^ 2) ≤
        ∑ k : Fin m, Real.log (‖1 - w k * z‖ ^ 2) := by
      have h1 : ∑ k : Fin m, (2 * Real.log (1 - x k)) ≤
          ∑ k : Fin m, Real.log (‖1 - w k * z‖ ^ 2) :=
        Finset.sum_le_sum (fun k _ => hlog_pt k)
      rw [← Finset.mul_sum] at h1
      linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_tot
    have h1mt2_pos : 0 < 1 - t ^ 2 := by
      have ht2 : t ^ 2 < 1 := by
        calc t ^ 2 = t * t := sq t
          _ < 1 * 1 := mul_lt_mul'' ht1 ht1 (le_of_lt ht0) (le_of_lt ht0)
          _ = 1 := one_mul 1
      linarith
    have hlhs_exp : Real.exp ((m : ℝ) * Real.log (1 - t ^ 2)) = (1 - t ^ 2) ^ m := by
      rw [Real.exp_nat_mul, Real.exp_log h1mt2_pos]
    have hrhs_exp : Real.exp (∑ k : Fin m, Real.log (‖1 - w k * z‖ ^ 2)) =
        ∏ k : Fin m, ‖1 - w k * z‖ ^ 2 := by
      rw [acf_exp_finset_sum]
      refine Finset.prod_congr rfl ?_
      intro k _
      exact Real.exp_log (lt_of_lt_of_le (sq_pos_of_pos (h1mx_pos k)) (hpt_sq k))
    rw [hlhs_exp, hrhs_exp] at hexp_le
    exact hexp_le

/-- **Strict Arctangent Upper Bound `arctan u < u` for `u > 0`** (Report 32, Theorem W11-3A):
    Proved quantitatively via FTC: `u ^ 3 / (3 * (1 + u ^ 2)) ≤ u - Real.arctan u` and
    `Real.arctan u < u`. -/
theorem arctan_lt_self_of_pos {u : ℝ} (hu : 0 < u) :
    u ^ 3 / (3 * (1 + u ^ 2)) ≤ u - Real.arctan u ∧ Real.arctan u < u := by
  have hu2_pos : 0 < 1 + u ^ 2 := by positivity
  have hu2_ne : 1 + u ^ 2 ≠ 0 := ne_of_gt hu2_pos
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => (s - Real.arctan s) - s ^ 3 / (3 * (1 + u ^ 2)))
        (t ^ 2 / (1 + t ^ 2) - t ^ 2 / (1 + u ^ 2)) t := by
    intro t _
    have ht2_pos : 0 < 1 + t ^ 2 := by positivity
    have ht2_ne : 1 + t ^ 2 ≠ 0 := ne_of_gt ht2_pos
    have harctan := Real.hasDerivAt_arctan t
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / (3 * (1 + u ^ 2))) (t ^ 2 / (1 + u ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        refine ((hasDerivAt_id' t).pow 3).congr_deriv ?_
        simp
      refine (hp.div_const (3 * (1 + u ^ 2))).congr_deriv ?_
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hu2_ne)
      have h1 : ((3 * t ^ 2) / (3 * (1 + u ^ 2))) * (3 * (1 + u ^ 2)) = 3 * t ^ 2 :=
        div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hu2_ne)
      have h2 : (t ^ 2 / (1 + u ^ 2)) * (1 + u ^ 2) = t ^ 2 := div_mul_cancel₀ _ hu2_ne
      linear_combination h1 - 3 * h2
    refine (((hasDerivAt_id' t).sub harctan).sub hcu).congr_deriv ?_
    simp only [div_eq_mul_inv, one_mul]
    apply mul_right_cancel₀ ht2_ne
    have hinv : (1 + t ^ 2)⁻¹ * (1 + t ^ 2) = 1 := inv_mul_cancel₀ ht2_ne
    linear_combination -hinv - t ^ 2 * hinv
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2 / (1 + t ^ 2) - t ^ 2 / (1 + u ^ 2))
      (Set.uIcc (0 : ℝ) u) := by
    have hc1 : Continuous (fun t : ℝ => t ^ 2 / (1 + t ^ 2)) :=
      (continuous_pow 2).div (continuous_const.add (continuous_pow 2))
        (fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
    have hc2 : Continuous (fun t : ℝ => t ^ 2 / (1 + u ^ 2)) :=
      (continuous_pow 2).div_const (1 + u ^ 2)
    exact (hc1.sub hc2).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, (t ^ 2 / (1 + t ^ 2) - t ^ 2 / (1 + u ^ 2)) := by
    refine intervalIntegral.integral_nonneg (le_of_lt hu) ?_
    intro t ht
    have ht2_pos : 0 < 1 + t ^ 2 := by positivity
    have hsq_le : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have hle : t ^ 2 / (1 + u ^ 2) ≤ t ^ 2 / (1 + t ^ 2) := by
      rw [div_le_iff₀ hu2_pos]
      have hstep : t ^ 2 * (1 + t ^ 2) ≤ t ^ 2 * (1 + u ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
      have hcancel : t ^ 2 / (1 + t ^ 2) * (1 + u ^ 2) * (1 + t ^ 2) = t ^ 2 * (1 + u ^ 2) := by
        calc t ^ 2 / (1 + t ^ 2) * (1 + u ^ 2) * (1 + t ^ 2)
            = (t ^ 2 / (1 + t ^ 2) * (1 + t ^ 2)) * (1 + u ^ 2) := by ring
          _ = t ^ 2 * (1 + u ^ 2) := by rw [div_mul_cancel₀ _ (ne_of_gt ht2_pos)]
      exact le_of_mul_le_mul_right (by linarith) ht2_pos
    linarith
  have h0 : ((0 : ℝ) - Real.arctan 0) - (0 : ℝ) ^ 3 / (3 * (1 + u ^ 2)) = 0 := by
    simp [Real.arctan_zero]
  rw [h0, sub_zero] at hftc
  have hgap_pos : 0 < u ^ 3 / (3 * (1 + u ^ 2)) := div_pos (pow_pos hu 3) (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- **Strict Arctangent Lower Bound `u / (1 + u ^ 2) < arctan u` for `u > 0`**
    (Report 32, Theorem W11-3A):
    Proved quantitatively via FTC on `g'(t) = 2 t ^ 2 / (1 + t ^ 2) ^ 2`:
      `(2 / 3) * u ^ 3 / (1 + u ^ 2) ^ 2 ≤ Real.arctan u - u / (1 + u ^ 2)` and
      `u / (1 + u ^ 2) < Real.arctan u`. -/
theorem div_one_add_sq_lt_arctan_of_pos {u : ℝ} (hu : 0 < u) :
    (2 / 3 : ℝ) * u ^ 3 / (1 + u ^ 2) ^ 2 ≤ Real.arctan u - u / (1 + u ^ 2) ∧
    u / (1 + u ^ 2) < Real.arctan u := by
  have hu2_pos : 0 < 1 + u ^ 2 := by positivity
  have hu2_sq_pos : 0 < (1 + u ^ 2) ^ 2 := sq_pos_of_pos hu2_pos
  have hu2_sq_ne : (1 + u ^ 2) ^ 2 ≠ 0 := ne_of_gt hu2_sq_pos
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s : ℝ => (Real.arctan s - s / (1 + s ^ 2)) -
          (2 / 3 : ℝ) * s ^ 3 / (1 + u ^ 2) ^ 2)
        (2 * t ^ 2 / (1 + t ^ 2) ^ 2 - 2 * t ^ 2 / (1 + u ^ 2) ^ 2) t := by
    intro t _
    have ht2_pos : 0 < 1 + t ^ 2 := by positivity
    have ht2_ne : 1 + t ^ 2 ≠ 0 := ne_of_gt ht2_pos
    have ht2_sq_ne : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht2_ne
    have harctan := Real.hasDerivAt_arctan t
    have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        refine ((hasDerivAt_id' t).pow 2).congr_deriv ?_
        simp
      exact ((hasDerivAt_const t (1 : ℝ)).add hsq).congr_deriv (by ring)
    have hrat : HasDerivAt (fun s : ℝ => s / (1 + s ^ 2))
        ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      (hasDerivAt_id' t).div hden ht2_ne
    have hcu : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3 / (1 + u ^ 2) ^ 2)
        (2 * t ^ 2 / (1 + u ^ 2) ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
        refine (((hasDerivAt_id' t).pow 3).const_mul (2 / 3 : ℝ)).congr_deriv ?_
        simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
        ring
      exact hp.div_const ((1 + u ^ 2) ^ 2)
    refine ((harctan.sub hrat).sub hcu).congr_deriv ?_
    simp only [div_eq_mul_inv, one_mul]
    apply mul_right_cancel₀ ht2_sq_ne
    have hinv1 : (1 + t ^ 2)⁻¹ * (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := by
      calc (1 + t ^ 2)⁻¹ * (1 + t ^ 2) ^ 2
          = ((1 + t ^ 2)⁻¹ * (1 + t ^ 2)) * (1 + t ^ 2) := by ring
        _ = 1 * (1 + t ^ 2) := by rw [inv_mul_cancel₀ ht2_ne]
        _ = 1 + t ^ 2 := one_mul _
    have hinv2 : ((1 + t ^ 2) ^ 2)⁻¹ * (1 + t ^ 2) ^ 2 = 1 := inv_mul_cancel₀ ht2_sq_ne
    linear_combination hinv1 - (1 + t ^ 2 - t * (2 * t)) * hinv2 - (2 * t ^ 2) * hinv2
  have hcont : ContinuousOn (fun t : ℝ => 2 * t ^ 2 / (1 + t ^ 2) ^ 2 - 2 * t ^ 2 / (1 + u ^ 2) ^ 2)
      (Set.uIcc (0 : ℝ) u) := by
    have hnum : Continuous (fun t : ℝ => 2 * t ^ 2) := continuous_const.mul (continuous_pow 2)
    have hc1 : Continuous (fun t : ℝ => 2 * t ^ 2 / (1 + t ^ 2) ^ 2) :=
      hnum.div ((continuous_const.add (continuous_pow 2)).pow 2)
        (fun t => pow_ne_zero 2 (ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)))
    have hc2 : Continuous (fun t : ℝ => 2 * t ^ 2 / (1 + u ^ 2) ^ 2) :=
      hnum.div_const ((1 + u ^ 2) ^ 2)
    exact (hc1.sub hc2).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u,
      (2 * t ^ 2 / (1 + t ^ 2) ^ 2 - 2 * t ^ 2 / (1 + u ^ 2) ^ 2) := by
    refine intervalIntegral.integral_nonneg (le_of_lt hu) ?_
    intro t ht
    have ht2_pos : 0 < 1 + t ^ 2 := by positivity
    have ht2_sq_pos : 0 < (1 + t ^ 2) ^ 2 := sq_pos_of_pos ht2_pos
    have hsq_le : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have hden_le : (1 + t ^ 2) ^ 2 ≤ (1 + u ^ 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt ht2_pos) (by linarith) 2
    have hle : 2 * t ^ 2 / (1 + u ^ 2) ^ 2 ≤ 2 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
      rw [div_le_iff₀ hu2_sq_pos]
      have hstep : 2 * t ^ 2 * (1 + t ^ 2) ^ 2 ≤ 2 * t ^ 2 * (1 + u ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      have hcancel : 2 * t ^ 2 / (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 * (1 + t ^ 2) ^ 2 =
          2 * t ^ 2 * (1 + u ^ 2) ^ 2 := by
        calc 2 * t ^ 2 / (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 * (1 + t ^ 2) ^ 2
            = (2 * t ^ 2 / (1 + t ^ 2) ^ 2 * (1 + t ^ 2) ^ 2) * (1 + u ^ 2) ^ 2 := by ring
          _ = 2 * t ^ 2 * (1 + u ^ 2) ^ 2 := by rw [div_mul_cancel₀ _ (ne_of_gt ht2_sq_pos)]
      exact le_of_mul_le_mul_right (by linarith) ht2_sq_pos
    linarith
  have h0 : (Real.arctan 0 - (0 : ℝ) / (1 + (0 : ℝ) ^ 2)) -
      (2 / 3 : ℝ) * (0 : ℝ) ^ 3 / (1 + u ^ 2) ^ 2 = 0 := by
    simp [Real.arctan_zero]
  rw [h0, sub_zero] at hftc
  have hgap_pos : 0 < (2 / 3 : ℝ) * u ^ 3 / (1 + u ^ 2) ^ 2 :=
    div_pos (mul_pos (by norm_num) (pow_pos hu 3)) hu2_sq_pos
  exact ⟨by linarith, by linarith⟩

/-- **Supporting-Hyperplane Second-Derivative Negativity `h''(θ₁) < 0` and `h''(θ₁ + π) < 0`**
    (Report 32, Theorem W11-3A):
    For every `t ∈ (0, 1)`, setting `s := √((1 - t ^ 2) / 2)`, `c := √((1 + t ^ 2) / 2)`,
    `u := t / s`, and `M := (1 / 2) * Real.arctan u`:
      `M - u * (c + t) ^ 2 / (2 * c ^ 2) < 0` and
      `u * (c - t) ^ 2 / (2 * c ^ 2) - M < 0`. -/
theorem zero_mean_phase_second_deriv_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let s : ℝ := Real.sqrt ((1 - t ^ 2) / 2)
    let c : ℝ := Real.sqrt ((1 + t ^ 2) / 2)
    let u : ℝ := t / s
    let M : ℝ := (1 / 2 : ℝ) * Real.arctan u
    M - u * (c + t) ^ 2 / (2 * c ^ 2) < 0 ∧
    u * (c - t) ^ 2 / (2 * c ^ 2) - M < 0 := by
  dsimp only
  have ht2_lt : t ^ 2 < 1 := by
    calc t ^ 2 = t * t := sq t
      _ < 1 * 1 := mul_lt_mul'' ht1 ht1 (le_of_lt ht0) (le_of_lt ht0)
      _ = 1 := one_mul 1
  have h1mt2_pos : 0 < (1 - t ^ 2) / 2 := by linarith
  have h1pt2_pos : 0 < (1 + t ^ 2) / 2 := by positivity
  set s : ℝ := Real.sqrt ((1 - t ^ 2) / 2)
  set c : ℝ := Real.sqrt ((1 + t ^ 2) / 2)
  set u : ℝ := t / s
  set M : ℝ := (1 / 2 : ℝ) * Real.arctan u
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mt2_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1pt2_pos
  have hu_pos : 0 < u := div_pos ht0 hs_pos
  have hs2 : s ^ 2 = (1 - t ^ 2) / 2 := Real.sq_sqrt (le_of_lt h1mt2_pos)
  have hc2 : c ^ 2 = (1 + t ^ 2) / 2 := Real.sq_sqrt (le_of_lt h1pt2_pos)
  -- Part 1: `M < u / 2 < u * (c + t) ^ 2 / (2 * c ^ 2)`.
  have hpart1 : M - u * (c + t) ^ 2 / (2 * c ^ 2) < 0 := by
    have harctan : Real.arctan u < u := (arctan_lt_self_of_pos hu_pos).2
    have hM_lt : M < u / 2 := by dsimp only [M]; linarith
    have hratio : u / 2 < u * (c + t) ^ 2 / (2 * c ^ 2) := by
      have hc2_pos : 0 < 2 * c ^ 2 := by positivity
      rw [lt_div_iff₀ hc2_pos]
      have hsq : c ^ 2 < (c + t) ^ 2 := by
        have h1 : 0 < t * (2 * c + t) := mul_pos ht0 (by linarith)
        have hid : (c + t) ^ 2 - c ^ 2 = t * (2 * c + t) := by ring
        linarith
      have hmul : u * c ^ 2 < u * (c + t) ^ 2 := mul_lt_mul_of_pos_left hsq hu_pos
      linarith
    linarith
  -- Part 2: `u * (c - t) ^ 2 / (2 * c ^ 2) < u / (2 * (1 + u ^ 2)) < M`.
  have hpart2 : u * (c - t) ^ 2 / (2 * c ^ 2) - M < 0 := by
    have harctan : u / (1 + u ^ 2) < Real.arctan u := (div_one_add_sq_lt_arctan_of_pos hu_pos).2
    have hcmt_pos : 0 < c - t := by
      have hsq : t ^ 2 < c ^ 2 := by rw [hc2]; linarith
      by_contra hle
      push Not at hle
      have hle' : c ≤ t := by linarith
      have hsq_le : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hc_pos) hle' 2
      linarith
    have hs_lt_c : s < c := by
      have hsq : s ^ 2 < c ^ 2 := by rw [hs2, hc2]; linarith [sq_pos_of_pos ht0]
      by_contra hle
      push Not at hle
      have hsq_le : c ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (le_of_lt hc_pos) hle 2
      linarith
    have hcmt_lt_s : c - t < s := by
      have hprod : (c - t) * (c + t) = s ^ 2 := by
        calc (c - t) * (c + t) = c ^ 2 - t ^ 2 := by ring
          _ = (1 + t ^ 2) / 2 - t ^ 2 := by rw [hc2]
          _ = (1 - t ^ 2) / 2 := by ring
          _ = s ^ 2 := hs2.symm
      have hlt_mul : (c - t) * s < s * s := by
        have h1 : (c - t) * s < (c - t) * (c + t) :=
          mul_lt_mul_of_pos_left (by linarith) hcmt_pos
        linarith [sq s]
      exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hs_pos)
    have hcmt_sq_lt : (c - t) ^ 2 < s ^ 2 := by
      have h1 : 0 < (s - (c - t)) * (s + (c - t)) := mul_pos (by linarith) (by linarith)
      have hid : s ^ 2 - (c - t) ^ 2 = (s - (c - t)) * (s + (c - t)) := by ring
      linarith
    have h1pu2 : 1 + u ^ 2 = c ^ 2 / s ^ 2 := by
      dsimp only [u]
      rw [div_pow]
      have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
      apply mul_right_cancel₀ hs2_ne
      have h1 : (t ^ 2 / s ^ 2) * s ^ 2 = t ^ 2 := div_mul_cancel₀ _ hs2_ne
      have h2 : (c ^ 2 / s ^ 2) * s ^ 2 = c ^ 2 := div_mul_cancel₀ _ hs2_ne
      rw [add_mul, one_mul, h1, h2, hs2, hc2]
      ring
    have hfrac_lt : u * (c - t) ^ 2 / (2 * c ^ 2) < (1 / 2 : ℝ) * (u / (1 + u ^ 2)) := by
      rw [h1pu2]
      have hrhs_eq : (1 / 2 : ℝ) * (u / (c ^ 2 / s ^ 2)) = u * s ^ 2 / (2 * c ^ 2) := by
        have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc_pos)
        have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs_pos)
        apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hc2_ne)
        have h1 : (u / (c ^ 2 / s ^ 2)) * (c ^ 2 / s ^ 2) = u :=
          div_mul_cancel₀ u (div_ne_zero hc2_ne hs2_ne)
        have h2 : (c ^ 2 / s ^ 2) * s ^ 2 = c ^ 2 := div_mul_cancel₀ _ hs2_ne
        have h3 : (u * s ^ 2 / (2 * c ^ 2)) * (2 * c ^ 2) = u * s ^ 2 :=
          div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hc2_ne)
        calc (1 / 2 : ℝ) * (u / (c ^ 2 / s ^ 2)) * (2 * c ^ 2)
            = (u / (c ^ 2 / s ^ 2)) * ((c ^ 2 / s ^ 2) * s ^ 2) := by rw [h2]; ring
          _ = ((u / (c ^ 2 / s ^ 2)) * (c ^ 2 / s ^ 2)) * s ^ 2 := by ring
          _ = u * s ^ 2 := by rw [h1]
          _ = (u * s ^ 2 / (2 * c ^ 2)) * (2 * c ^ 2) := h3.symm
      rw [hrhs_eq]
      have h2c2_pos : 0 < 2 * c ^ 2 := by positivity
      rw [div_lt_iff₀ h2c2_pos, div_mul_cancel₀ _ (ne_of_gt h2c2_pos)]
      exact mul_lt_mul_of_pos_left hcmt_sq_lt hu_pos
    dsimp only [M]
    linarith
  exact ⟨hpart1, hpart2⟩

/-! ### Part 4: Theorem W11-3B — `U₃ = 2` Exact Integral & Lock 3 / Carathéodory Certificates -/

/-- **Exact `U₃ = 2` Zero-Mean Univalence Integral** (Report 32, Theorem W11-3B Eq. (12)):
    `3 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) = 2`. -/
theorem zero_mean_u3_integral_exact :
    (3 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) = 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - t ^ 2) t := by
    intro t _
    have hcu : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 3).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    exact (hasDerivAt_id' t).sub hcu
  have hcont : Continuous (fun t : ℝ => 1 - t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
  norm_num

/-- **All-`n ≥ 3` Bounded-Aspect-Ratio Zero-Mean Closure** (Report 32, Theorem W11-3B(2)):
    Whenever `0 < L`, `0 < ζ₀`, `0 < U`, `U ≤ n * r`, and `L / ζ₀ < U`, we obtain
    `1 < (n * r) / (L / ζ₀)` (in particular `L / ζ₀ < 2` closes all `n ≥ 3` once `2 ≤ n * r`). -/
theorem zero_mean_aspect_ratio_closure {L ζ₀ U nr : ℝ}
    (hL : 0 < L) (hζ : 0 < ζ₀) (hU : U ≤ nr) (haspect : L / ζ₀ < U) :
    (1 : ℝ) < nr / (L / ζ₀) := by
  have hden_pos : 0 < L / ζ₀ := div_pos hL hζ
  rw [one_lt_div hden_pos]
  linarith

/-- **Master Lock 3 `n = 15` Crossing & Exact `n = 13` Odd-Degree Floor Certificate**
    (Report 32, Theorem W11-3B(3)):
    1. `(4 : ℝ) ^ 15 < (9 / 2 : ℝ) ^ 14` (certifying `1 < (1 / 4) * U₁₅ ^ (14 / 15)` since
       `U₁₅ ≈ 4.5442 > 9 / 2`);
    2. For every `U ≥ 9 / 2`, `1 < (1 / 4 : ℝ) * U ^ ((14 : ℝ) / 15)`;
    3. Exact `n = 13` odd-degree floor: `((4096 : ℝ) / 924) ^ 12 < (4 : ℝ) ^ 13`. -/
theorem zero_mean_lock3_n15_certificate :
    (4 : ℝ) ^ 15 < (9 / 2 : ℝ) ^ 14 ∧
    (∀ U : ℝ, (9 / 2 : ℝ) ≤ U → (1 : ℝ) < (1 / 4 : ℝ) * U ^ ((14 : ℝ) / 15)) ∧
    ((4096 : ℝ) / 924) ^ 12 < (4 : ℝ) ^ 13 := by
  have h15 : (4 : ℝ) ^ 15 < (9 / 2 : ℝ) ^ 14 := by norm_num
  have h13 : ((4096 : ℝ) / 924) ^ 12 < (4 : ℝ) ^ 13 := by norm_num
  refine ⟨h15, ?_, h13⟩
  intro U hU
  have hU_pos : 0 < U := by linarith
  have hpow14 : (4 : ℝ) ^ 15 < U ^ 14 :=
    lt_of_lt_of_le h15 (pow_le_pow_left₀ (by norm_num) hU 14)
  have hprod_nn : 0 ≤ (1 / 4 : ℝ) * U ^ ((14 : ℝ) / 15) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hU_pos) _)
  have hpow15 : ((1 / 4 : ℝ) * U ^ ((14 : ℝ) / 15)) ^ 15 = U ^ 14 / (4 : ℝ) ^ 15 := by
    have hUr : (U ^ ((14 : ℝ) / 15)) ^ (15 : ℕ) = U ^ (14 : ℕ) := by
      rw [← Real.rpow_natCast (U ^ ((14 : ℝ) / 15)) 15, ← Real.rpow_mul (le_of_lt hU_pos)]
      have hexp : ((14 : ℝ) / 15) * ((15 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, div_pow, one_pow, hUr]
    ring
  have hgt1_pow15 : (1 : ℝ) < ((1 / 4 : ℝ) * U ^ ((14 : ℝ) / 15)) ^ 15 := by
    rw [hpow15, one_lt_div (by norm_num : (0 : ℝ) < (4 : ℝ) ^ 15)]
    exact hpow14
  by_contra hle
  push Not at hle
  have hpow_le : ((1 / 4 : ℝ) * U ^ ((14 : ℝ) / 15)) ^ 15 ≤ (1 : ℝ) ^ 15 :=
    pow_le_pow_left₀ hprod_nn hle 15
  rw [one_pow] at hpow_le
  linarith

/-- **Carathéodory Zero-Mean `n = 6` Crossing Certificate** (Report 32, Theorem W11-3B(3)):
    1. `(4 : ℝ) ^ 6 < 27 * (14 / 5 : ℝ) ^ 5` (certifying `1 < (√3 / 4) * U₆ ^ (5 / 6)` since
       `U₆ ≈ 2.8983 > 14 / 5 = 2.8`);
    2. For every `U ≥ 14 / 5`, `1 < (Real.sqrt 3 / 4) * U ^ ((5 : ℝ) / 6)`. -/
theorem zero_mean_caratheodory_n6_certificate :
    (4 : ℝ) ^ 6 < 27 * (14 / 5 : ℝ) ^ 5 ∧
    (∀ U : ℝ, (14 / 5 : ℝ) ≤ U → (1 : ℝ) < (Real.sqrt 3 / 4) * U ^ ((5 : ℝ) / 6)) := by
  have h6 : (4 : ℝ) ^ 6 < 27 * (14 / 5 : ℝ) ^ 5 := by norm_num
  refine ⟨h6, ?_⟩
  intro U hU
  have hU_pos : 0 < U := by linarith
  have hpow5 : (4 : ℝ) ^ 6 < 27 * U ^ 5 :=
    lt_of_lt_of_le h6 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hU 5) (by norm_num))
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_6 : (Real.sqrt 3) ^ 6 = 27 := by
    calc (Real.sqrt 3) ^ 6 = ((Real.sqrt 3) ^ 2) ^ 3 := by ring
      _ = (3 : ℝ) ^ 3 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ = 27 := by norm_num
  have hprod_nn : 0 ≤ (Real.sqrt 3 / 4) * U ^ ((5 : ℝ) / 6) :=
    mul_nonneg (div_nonneg (le_of_lt hsqrt3_pos) (by norm_num))
      (Real.rpow_nonneg (le_of_lt hU_pos) _)
  have hpow6 : ((Real.sqrt 3 / 4) * U ^ ((5 : ℝ) / 6)) ^ 6 = 27 * U ^ 5 / (4 : ℝ) ^ 6 := by
    have hUr : (U ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = U ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (U ^ ((5 : ℝ) / 6)) 6, ← Real.rpow_mul (le_of_lt hU_pos)]
      have hexp : ((5 : ℝ) / 6) * ((6 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, div_pow, hsqrt3_6, hUr]
    ring
  have hgt1_pow6 : (1 : ℝ) < ((Real.sqrt 3 / 4) * U ^ ((5 : ℝ) / 6)) ^ 6 := by
    rw [hpow6, one_lt_div (by norm_num : (0 : ℝ) < (4 : ℝ) ^ 6)]
    exact hpow5
  by_contra hle
  push Not at hle
  have hpow_le : ((Real.sqrt 3 / 4) * U ^ ((5 : ℝ) / 6)) ^ 6 ≤ (1 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hprod_nn hle 6
  rw [one_pow] at hpow_le
  linarith

/-! ### Part 5: Theorem W11-3C — 3-Line Induction Lemma & All-`P` Zero-Mean Closure (`n = 3..7`) -/

/-- Recursive real auxiliary function `F_m(r₀, ..., r_{m-1}) = ∑_j (1 - r_j ^ 2) * ∏_{k ≠ j} r_k`
    (Report 32, Theorem W11-3C(1)). -/
noncomputable def zeroMeanF : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, r =>
      r (Fin.last m) * zeroMeanF m (fun i => r i.castSucc) +
      (1 - r (Fin.last m) ^ 2) * (∏ i : Fin m, r i.castSucc)

/-- **Exact Erase-Sum Representation of `zeroMeanF`** (Report 32, Theorem W11-3C(1)):
    For every `m : ℕ` and `r : Fin m → ℝ`,
      `zeroMeanF m r = ∑ j : Fin m, (1 - r j ^ 2) * ∏ k ∈ Finset.univ.erase j, r k`. -/
theorem zeroMeanF_eq_sum_erase :
    ∀ (m : ℕ) (r : Fin m → ℝ),
      zeroMeanF m r = ∑ j : Fin m, (1 - r j ^ 2) * ∏ k ∈ Finset.univ.erase j, r k
  | 0, _ => by simp [zeroMeanF]
  | m + 1, r => by
    rw [zeroMeanF, Fin.sum_univ_castSucc, acf_prod_erase_last m r,
      zeroMeanF_eq_sum_erase m (fun i => r i.castSucc), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [acf_prod_erase_castSucc m r i]
    ring

/-- **3-Line Induction Lemma `F_m(r) ≤ 1 - ∏ r_k ^ 2`** (Report 32, Theorem W11-3C(1)):
    For every `m : ℕ` and every `r : Fin m → ℝ` with `∀ k, 0 ≤ r k ∧ r k ≤ 1`,
      `zeroMeanF m r ≤ 1 - ∏ k : Fin m, r k ^ 2`. -/
theorem zeroMeanF_le_one_sub_prod_sq :
    ∀ (m : ℕ) (r : Fin m → ℝ), (∀ k : Fin m, 0 ≤ r k ∧ r k ≤ 1) →
      zeroMeanF m r ≤ 1 - ∏ k : Fin m, r k ^ 2
  | 0, _, _ => by simp [zeroMeanF]
  | m + 1, r, hr => by
    rw [zeroMeanF, Fin.prod_univ_castSucc]
    set rm : ℝ := r (Fin.last m)
    set P : ℝ := ∏ i : Fin m, r i.castSucc
    have hrm0 : 0 ≤ rm := (hr (Fin.last m)).1
    have hrm1 : rm ≤ 1 := (hr (Fin.last m)).2
    have hP0 : 0 ≤ P := Finset.prod_nonneg (fun i _ => (hr i.castSucc).1)
    have hP1 : P ≤ 1 := acf_prod_le_one Finset.univ (fun i : Fin m => r i.castSucc)
      (fun i _ => (hr i.castSucc).1) (fun i _ => (hr i.castSucc).2)
    have hP_sq : ∏ i : Fin m, r i.castSucc ^ 2 = P ^ 2 := by
      dsimp only [P]
      rw [Finset.prod_pow]
    have hih : zeroMeanF m (fun i => r i.castSucc) ≤ 1 - P ^ 2 := by
      rw [← hP_sq]
      exact zeroMeanF_le_one_sub_prod_sq m (fun i => r i.castSucc) (fun i => hr i.castSucc)
    have hstep1 : rm * zeroMeanF m (fun i => r i.castSucc) + (1 - rm ^ 2) * P ≤
        rm * (1 - P ^ 2) + (1 - rm ^ 2) * P := by
      have hmul := mul_le_mul_of_nonneg_left hih hrm0
      linarith
    have hgap : 0 ≤ (1 - rm) * (1 - P) * (1 - rm * P) := by
      have h1rm : 0 ≤ 1 - rm := by linarith
      have h1P : 0 ≤ 1 - P := by linarith
      have hrmP : rm * P ≤ 1 := by
        calc rm * P ≤ 1 * 1 := mul_le_mul hrm1 hP1 hP0 (by norm_num)
          _ = 1 := one_mul 1
      have h1rmP : 0 ≤ 1 - rm * P := by linarith
      positivity
    have hid : (1 - P ^ 2 * rm ^ 2) - (rm * (1 - P ^ 2) + (1 - rm ^ 2) * P) =
        (1 - rm) * (1 - P) * (1 - rm * P) := by ring
    rw [hP_sq]
    linarith

/-- **Top Two Elementary Symmetric Polynomials `e_m` and `e_{m-1}`** (Report 32, Theorem W11-3C(1)):
    For every `m : ℕ` and `w : Fin m → ℂ`:
      1. `elemSym m w m = ∏ k : Fin m, w k`;
      2. Whenever `1 ≤ m`, `elemSym m w (m - 1) = ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, w k`. -/
theorem elemSym_top_and_sub_one :
    (∀ (m : ℕ) (w : Fin m → ℂ), elemSym m w m = ∏ k : Fin m, w k) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m) (w : Fin m → ℂ),
      elemSym m w (m - 1) = ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, w k) := by
  have htop : ∀ (m : ℕ) (w : Fin m → ℂ), elemSym m w m = ∏ k : Fin m, w k := by
    intro m
    induction m with
    | zero => intro w; simp [elemSym]
    | succ m ih =>
      intro w
      rw [elemSym, elemSym_eq_zero_of_lt m _ (m + 1) (by omega), zero_add, ih,
        Fin.prod_univ_castSucc, mul_comm]
  refine ⟨htop, ?_⟩
  intro m hm w
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, elemSym_zero_right]
      rw [Fin.sum_univ_one]
      have herase : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by
        ext x
        fin_cases x
        simp
      rw [herase, Finset.prod_empty]
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      have hih : elemSym (m' + 1) (fun i => w i.castSucc) m' =
          ∑ j : Fin (m' + 1), ∏ k ∈ Finset.univ.erase j, w k.castSucc := by
        simpa only [Nat.add_sub_cancel] using ih (by omega) (fun i => w i.castSucc)
      rw [elemSym, htop (m' + 1) (fun i => w i.castSucc), hih]
      symm
      rw [Fin.sum_univ_castSucc, acf_prod_erase_last (m' + 1) w, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact acf_prod_erase_castSucc (m' + 1) w i

/-- **Full Complex Zero-Mean Elementary Symmetric Induction Bound** (Report 32, Theorem W11-3C Eq. (13)):
    For every `m ≥ 1` and `w : Fin m → ℂ` with `∑ j, w j = -1` and `∀ j, ‖w j‖ ≤ 1`:
      `‖elemSym m w (m - 1) + elemSym m w m‖ ≤ 1 - ‖elemSym m w m‖ ^ 2` and
      `‖elemSym m w (m - 1) + elemSym m w m‖ ≤ 1`. -/
theorem zero_mean_elemSym_induction_bound {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℂ)
    (hsum : ∑ j : Fin m, w j = -1) (hw : ∀ j : Fin m, ‖w j‖ ≤ 1) :
    ‖elemSym m w (m - 1) + elemSym m w m‖ ≤ 1 - ‖elemSym m w m‖ ^ 2 ∧
    ‖elemSym m w (m - 1) + elemSym m w m‖ ≤ 1 := by
  have hconj_sum : ∑ j : Fin m, starRingEnd ℂ (w j) = -1 := by
    rw [← map_sum (starRingEnd ℂ), hsum, map_neg, map_one]
  have hem : elemSym m w m = ∏ k : Fin m, w k := elemSym_top_and_sub_one.1 m w
  have hem1 : elemSym m w (m - 1) = ∑ j : Fin m, ∏ k ∈ Finset.univ.erase j, w k :=
    elemSym_top_and_sub_one.2 m hm w
  have hem_rew : elemSym m w m =
      -(∑ j : Fin m, ((‖w j‖ ^ 2 : ℝ) : ℂ) * ∏ k ∈ Finset.univ.erase j, w k) := by
    calc elemSym m w m = -((-1 : ℂ) * ∏ k : Fin m, w k) := by rw [hem]; ring
      _ = -((∑ j : Fin m, starRingEnd ℂ (w j)) * ∏ k : Fin m, w k) := by rw [hconj_sum]
      _ = -(∑ j : Fin m, starRingEnd ℂ (w j) * ∏ k : Fin m, w k) := by rw [Finset.sum_mul]
      _ = -(∑ j : Fin m, ((‖w j‖ ^ 2 : ℝ) : ℂ) * ∏ k ∈ Finset.univ.erase j, w k) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [← acf_mul_prod_erase w j, ← mul_assoc, acf_star_mul_self]
  have hcomb : elemSym m w (m - 1) + elemSym m w m =
      ∑ j : Fin m, (((1 - ‖w j‖ ^ 2 : ℝ) : ℂ)) * ∏ k ∈ Finset.univ.erase j, w k := by
    rw [hem1, hem_rew, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    push_cast
    ring
  have hnorm_le : ‖elemSym m w (m - 1) + elemSym m w m‖ ≤ zeroMeanF m (fun k => ‖w k‖) := by
    rw [hcomb, zeroMeanF_eq_sum_erase]
    calc ‖∑ j : Fin m, (((1 - ‖w j‖ ^ 2 : ℝ) : ℂ)) * ∏ k ∈ Finset.univ.erase j, w k‖
        ≤ ∑ j : Fin m, ‖(((1 - ‖w j‖ ^ 2 : ℝ) : ℂ)) * ∏ k ∈ Finset.univ.erase j, w k‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin m, (1 - ‖w j‖ ^ 2) * ∏ k ∈ Finset.univ.erase j, ‖w k‖ := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have h1mw_nn : 0 ≤ 1 - ‖w j‖ ^ 2 := by
            have hsq : ‖w j‖ ^ 2 ≤ 1 := by
              calc ‖w j‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw j) 2
                _ = 1 := one_pow 2
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1mw_nn, norm_prod]
  have hF_le := zeroMeanF_le_one_sub_prod_sq m (fun k => ‖w k‖) (fun k => ⟨norm_nonneg _, hw k⟩)
  have hprod_sq : ∏ k : Fin m, ‖w k‖ ^ 2 = ‖elemSym m w m‖ ^ 2 := by
    rw [hem, norm_prod, Finset.prod_pow]
  rw [hprod_sq] at hF_le
  have hbound : ‖elemSym m w (m - 1) + elemSym m w m‖ ≤ 1 - ‖elemSym m w m‖ ^ 2 :=
    le_trans hnorm_le hF_le
  exact ⟨hbound, by linarith [sq_nonneg ‖elemSym m w m‖]⟩

/-- **Exact `n = 7` Quadratic Maximum Identity & Bound** (Report 32, Theorem W11-3C):
    For every `u : ℝ`,
      `17 / 294 - ((1 - u ^ 2) / 30 + 2 * u / 35) = (7 * u - 6) ^ 2 / 1470` and
      `(1 - u ^ 2) / 30 + 2 * u / 35 ≤ 17 / 294`. -/
theorem zero_mean_n7_quad_max_bound (u : ℝ) :
    (17 / 294 : ℝ) - ((1 - u ^ 2) / 30 + 2 * u / 35) = (7 * u - 6) ^ 2 / 1470 ∧
    (1 - u ^ 2) / 30 + 2 * u / 35 ≤ 17 / 294 := by
  have hid : (17 / 294 : ℝ) - ((1 - u ^ 2) / 30 + 2 * u / 35) = (7 * u - 6) ^ 2 / 1470 := by ring
  have hnn : 0 ≤ (7 * u - 6) ^ 2 / 1470 := div_nonneg (sq_nonneg _) (by norm_num)
  exact ⟨hid, by linarith⟩

/-- **Unconditional All-`P` Zero-Mean Closure for `n = 3, 4, 5`** (Report 32, Theorem W11-3C Eq. (14)):
    1. `n = 3`: `‖(3 : ℂ) * (2 / 3 : ℂ)‖ = 2`;
    2. `n = 4`: `‖e₂‖ ≤ 1 → 7 / 3 ≤ ‖(4 : ℂ) * ((2 / 3 : ℂ) + e₂ / 12)‖`;
    3. `n = 5`: `‖p₂‖ ≤ 3 → ‖e₃‖ ≤ 1 → 9 / 4 ≤ ‖(5 : ℂ) * ((2 / 3 : ℂ) + ((1 - p₂) / 2) / 12 - e₃ / 20)‖`. -/
theorem zero_mean_n3_n4_n5_closure :
    ‖(3 : ℂ) * (2 / 3 : ℂ)‖ = 2 ∧
    (∀ e₂ : ℂ, ‖e₂‖ ≤ 1 → (7 / 3 : ℝ) ≤ ‖(4 : ℂ) * ((2 / 3 : ℂ) + e₂ / 12)‖) ∧
    (∀ p₂ e₃ : ℂ, ‖p₂‖ ≤ 3 → ‖e₃‖ ≤ 1 →
      (9 / 4 : ℝ) ≤ ‖(5 : ℂ) * ((2 / 3 : ℂ) + ((1 - p₂) / 2) / 12 - e₃ / 20)‖) := by
  refine ⟨?_, ?_, ?_⟩
  · have hval : (3 : ℂ) * (2 / 3 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · intro e₂ he₂
    have hsplit : (4 : ℂ) * ((2 / 3 : ℂ) + e₂ / 12) = ((8 / 3 : ℝ) : ℂ) - (-e₂ / 3) := by
      push_cast; ring
    rw [hsplit]
    have htri := acf_norm_sub_ge (((8 / 3 : ℝ) : ℂ)) (-e₂ / 3)
    have hnorm83 : ‖((8 / 3 : ℝ) : ℂ)‖ = 8 / 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hnorm_rem : ‖-e₂ / 3‖ ≤ 1 / 3 := by
      have h3 : ‖(3 : ℂ)‖ = 3 := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [norm_div, norm_neg, h3]
      linarith
    linarith
  · intro p₂ e₃ hp₂ he₃
    have hsplit : (5 : ℂ) * ((2 / 3 : ℂ) + ((1 - p₂) / 2) / 12 - e₃ / 20) =
        ((85 / 24 : ℝ) : ℂ) - ((5 / 24 : ℂ) * p₂ + (1 / 4 : ℂ) * e₃) := by
      push_cast; ring
    rw [hsplit]
    have htri := acf_norm_sub_ge (((85 / 24 : ℝ) : ℂ)) ((5 / 24 : ℂ) * p₂ + (1 / 4 : ℂ) * e₃)
    have hmain : ‖((85 / 24 : ℝ) : ℂ)‖ = 85 / 24 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hrem : ‖(5 / 24 : ℂ) * p₂ + (1 / 4 : ℂ) * e₃‖ ≤ 7 / 8 := by
      have hadd := norm_add_le ((5 / 24 : ℂ) * p₂) ((1 / 4 : ℂ) * e₃)
      have hc1 : ‖(5 / 24 : ℂ)‖ = 5 / 24 := by
        rw [show (5 / 24 : ℂ) = ((5 / 24 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
        norm_num
      have hc2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [norm_mul, norm_mul, hc1, hc2] at hadd
      linarith
    linarith

/-- **Unconditional All-`P` Zero-Mean Closure for `n = 6, 7`** (Report 32, Theorem W11-3C Eq. (14)):
    1. Exact Newton reduction: `((1 - p₂) / 2) / 12 - ((-1 + 3 p₂ + 2 p₃) / 6) / 20 = 1 / 20 - p₂ / 15 - p₃ / 60`;
    2. `n = 6`: `‖p₂‖ ≤ 4 → ‖p₃‖ ≤ 4 → ‖e₄‖ ≤ 1 → 21 / 10 ≤ ‖6 * (43 / 60 - p₂ / 15 - p₃ / 60 + e₄ / 30)‖`;
    3. `n = 7`: `‖p₂‖ ≤ 5 → ‖p₃‖ ≤ 5 → ‖e₅‖ ≤ 1 → ‖e₄ + e₅‖ ≤ 1 - ‖e₅‖ ^ 2 →
       178 / 105 ≤ ‖7 * (43 / 60 - p₂ / 15 - p₃ / 60 + e₄ / 30 - e₅ / 42)‖` and `1 < 178 / 105`. -/
theorem zero_mean_n6_n7_closure :
    (∀ p₂ p₃ : ℂ,
      ((1 - p₂) / 2) / 12 - ((-1 + 3 * p₂ + 2 * p₃) / 6) / 20 = 1 / 20 - p₂ / 15 - p₃ / 60) ∧
    (∀ p₂ p₃ e₄ : ℂ, ‖p₂‖ ≤ 4 → ‖p₃‖ ≤ 4 → ‖e₄‖ ≤ 1 →
      (21 / 10 : ℝ) ≤ ‖(6 : ℂ) * ((43 / 60 : ℂ) - p₂ / 15 - p₃ / 60 + e₄ / 30)‖) ∧
    (∀ p₂ p₃ e₄ e₅ : ℂ, ‖p₂‖ ≤ 5 → ‖p₃‖ ≤ 5 → ‖e₅‖ ≤ 1 →
      ‖e₄ + e₅‖ ≤ 1 - ‖e₅‖ ^ 2 →
      (178 / 105 : ℝ) ≤ ‖(7 : ℂ) * ((43 / 60 : ℂ) - p₂ / 15 - p₃ / 60 + e₄ / 30 - e₅ / 42)‖) ∧
    (1 : ℝ) < 178 / 105 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro p₂ p₃
    ring
  · intro p₂ p₃ e₄ hp₂ hp₃ he₄
    have hsplit : (6 : ℂ) * ((43 / 60 : ℂ) - p₂ / 15 - p₃ / 60 + e₄ / 30) =
        ((43 / 10 : ℝ) : ℂ) - ((2 / 5 : ℂ) * p₂ + (1 / 10 : ℂ) * p₃ - (1 / 5 : ℂ) * e₄) := by
      push_cast; ring
    rw [hsplit]
    have htri := acf_norm_sub_ge (((43 / 10 : ℝ) : ℂ))
      ((2 / 5 : ℂ) * p₂ + (1 / 10 : ℂ) * p₃ - (1 / 5 : ℂ) * e₄)
    have hmain : ‖((43 / 10 : ℝ) : ℂ)‖ = 43 / 10 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hrem : ‖(2 / 5 : ℂ) * p₂ + (1 / 10 : ℂ) * p₃ - (1 / 5 : ℂ) * e₄‖ ≤ 22 / 10 := by
      have h1 := norm_sub_le ((2 / 5 : ℂ) * p₂ + (1 / 10 : ℂ) * p₃) ((1 / 5 : ℂ) * e₄)
      have h2 := norm_add_le ((2 / 5 : ℂ) * p₂) ((1 / 10 : ℂ) * p₃)
      have hc1 : ‖(2 / 5 : ℂ)‖ = 2 / 5 := by
        rw [show (2 / 5 : ℂ) = ((2 / 5 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      have hc2 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by
        rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      have hc3 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by
        rw [show (1 / 5 : ℂ) = ((1 / 5 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [norm_mul, hc3] at h1
      rw [norm_mul, norm_mul, hc1, hc2] at h2
      linarith
    linarith
  · intro p₂ p₃ e₄ e₅ hp₂ hp₃ _he₅ hcomb
    have htail_id : e₄ / 30 - e₅ / 42 = (1 / 30 : ℂ) * (e₄ + e₅) - (2 / 35 : ℂ) * e₅ := by ring
    have htail_bnd : ‖e₄ / 30 - e₅ / 42‖ ≤ 17 / 294 := by
      rw [htail_id]
      have h1 := norm_sub_le ((1 / 30 : ℂ) * (e₄ + e₅)) ((2 / 35 : ℂ) * e₅)
      have hc1 : ‖(1 / 30 : ℂ)‖ = 1 / 30 := by
        rw [show (1 / 30 : ℂ) = ((1 / 30 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      have hc2 : ‖(2 / 35 : ℂ)‖ = 2 / 35 := by
        rw [show (2 / 35 : ℂ) = ((2 / 35 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [norm_mul, norm_mul, hc1, hc2] at h1
      have hq := (zero_mean_n7_quad_max_bound ‖e₅‖).2
      linarith
    have hsplit : (7 : ℂ) * ((43 / 60 : ℂ) - p₂ / 15 - p₃ / 60 + e₄ / 30 - e₅ / 42) =
        ((301 / 60 : ℝ) : ℂ) -
          ((7 / 15 : ℂ) * p₂ + (7 / 60 : ℂ) * p₃ - (7 : ℂ) * (e₄ / 30 - e₅ / 42)) := by
      push_cast; ring
    rw [hsplit]
    have htri := acf_norm_sub_ge (((301 / 60 : ℝ) : ℂ))
      ((7 / 15 : ℂ) * p₂ + (7 / 60 : ℂ) * p₃ - (7 : ℂ) * (e₄ / 30 - e₅ / 42))
    have hmain : ‖((301 / 60 : ℝ) : ℂ)‖ = 301 / 60 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hrem : ‖(7 / 15 : ℂ) * p₂ + (7 / 60 : ℂ) * p₃ - (7 : ℂ) * (e₄ / 30 - e₅ / 42)‖ ≤
        7 * (5 / 15 + 5 / 60 + 17 / 294) := by
      have h1 := norm_sub_le ((7 / 15 : ℂ) * p₂ + (7 / 60 : ℂ) * p₃)
        ((7 : ℂ) * (e₄ / 30 - e₅ / 42))
      have h2 := norm_add_le ((7 / 15 : ℂ) * p₂) ((7 / 60 : ℂ) * p₃)
      have hc1 : ‖(7 / 15 : ℂ)‖ = 7 / 15 := by
        rw [show (7 / 15 : ℂ) = ((7 / 15 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      have hc2 : ‖(7 / 60 : ℂ)‖ = 7 / 60 := by
        rw [show (7 / 60 : ℂ) = ((7 / 60 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]; norm_num
      have hc3 : ‖(7 : ℂ)‖ = 7 := by
        rw [show (7 : ℂ) = ((7 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [norm_mul, hc3] at h1
      rw [norm_mul, norm_mul, hc1, hc2] at h2
      linarith
    linarith

end DualSmaleAsymptotic
