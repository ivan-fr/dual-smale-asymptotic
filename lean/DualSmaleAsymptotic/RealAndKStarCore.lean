/-
  DualSmaleAsymptotic/RealAndKStarCore.lean

  Pure-kernel Lean 4.36.0 formalization of Report 32 Part I (Wave-11 Final δ₀ v2.0 Endgame,
  Theorems W11-1A & W11-1B):
    1. Real-Coefficient Factor Lower Bounds & All-`n` Degree Bounds (`Theorem W11-1A(1)–(2)`):
         - Pointwise factor bounds on `[0, a₁]`: positive real factors `1 - a₁ u / a ≥ 1 - u`,
           negative real factors `1 + t / b ≥ 1`, imaginary pairs `1 + t ^ 2 / γ ^ 2 ≥ 1`,
           LHP pairs `1 - 2 c t / r + t ^ 2 / r ^ 2 ≥ 1`, outer RHP pairs (`r ≥ a₁`)
           `1 - 2 c t / r + t ^ 2 / r ^ 2 = (1 - t / r) ^ 2 + 2 (1 - c) t / r ≥ (1 - u) ^ 2`,
           and strict positivity of non-real conjugate pair factors on all of `ℝ`.
         - Exact unit power integral `∫ u in 0..1, (1 - u) ^ m = 1 / (m + 1)` and finite-product
           integral lower bound `1 / (p + 1) ≤ ∫ u in 0..1, ∏ j, (1 - a₁ u / a j)`.
         - Universal two-ray degree bound `3 / 2 ≤ 2 n / (n + 1) ≤ max (n / (p + 1)) (n / (q + 1))`
           for `p + q = n - 1, p ≥ 1, q ≥ 1, n ≥ 3`, and single-ray + imaginary-pair bound
           `1 < n / (n - 2 c)` for `c ≥ 1, 2 c < n`.
    2. Inner-Core Logarithmic Inequalities & Exponential Core Integral (`Theorem W11-1A(2)`):
         - Exact FTC proof of `0 ≤ log (1 - x) + x + x ^ 2` for `x ∈ [0, 1 / 2]`
           (via `g'(t) = t (1 - 2 t) / (1 - t) ≥ 0`) and `y - y ^ 2 / 2 ≤ log (1 + y)` for `y ≥ 0`
           (via `g'(t) = t ^ 2 / (1 + t) ≥ 0`).
         - Finite-sum opposing-drift inner-core bound
           `-(∑ a_j⁻² + ∑ b_ℓ⁻²) t ^ 2 ≤ ∑ log (1 - t / a_j) + ∑ log (1 + t / b_ℓ)`.
         - Pointwise and integrated Gaussian core bound `T * exp (-1) ≤ ∫ t in 0..T, exp (-Σ₂ t ^ 2)`
           whenever `Σ₂ * T ^ 2 ≤ 1`.
    3. Universal `k`-Star Real-Ray Telescoping Product, Bernoulli Integral, Quadrupole Max,
       & V-Shape Conformal Origin Exponent (`Theorem W11-1B`):
         - Recursive Beta telescoping product `kStarBeta k m` with `B(k, 1) = k`, strict
           monotonicity `B(k, m) < B(k, m + 1)`, universal floor `2 ≤ k ≤ B(k, m)` for `k ≥ 2, m ≥ 1`,
           and exact `k = 2` central-binomial values `2, 8 / 3, 16 / 5`.
         - Exact `k`-star Bernoulli integral `∫ t in 0..ρ, (1 - t ^ k / ρ ^ k) = (k / (k + 1)) * ρ`
           and finite Weierstrass product lower bound `1 - t ^ k ∑ r_j⁻ᵏ ≤ ∏ (1 - t ^ k / r_j ^ k)`.
         - Exact quadrupole amplitude maximum `x * √(1 - x ^ 2) ≤ 1 / 2` on `[0, 1]`, attained at
           `x = 1 / √2`.
         - V-shape conformal origin exponent `vShapeOriginExp a = 1 / (2 * (1 - a)) ∈ (1 / 2, 1)`
           and strict monotonicity on `(0, 1 / 2)`.
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.EffectiveLockCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Helpers -/

private lemma rk_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ k ∈ s, 0 ≤ f k) (hfg : ∀ k ∈ s, f k ≤ g k) :
    ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hft : 0 ≤ ∏ k ∈ t, f k :=
      Finset.prod_nonneg (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hih : ∏ k ∈ t, f k ≤ ∏ k ∈ t, g k :=
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
         (fun k hk => hfg k (Finset.mem_insert_of_mem hk))
    exact mul_le_mul hfga hih hft hga

private lemma rk_weierstrass_one_sub_prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) (hx_nn : ∀ j ∈ s, 0 ≤ x j) (hsum : ∑ j ∈ s, x j ≤ 1) :
    1 - ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 - x j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa_nn : 0 ≤ x a := hx_nn a (Finset.mem_insert_self a t)
    have hxt_nn : ∀ j ∈ t, 0 ≤ x j := fun j hj => hx_nn j (Finset.mem_insert_of_mem hj)
    have hSt_nn : 0 ≤ ∑ j ∈ t, x j := Finset.sum_nonneg hxt_nn
    rw [Finset.sum_insert ha] at hsum
    have hSt_le : ∑ j ∈ t, x j ≤ 1 := by linarith
    have h1xa_nn : 0 ≤ 1 - x a := by linarith
    have hih : 1 - ∑ j ∈ t, x j ≤ ∏ j ∈ t, (1 - x j) := ih hxt_nn hSt_le
    have hmul : (1 - x a) * (1 - ∑ j ∈ t, x j) ≤ (1 - x a) * ∏ j ∈ t, (1 - x j) :=
      mul_le_mul_of_nonneg_left hih h1xa_nn
    have hcross : 0 ≤ x a * ∑ j ∈ t, x j := mul_nonneg hxa_nn hSt_nn
    have hid : (1 - x a) * (1 - ∑ j ∈ t, x j) = 1 - (x a + ∑ j ∈ t, x j) + x a * ∑ j ∈ t, x j := by
      ring
    linarith

/-! ### Part 1: Real-Coefficient Factor Lower Bounds & Degree Bounds (`Theorem W11-1A`) -/

/-- **Positive Real Factor Lower Bound** (Report 32, Theorem W11-1A):
    For `0 < a₁ ≤ a` and `u ∈ [0, 1]`, `0 ≤ 1 - u` and `1 - u ≤ 1 - (a₁ * u) / a`. -/
theorem real_pos_factor_lower_bound {a₁ a u : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - u ∧ 1 - u ≤ 1 - (a₁ * u) / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le ha₁ ha
  have hdiv : (a₁ * u) / a ≤ u := by
    rw [div_le_iff₀ ha_pos]
    calc a₁ * u ≤ a * u := mul_le_mul_of_nonneg_right ha hu0
      _ = u * a := mul_comm a u
  exact ⟨by linarith, by linarith⟩

/-- **Negative Real Factor Lower Bound** (Report 32, Theorem W11-1A):
    For `b > 0` and `t ≥ 0`, `1 ≤ 1 + t / b`, strictly `1 < 1 + t / b` when `t > 0`. -/
theorem real_neg_factor_lower_bound {b t : ℝ} (hb : 0 < b) (ht0 : 0 ≤ t) :
    1 ≤ 1 + t / b ∧ (0 < t → 1 < 1 + t / b) := by
  have hnn : 0 ≤ t / b := div_nonneg ht0 (le_of_lt hb)
  refine ⟨by linarith, fun ht => ?_⟩
  have hpos : 0 < t / b := div_pos ht hb
  linarith

/-- **Imaginary Conjugate Pair Factor Lower Bound** (Report 32, Theorem W11-1A):
    For `γ ≠ 0` and every `t : ℝ`, `1 ≤ 1 + t ^ 2 / γ ^ 2`, strictly `> 1` when `t ≠ 0`. -/
theorem imag_pair_factor_lower_bound {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    1 ≤ 1 + t ^ 2 / γ ^ 2 ∧ (t ≠ 0 → 1 < 1 + t ^ 2 / γ ^ 2) := by
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hnn : 0 ≤ t ^ 2 / γ ^ 2 := div_nonneg (sq_nonneg t) (le_of_lt hγ2)
  refine ⟨by linarith, fun ht => ?_⟩
  have hpos : 0 < t ^ 2 / γ ^ 2 := div_pos (sq_pos_of_ne_zero ht) hγ2
  linarith

/-- **Closed-LHP Conjugate Pair Factor Lower Bound** (Report 32, Theorem W11-1A):
    For `r > 0`, `c ≤ 0` (`c = cos θ`), and `t ≥ 0`,
      `1 ≤ 1 - 2 * c * t / r + t ^ 2 / r ^ 2`, strictly `> 1` when `t > 0`. -/
theorem lhp_pair_factor_lower_bound {r c t : ℝ} (hr : 0 < r) (hc : c ≤ 0) (ht0 : 0 ≤ t) :
    1 ≤ 1 - 2 * c * t / r + t ^ 2 / r ^ 2 ∧ (0 < t → 1 < 1 - 2 * c * t / r + t ^ 2 / r ^ 2) := by
  have hlin : 0 ≤ (-2 * c) * t / r := div_nonneg (mul_nonneg (by linarith) ht0) (le_of_lt hr)
  have hsq_nn : 0 ≤ t ^ 2 / r ^ 2 := div_nonneg (sq_nonneg t) (sq_nonneg r)
  have hid : 1 - 2 * c * t / r + t ^ 2 / r ^ 2 = 1 + (-2 * c) * t / r + t ^ 2 / r ^ 2 := by ring
  refine ⟨by linarith, fun ht => ?_⟩
  have hsq_pos : 0 < t ^ 2 / r ^ 2 := div_pos (sq_pos_of_pos ht) (sq_pos_of_pos hr)
  linarith

/-- **Outer RHP Conjugate Pair Identity & Lower Bound** (Report 32, Theorem W11-1A):
    For `0 < a₁ ≤ r`, `c ≤ 1` (`c = cos θ`), and `u ∈ [0, 1]`:
      `1 - 2 c (a₁ u) / r + (a₁ u) ^ 2 / r ^ 2 = (1 - (a₁ u) / r) ^ 2 + 2 (1 - c) (a₁ u) / r`,
    and `(1 - u) ^ 2 ≤ 1 - 2 c (a₁ u) / r + (a₁ u) ^ 2 / r ^ 2`. -/
theorem rhp_pair_factor_exact_and_lower_bound {a₁ r c u : ℝ}
    (ha₁ : 0 < a₁) (hr : a₁ ≤ r) (hc : c ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - 2 * c * (a₁ * u) / r + (a₁ * u) ^ 2 / r ^ 2 =
      (1 - (a₁ * u) / r) ^ 2 + 2 * (1 - c) * (a₁ * u) / r ∧
    (1 - u) ^ 2 ≤ 1 - 2 * c * (a₁ * u) / r + (a₁ * u) ^ 2 / r ^ 2 := by
  have hid : 1 - 2 * c * (a₁ * u) / r + (a₁ * u) ^ 2 / r ^ 2 =
      (1 - (a₁ * u) / r) ^ 2 + 2 * (1 - c) * (a₁ * u) / r := by ring
  have hpos := real_pos_factor_lower_bound ha₁ hr hu0 hu1
  have hsq : (1 - u) ^ 2 ≤ (1 - (a₁ * u) / r) ^ 2 := pow_le_pow_left₀ hpos.1 hpos.2 2
  have hr_pos : 0 < r := lt_of_lt_of_le ha₁ hr
  have hrem : 0 ≤ 2 * (1 - c) * (a₁ * u) / r :=
    div_nonneg (mul_nonneg (by linarith) (mul_nonneg (le_of_lt ha₁) hu0)) (le_of_lt hr_pos)
  exact ⟨hid, by linarith⟩

/-- **Strict Positivity of Non-Real Conjugate Pair Factors on `ℝ`** (Report 32, Theorem W11-1A):
    For `r > 0`, `sin θ ≠ 0`, and every `t : ℝ`,
      `1 - 2 cos θ * t / r + t ^ 2 / r ^ 2 = (1 - t * cos θ / r) ^ 2 + (t * sin θ / r) ^ 2 > 0`. -/
theorem complex_pair_strict_pos_all_real {r θ : ℝ} (hr : 0 < r) (hsin : Real.sin θ ≠ 0) (t : ℝ) :
    1 - 2 * Real.cos θ * t / r + t ^ 2 / r ^ 2 =
      (1 - t * Real.cos θ / r) ^ 2 + (t * Real.sin θ / r) ^ 2 ∧
    0 < 1 - 2 * Real.cos θ * t / r + t ^ 2 / r ^ 2 := by
  have hid : 1 - 2 * Real.cos θ * t / r + t ^ 2 / r ^ 2 =
      (1 - t * Real.cos θ / r) ^ 2 + (t * Real.sin θ / r) ^ 2 := by
    symm
    calc (1 - t * Real.cos θ / r) ^ 2 + (t * Real.sin θ / r) ^ 2
        = 1 - 2 * Real.cos θ * t / r + (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (t ^ 2 / r ^ 2) := by
          ring
      _ = 1 - 2 * Real.cos θ * t / r + 1 * (t ^ 2 / r ^ 2) := by
          rw [Real.cos_sq_add_sin_sq]
      _ = 1 - 2 * Real.cos θ * t / r + t ^ 2 / r ^ 2 := by ring
  refine ⟨hid, ?_⟩
  rw [hid]
  by_cases ht : t = 0
  · rw [ht]
    simp only [zero_mul, zero_div, sub_zero]
    norm_num
  · have h1 : 0 ≤ (1 - t * Real.cos θ / r) ^ 2 := sq_nonneg _
    have h2 : 0 < (t * Real.sin θ / r) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero ht hsin) (ne_of_gt hr))
    linarith

/-- **Exact Unit Power Integral** (Report 32, Theorem W11-1A):
    For every `m : ℕ`, `∫ u in (0 : ℝ)..1, (1 - u) ^ m = 1 / ((m : ℝ) + 1)`. -/
theorem integral_one_sub_pow_unit_exact (m : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ m = 1 / ((m : ℝ) + 1) := by
  have h := integral_one_sub_pow_nat (n := m + 1) (by omega) 1
  simp only [Nat.add_sub_cancel, sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero,
    Nat.cast_add, Nat.cast_one] at h
  exact h

/-- **Finite Positive-Real Product Integral Lower Bound** (Report 32, Theorem W11-1A):
    Given `0 < a₁` and `a : Fin p → ℝ` with `∀ j, a₁ ≤ a j`,
      `(1 - u) ^ p ≤ ∏ j, (1 - (a₁ * u) / a j)` on `[0, 1]`,
    and integrating over `[0, 1]` yields
      `1 / ((p : ℝ) + 1) ≤ ∫ u in (0 : ℝ)..1, ∏ j, (1 - (a₁ * u) / a j)`. -/
theorem real_prod_integral_lower_bound {p : ℕ} (a : Fin p → ℝ) {a₁ : ℝ}
    (ha₁ : 0 < a₁) (ha : ∀ j : Fin p, a₁ ≤ a j) :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 - u) ^ p ≤ ∏ j : Fin p, (1 - (a₁ * u) / a j)) ∧
    1 / ((p : ℝ) + 1) ≤ ∫ u in (0 : ℝ)..1, ∏ j : Fin p, (1 - (a₁ * u) / a j) := by
  have hpt : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 - u) ^ p ≤ ∏ j : Fin p, (1 - (a₁ * u) / a j) := by
    intro u hu0 hu1
    have hconst : (1 - u) ^ p = ∏ _j : Fin p, (1 - u) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    exact rk_prod_le_prod Finset.univ (fun _ => 1 - u) (fun j => 1 - (a₁ * u) / a j)
      (fun _ _ => by linarith)
      (fun j _ => (real_pos_factor_lower_bound ha₁ (ha j) hu0 hu1).2)
  refine ⟨hpt, ?_⟩
  have hcont1 : Continuous (fun u : ℝ => (1 - u) ^ p) := by fun_prop
  have hcont2 : Continuous (fun u : ℝ => ∏ j : Fin p, (1 - (a₁ * u) / a j)) := by fun_prop
  have hmono : ∫ u in (0 : ℝ)..1, (1 - u) ^ p ≤
      ∫ u in (0 : ℝ)..1, ∏ j : Fin p, (1 - (a₁ * u) / a j) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1)
      (fun u hu => hpt u hu.1 hu.2)
  rwa [integral_one_sub_pow_unit_exact p] at hmono

/-- **Universal Two-Ray Degree Bound** (Report 32, Theorem W11-1A Eq. (1)):
    For every `n ≥ 3` and `p, q ≥ 1` with `p + q = n - 1`:
      `3 / 2 ≤ 2 * n / (n + 1) ≤ max (n / (p + 1)) (n / (q + 1))`. -/
theorem real_two_ray_degree_bound {n p q : ℕ} (hn : 3 ≤ n) (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (hpq : p + q = n - 1) :
    (3 / 2 : ℝ) ≤ 2 * (n : ℝ) / ((n : ℝ) + 1) ∧
    2 * (n : ℝ) / ((n : ℝ) + 1) ≤
      max ((n : ℝ) / ((p : ℝ) + 1)) ((n : ℝ) / ((q : ℝ) + 1)) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h32 : (3 / 2 : ℝ) ≤ 2 * (n : ℝ) / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn1_pos]
    linarith
  have hpq_r : (p : ℝ) + (q : ℝ) + 1 = (n : ℝ) := by
    have hnat : p + q + 1 = n := by omega
    have hcast : ((p + q + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  have hmax : 2 * (n : ℝ) / ((n : ℝ) + 1) ≤
      max ((n : ℝ) / ((p : ℝ) + 1)) ((n : ℝ) / ((q : ℝ) + 1)) := by
    rcases le_total (p : ℝ) (q : ℝ) with hp_le | hq_le
    · have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have h2p : 2 * ((p : ℝ) + 1) ≤ (n : ℝ) + 1 := by linarith
      have hle : 2 * (n : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) / ((p : ℝ) + 1) := by
        rw [div_le_iff₀ hn1_pos]
        have hstep : (n : ℝ) * (2 * ((p : ℝ) + 1)) ≤ (n : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h2p (by linarith)
        have hcancel : (n : ℝ) / ((p : ℝ) + 1) * ((n : ℝ) + 1) * ((p : ℝ) + 1) =
            (n : ℝ) * ((n : ℝ) + 1) := by
          calc (n : ℝ) / ((p : ℝ) + 1) * ((n : ℝ) + 1) * ((p : ℝ) + 1)
              = ((n : ℝ) / ((p : ℝ) + 1) * ((p : ℝ) + 1)) * ((n : ℝ) + 1) := by ring
            _ = (n : ℝ) * ((n : ℝ) + 1) := by rw [div_mul_cancel₀ _ (ne_of_gt hp1_pos)]
        exact le_of_mul_le_mul_right (by linarith) hp1_pos
      exact le_trans hle (le_max_left _ _)
    · have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have h2q : 2 * ((q : ℝ) + 1) ≤ (n : ℝ) + 1 := by linarith
      have hle : 2 * (n : ℝ) / ((n : ℝ) + 1) ≤ (n : ℝ) / ((q : ℝ) + 1) := by
        rw [div_le_iff₀ hn1_pos]
        have hstep : (n : ℝ) * (2 * ((q : ℝ) + 1)) ≤ (n : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h2q (by linarith)
        have hcancel : (n : ℝ) / ((q : ℝ) + 1) * ((n : ℝ) + 1) * ((q : ℝ) + 1) =
            (n : ℝ) * ((n : ℝ) + 1) := by
          calc (n : ℝ) / ((q : ℝ) + 1) * ((n : ℝ) + 1) * ((q : ℝ) + 1)
              = ((n : ℝ) / ((q : ℝ) + 1) * ((q : ℝ) + 1)) * ((n : ℝ) + 1) := by ring
            _ = (n : ℝ) * ((n : ℝ) + 1) := by rw [div_mul_cancel₀ _ (ne_of_gt hq1_pos)]
        exact le_of_mul_le_mul_right (by linarith) hq1_pos
      exact le_trans hle (le_max_right _ _)
  exact ⟨h32, hmax⟩

/-- **Single-Ray + Imaginary-Pair Degree Bound** (Report 32, Theorem W11-1A(2)):
    Whenever `c ≥ 1` and `2 * c < n`, `1 < n / (n - 2 * c)`. -/
theorem real_one_ray_imag_pair_degree_bound {n c : ℕ} (hc : 1 ≤ c) (h2c : 2 * c < n) :
    (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 2 * (c : ℝ)) := by
  have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h2c_r : 2 * (c : ℝ) < (n : ℝ) := by exact_mod_cast h2c
  rw [one_lt_div (by linarith : (0 : ℝ) < (n : ℝ) - 2 * (c : ℝ))]
  linarith

/-! ### Part 2: Inner-Core Logarithmic Inequalities & Exponential Core Integral (`Theorem W11-1A(2)`) -/

/-- **Quadratic Lower Bound on `log (1 - x)` over `[0, 1 / 2]`** (Report 32, Theorem W11-1A(2)):
    For every `x ∈ [0, 1 / 2]`, `0 ≤ Real.log (1 - x) + x + x ^ 2`.
    Proved directly via FTC on `g(s) = log (1 - s) + s + s ^ 2` whose derivative is
    `g'(t) = t * (1 - 2 * t) / (1 - t) ≥ 0`. -/
theorem log_one_sub_add_linear_quad_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.log (1 - x) + x + x ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.log (1 - s) + s + s ^ 2)
        (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx0] at ht
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt_pos
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1mt_ne).comp t hlin
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      refine ((hasDerivAt_id' t).pow 2).congr_deriv ?_
      simp
    refine ((hlog.add (hasDerivAt_id' t)).add hsq).congr_deriv ?_
    apply mul_right_cancel₀ h1mt_ne
    have hinv : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt_ne
    have hdiv : (t * (1 - 2 * t) / (1 - t)) * (1 - t) = t * (1 - 2 * t) :=
      div_mul_cancel₀ _ h1mt_ne
    linear_combination -hinv - hdiv
  have hcont : ContinuousOn (fun t : ℝ => t * (1 - 2 * t) / (1 - t)) (Set.uIcc (0 : ℝ) x) := by
    refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) ?_
    · have hc : Continuous (fun t : ℝ => t * (1 - 2 * t)) := by fun_prop
      exact hc.continuousOn
    · intro t ht
      rw [Set.uIcc_of_le hx0] at ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      exact ne_of_gt hpos
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (t * (1 - 2 * t) / (1 - t)) := by
    refine intervalIntegral.integral_nonneg hx0 ?_
    intro t ht
    exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (by linarith [ht.2])
  have h0 : Real.log (1 - (0 : ℝ)) + 0 + (0 : ℝ) ^ 2 = 0 := by simp [Real.log_one]
  rw [h0, sub_zero] at hftc
  linarith

/-- **Quadratic Lower Bound on `log (1 + y)` for `y ≥ 0`** (Report 32, Theorem W11-1A(2)):
    For every `y ≥ 0`, `y - y ^ 2 / 2 ≤ Real.log (1 + y)`.
    Proved directly via FTC on `g(s) = log (1 + s) - (s - s ^ 2 / 2)` whose derivative is
    `g'(t) = t ^ 2 / (1 + t) ≥ 0`. -/
theorem log_one_add_ge_sub_half_sq {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - (s - s ^ 2 / 2))
        (t ^ 2 / (1 + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
    have h1pt_ne : 1 + t ≠ 0 := ne_of_gt h1pt_pos
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1pt_ne).comp t hlin
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp
    refine (hlog.sub ((hasDerivAt_id' t).sub hsq)).congr_deriv ?_
    apply mul_right_cancel₀ h1pt_ne
    have hinv : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ h1pt_ne
    have hdiv : (t ^ 2 / (1 + t)) * (1 + t) = t ^ 2 := div_mul_cancel₀ _ h1pt_ne
    linear_combination hinv - hdiv
  have hcont : ContinuousOn (fun t : ℝ => t ^ 2 / (1 + t)) (Set.uIcc (0 : ℝ) y) := by
    refine ContinuousOn.div (continuousOn_id.pow 2) (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    exact ne_of_gt hpos
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (t ^ 2 / (1 + t)) := by
    refine intervalIntegral.integral_nonneg hy ?_
    intro t ht
    exact div_nonneg (sq_nonneg t) (by linarith [ht.1])
  have h0 : Real.log (1 + (0 : ℝ)) - (0 - (0 : ℝ) ^ 2 / 2) = 0 := by simp [Real.log_one]
  rw [h0, sub_zero] at hftc
  linarith

/-- **Opposing-Drift Inner-Core Logarithmic Sum Lower Bound** (Report 32, Theorem W11-1A(2)):
    Whenever `0 < a₁ ≤ a_j`, `0 < b_ℓ`, `0 ≤ t ≤ a₁ / 2`, and `∑ a_j⁻¹ ≤ ∑ b_ℓ⁻¹`:
      `-(∑ a_j⁻² + ∑ b_ℓ⁻²) * t ^ 2 ≤ ∑ log (1 - t / a_j) + ∑ log (1 + t / b_ℓ)`. -/
theorem real_inner_core_log_sum_lower_bound {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    {a₁ t : ℝ} (ha₁ : 0 < a₁) (ha : ∀ j : Fin p, a₁ ≤ a j) (hb : ∀ l : Fin q, 0 < b l)
    (ht0 : 0 ≤ t) (ht_half : t ≤ a₁ / 2)
    (hdrift : ∑ j : Fin p, (a j)⁻¹ ≤ ∑ l : Fin q, (b l)⁻¹) :
    -(∑ j : Fin p, (a j)⁻¹ ^ 2 + ∑ l : Fin q, (b l)⁻¹ ^ 2) * t ^ 2 ≤
      (∑ j : Fin p, Real.log (1 - t / a j)) + (∑ l : Fin q, Real.log (1 + t / b l)) := by
  have hpos_sum : ∑ j : Fin p, (-(t / a j) - (t / a j) ^ 2) ≤
      ∑ j : Fin p, Real.log (1 - t / a j) := by
    refine Finset.sum_le_sum ?_
    intro j _
    have haj_pos : 0 < a j := lt_of_lt_of_le ha₁ (ha j)
    have hxj0 : 0 ≤ t / a j := div_nonneg ht0 (le_of_lt haj_pos)
    have hxj1 : t / a j ≤ 1 / 2 := by
      rw [div_le_iff₀ haj_pos]
      linarith [ha j]
    linarith [log_one_sub_add_linear_quad_nonneg hxj0 hxj1]
  have hneg_sum : ∑ l : Fin q, (t / b l - (t / b l) ^ 2 / 2) ≤
      ∑ l : Fin q, Real.log (1 + t / b l) := by
    refine Finset.sum_le_sum ?_
    intro l _
    have hyl0 : 0 ≤ t / b l := div_nonneg ht0 (le_of_lt (hb l))
    exact log_one_add_ge_sub_half_sq hyl0
  have hrew_pos : ∑ j : Fin p, (-(t / a j) - (t / a j) ^ 2) =
      -(∑ j : Fin p, (a j)⁻¹) * t - (∑ j : Fin p, (a j)⁻¹ ^ 2) * t ^ 2 := by
    have h1 : ∀ j : Fin p, -(t / a j) - (t / a j) ^ 2 = -(a j)⁻¹ * t - (a j)⁻¹ ^ 2 * t ^ 2 := by
      intro j
      rw [div_eq_mul_inv]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have hrew_neg : ∑ l : Fin q, (t / b l - (t / b l) ^ 2 / 2) =
      (∑ l : Fin q, (b l)⁻¹) * t - (1 / 2 : ℝ) * ((∑ l : Fin q, (b l)⁻¹ ^ 2) * t ^ 2) := by
    have h1 : ∀ l : Fin q, t / b l - (t / b l) ^ 2 / 2 =
        (b l)⁻¹ * t - (b l)⁻¹ ^ 2 * (t ^ 2 / 2) := by
      intro l
      rw [div_eq_mul_inv]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hdrift_mul : (∑ j : Fin p, (a j)⁻¹) * t ≤ (∑ l : Fin q, (b l)⁻¹) * t :=
    mul_le_mul_of_nonneg_right hdrift ht0
  have hb2_nn : 0 ≤ (∑ l : Fin q, (b l)⁻¹ ^ 2) * t ^ 2 :=
    mul_nonneg (Finset.sum_nonneg (fun l _ => sq_nonneg _)) (sq_nonneg t)
  linarith

/-- **Pointwise Gaussian Core Lower Bound** (Report 32, Theorem W11-1A(2)):
    Whenever `Σ₂ ≥ 0`, `T ≥ 0`, `Σ₂ * T ^ 2 ≤ 1`, and `t ∈ [0, T]`,
      `Real.exp (-1) ≤ Real.exp (-Σ₂ * t ^ 2)`. -/
theorem exp_neg_quad_pointwise_lower_bound {S₂ T t : ℝ}
    (hS : 0 ≤ S₂) (hbound : S₂ * T ^ 2 ≤ 1) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (-1) ≤ Real.exp (-S₂ * t ^ 2) := by
  have hsq : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 htT 2
  have hmul : S₂ * t ^ 2 ≤ S₂ * T ^ 2 := mul_le_mul_of_nonneg_left hsq hS
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Integrated Gaussian Core Lower Bound** (Report 32, Theorem W11-1A(2)):
    Whenever `S₂ ≥ 0`, `T ≥ 0`, and `S₂ * T ^ 2 ≤ 1`,
      `T * Real.exp (-1) ≤ ∫ t in (0 : ℝ)..T, Real.exp (-S₂ * t ^ 2)`. -/
theorem exp_neg_quad_integral_lower_bound {S₂ T : ℝ}
    (hS : 0 ≤ S₂) (hT : 0 ≤ T) (hbound : S₂ * T ^ 2 ≤ 1) :
    T * Real.exp (-1) ≤ ∫ t in (0 : ℝ)..T, Real.exp (-S₂ * t ^ 2) := by
  have hconst_int : ∫ _t in (0 : ℝ)..T, Real.exp (-1) = T * Real.exp (-1) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s : ℝ => s * Real.exp (-1)) (Real.exp (-1)) t := by
      intro t _
      exact ((hasDerivAt_id' t).mul_const (Real.exp (-1))).congr_deriv (by ring)
    have hc : Continuous (fun _t : ℝ => Real.exp (-1)) := continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 T)]
    ring
  have hcont1 : Continuous (fun _t : ℝ => Real.exp (-1)) := continuous_const
  have hcont2 : Continuous (fun t : ℝ => Real.exp (-S₂ * t ^ 2)) := by fun_prop
  have hmono : ∫ _t in (0 : ℝ)..T, Real.exp (-1) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-S₂ * t ^ 2) :=
    intervalIntegral.integral_mono_on hT
      (hcont1.intervalIntegrable 0 T) (hcont2.intervalIntegrable 0 T)
      (fun t ht => exp_neg_quad_pointwise_lower_bound hS hbound ht.1 ht.2)
  linarith

/-! ### Part 3: Universal `k`-Star Real-Ray Telescoping Product, Bernoulli Integral, Quadrupole Max, & V-Shape Exponent (`Theorem W11-1B`) -/

/-- Recursive `k`-star Beta telescoping product `B(k, m)` (Report 32, Theorem W11-1B(1)):
    `B(k, 0) = 1` and `B(k, m + 1) = B(k, m) * (k * (m + 1)) / (k * (m + 1) - k + 1)`.
    In particular `B(k, 1) = k`, and for `m ≥ 1`, `B(k, m) = k * ∏_{j=2}^m (k j) / (k j - k + 1)`. -/
noncomputable def kStarBeta (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      kStarBeta k m * ((k : ℝ) * ((m + 1 : ℕ) : ℝ)) /
        ((k : ℝ) * ((m + 1 : ℕ) : ℝ) - (k : ℝ) + 1)

/-- Base evaluation `kStarBeta k 1 = k` for every `k : ℕ`. -/
theorem kStarBeta_one_eq (k : ℕ) : kStarBeta k 1 = (k : ℝ) := by
  change (1 : ℝ) * ((k : ℝ) * ((1 : ℕ) : ℝ)) / ((k : ℝ) * ((1 : ℕ) : ℝ) - (k : ℝ) + 1) = (k : ℝ)
  simp only [Nat.cast_one, mul_one, one_mul, sub_self, zero_add, div_one]

/-- Strict positivity `0 < kStarBeta k m` for all `k ≥ 2` and `m : ℕ`. -/
theorem kStarBeta_pos {k : ℕ} (hk : 2 ≤ k) : ∀ m : ℕ, 0 < kStarBeta k m
  | 0 => by
    change (0 : ℝ) < 1
    norm_num
  | m + 1 => by
    rw [kStarBeta]
    have hprev : 0 < kStarBeta k m := kStarBeta_pos hk m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnum_pos : 0 < (k : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      push_cast
      positivity
    have hden_pos : 0 < (k : ℝ) * ((m + 1 : ℕ) : ℝ) - (k : ℝ) + 1 := by
      push_cast
      have hkm : 0 ≤ (k : ℝ) * (m : ℝ) := mul_nonneg (le_of_lt hk_pos) hm_nn
      linarith
    exact div_pos (mul_pos hprev hnum_pos) hden_pos

/-- **Strict Telescoping Growth** (Report 32, Theorem W11-1B(1)):
    For every `k ≥ 2` and every `m : ℕ`, `kStarBeta k m < kStarBeta k (m + 1)`. -/
theorem kStarBeta_step_gt {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    kStarBeta k m < kStarBeta k (m + 1) := by
  rw [kStarBeta]
  have hprev : 0 < kStarBeta k m := kStarBeta_pos hk m
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hden_eq : (k : ℝ) * ((m + 1 : ℕ) : ℝ) - (k : ℝ) + 1 = (k : ℝ) * (m : ℝ) + 1 := by
    push_cast; ring
  have hden_pos : 0 < (k : ℝ) * ((m + 1 : ℕ) : ℝ) - (k : ℝ) + 1 := by
    rw [hden_eq]
    have hkm : 0 ≤ (k : ℝ) * (m : ℝ) := mul_nonneg (by linarith) hm_nn
    linarith
  rw [lt_div_iff₀ hden_pos]
  have hgt : (k : ℝ) * ((m + 1 : ℕ) : ℝ) - (k : ℝ) + 1 < (k : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    linarith
  exact mul_lt_mul_of_pos_left hgt hprev

/-- **Universal `k`-Star Floor `2 ≤ k ≤ B(k, m)`** (Report 32, Theorem W11-1B(1)):
    For every `k ≥ 2` and `m ≥ 1`, `(2 : ℝ) ≤ (k : ℝ)` and `(k : ℝ) ≤ kStarBeta k m`. -/
theorem kStarBeta_ge_k {k : ℕ} (hk : 2 ≤ k) :
    ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ kStarBeta k m := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  intro m hm
  refine ⟨hk_r, ?_⟩
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [kStarBeta_one_eq]
    | succ m' =>
      have hprev := ih (by omega)
      have hstep := kStarBeta_step_gt hk (m' + 1)
      linarith

/-- Exact `k = 2` central-binomial evaluations `B(2, 1) = 2`, `B(2, 2) = 8 / 3`, `B(2, 3) = 16 / 5`. -/
theorem kStarBeta_two_small_values :
    kStarBeta 2 1 = 2 ∧ kStarBeta 2 2 = 8 / 3 ∧ kStarBeta 2 3 = 16 / 5 := by
  have h1 : kStarBeta 2 1 = 2 := by
    rw [kStarBeta_one_eq]; norm_num
  have h2 : kStarBeta 2 2 = 8 / 3 := by
    change kStarBeta 2 1 * ((2 : ℝ) * ((2 : ℕ) : ℝ)) /
      ((2 : ℝ) * ((2 : ℕ) : ℝ) - (2 : ℝ) + 1) = 8 / 3
    rw [h1]
    norm_num
  have h3 : kStarBeta 2 3 = 16 / 5 := by
    change kStarBeta 2 2 * ((2 : ℝ) * ((3 : ℕ) : ℝ)) /
      ((2 : ℝ) * ((3 : ℕ) : ℝ) - (2 : ℝ) + 1) = 16 / 5
    rw [h2]
    norm_num
  exact ⟨h1, h2, h3⟩

/-- **Exact `k`-Star Bernoulli Integral** (Report 32, Theorem W11-1B(1)–(2)):
    For every `k ≥ 1` and `ρ > 0`,
      `∫ t in (0 : ℝ)..ρ, (1 - t ^ k / ρ ^ k) = ((k : ℝ) / ((k : ℝ) + 1)) * ρ`. -/
theorem integral_k_star_bernoulli_exact {k : ℕ} (_hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..ρ, (1 - t ^ k / ρ ^ k) = ((k : ℝ) / ((k : ℝ) + 1)) * ρ := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
  have hρk_ne : ρ ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hρ)
  have hden_ne : ((k : ℝ) + 1) * ρ ^ k ≠ 0 := mul_ne_zero hk1_ne hρk_ne
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivAt (fun x : ℝ => x - x ^ (k + 1) / (((k : ℝ) + 1) * ρ ^ k))
        (1 - t ^ k / ρ ^ k) t := by
    intro t _
    have hpow : HasDerivAt (fun x : ℝ => x ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * t ^ ((k + 1) - 1) * 1) t :=
      (hasDerivAt_id' t).pow (k + 1)
    have hdiv := hpow.div_const (((k : ℝ) + 1) * ρ ^ k)
    refine ((hasDerivAt_id' t).sub hdiv).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
    have heq : ((k : ℝ) + 1) * t ^ k / (((k : ℝ) + 1) * ρ ^ k) = t ^ k / ρ ^ k := by
      apply mul_right_cancel₀ hden_ne
      have h1 : (((k : ℝ) + 1) * t ^ k / (((k : ℝ) + 1) * ρ ^ k)) * (((k : ℝ) + 1) * ρ ^ k) =
          ((k : ℝ) + 1) * t ^ k := div_mul_cancel₀ _ hden_ne
      have h2 : (t ^ k / ρ ^ k) * ρ ^ k = t ^ k := div_mul_cancel₀ _ hρk_ne
      linear_combination h1 - ((k : ℝ) + 1) * h2
    rw [heq]
  have hcont : Continuous (fun t : ℝ => 1 - t ^ k / ρ ^ k) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 ρ)]
  rw [zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero, sub_zero]
  apply mul_right_cancel₀ hden_ne
  have h1 : (ρ ^ (k + 1) / (((k : ℝ) + 1) * ρ ^ k)) * (((k : ℝ) + 1) * ρ ^ k) =
      ρ ^ (k + 1) := div_mul_cancel₀ _ hden_ne
  have h2 : ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = (k : ℝ) := div_mul_cancel₀ _ hk1_ne
  have hpow_succ : ρ ^ (k + 1) = ρ ^ k * ρ := pow_succ ρ k
  linear_combination -h1 - hpow_succ - ρ * ρ ^ k * h2

/-- **Finite `k`-Star Weierstrass Product Lower Bound** (Report 32, Theorem W11-1B(1)–(2)):
    Given `k ≥ 1`, `r : Fin m → ℝ` with `∀ j, 0 < r j`, `t ≥ 0`, and
    `t ^ k * ∑ j, (r j ^ k)⁻¹ ≤ 1`:
      `1 - t ^ k * ∑ j, (r j ^ k)⁻¹ ≤ ∏ j, (1 - t ^ k / r j ^ k)`. -/
theorem k_star_weierstrass_prod_lower_bound {k m : ℕ} (r : Fin m → ℝ)
    (hr : ∀ j : Fin m, 0 < r j) {t : ℝ} (ht0 : 0 ≤ t)
    (hsum : t ^ k * (∑ j : Fin m, (r j ^ k)⁻¹) ≤ 1) :
    1 - t ^ k * (∑ j : Fin m, (r j ^ k)⁻¹) ≤ ∏ j : Fin m, (1 - t ^ k / r j ^ k) := by
  have hsum_eq : t ^ k * (∑ j : Fin m, (r j ^ k)⁻¹) = ∑ j : Fin m, (t ^ k / r j ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [div_eq_mul_inv]
  rw [hsum_eq] at hsum ⊢
  exact rk_weierstrass_one_sub_prod_ge Finset.univ (fun j => t ^ k / r j ^ k)
    (fun j _ => div_nonneg (pow_nonneg ht0 k) (pow_nonneg (le_of_lt (hr j)) k)) hsum

/-- **Exact Quadrupole Amplitude Maximum** (Report 32, Theorem W11-1B(3)):
    For every `x ∈ [0, 1]`, `x * Real.sqrt (1 - x ^ 2) ≤ 1 / 2`, with exact attainment at
    `x = 1 / Real.sqrt 2`. -/
theorem quadrupole_max_sqrt_bound :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * Real.sqrt (1 - x ^ 2) ≤ 1 / 2) ∧
    (1 / Real.sqrt 2 : ℝ) * Real.sqrt (1 - (1 / Real.sqrt 2 : ℝ) ^ 2) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · intro x hx0 hx1
    have hx2_le : x ^ 2 ≤ 1 := by
      calc x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx0 hx1 2
        _ = 1 := one_pow 2
    have hsq_sqrt : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hdiff_nn : 0 ≤ (x - Real.sqrt (1 - x ^ 2)) ^ 2 := sq_nonneg _
    have hid : (x - Real.sqrt (1 - x ^ 2)) ^ 2 =
        x ^ 2 + (Real.sqrt (1 - x ^ 2)) ^ 2 - 2 * (x * Real.sqrt (1 - x ^ 2)) := by ring
    linarith
  · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h1m : 1 - (1 / Real.sqrt 2 : ℝ) ^ 2 = (1 / Real.sqrt 2 : ℝ) ^ 2 := by
      rw [hinv_sq]; norm_num
    rw [h1m, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2), ← sq, hinv_sq]

/-- V-shape conformal origin exponent `α(a) = 1 / (2 * (1 - a))` (Report 32, Theorem W11-1B(4)),
    where `a = θ / π ∈ (0, 1 / 2)`. -/
noncomputable def vShapeOriginExp (a : ℝ) : ℝ := 1 / (2 * (1 - a))

/-- **V-Shape Conformal Origin Exponent Window & Monotonicity** (Report 32, Theorem W11-1B(4)):
    For every `a ∈ (0, 1 / 2)`, `1 / 2 < vShapeOriginExp a < 1` (forcing the inverse-moment
    divergence `∫ r ^ (α - 2) dr = +∞`), and `vShapeOriginExp` is strictly increasing on `(0, 1 / 2)`. -/
theorem v_shape_conformal_origin_exponent :
    (∀ a : ℝ, 0 < a → a < 1 / 2 → (1 / 2 : ℝ) < vShapeOriginExp a ∧ vShapeOriginExp a < 1) ∧
    (∀ a b : ℝ, a < b → b < 1 / 2 → vShapeOriginExp a < vShapeOriginExp b) := by
  refine ⟨?_, ?_⟩
  · intro a ha0 ha1
    unfold vShapeOriginExp
    have hden_pos : 0 < 2 * (1 - a) := by linarith
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden_pos]
      linarith
    · rw [div_lt_one hden_pos]
      linarith
  · intro a b hab hb1
    unfold vShapeOriginExp
    have hda : 0 < 2 * (1 - a) := by linarith
    have hdb : 0 < 2 * (1 - b) := by linarith
    rw [div_lt_iff₀ hda]
    have h1 : (1 : ℝ) * (2 * (1 - b)) < 1 * (2 * (1 - a)) := by linarith
    have hcancel : (1 / (2 * (1 - b))) * (2 * (1 - a)) * (2 * (1 - b)) = 2 * (1 - a) := by
      calc (1 / (2 * (1 - b))) * (2 * (1 - a)) * (2 * (1 - b))
          = ((1 / (2 * (1 - b))) * (2 * (1 - b))) * (2 * (1 - a)) := by ring
        _ = 1 * (2 * (1 - a)) := by rw [one_div_mul_cancel (ne_of_gt hdb)]
        _ = 2 * (1 - a) := one_mul _
    exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hdb)

end DualSmaleAsymptotic
