/-
  DualSmaleAsymptotic/EffectiveThresholdAssembly.lean

  Pure-kernel Lean 4.36.0 formalization of the algebraic & assembly theorems of
  Section 7 (v1.6 Effective Main Theorem 1, Theorems 7.3, 7.4, and 7.6):
    1. Step-1 Near-Origin Error Integral & Δ-Margin Algebra (Theorem 7.4):
         - Exact FTC identity
             `∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-α * u) =
               2 / α ^ 3 - Real.exp (-α * z₀) * (z₀ ^ 2 / α + 2 * z₀ / α ^ 2 + 2 / α ^ 3)`
           and uniform bound `≤ 2 / α ^ 3` (`α > 0`, `z₀ ≥ 0`).
         - Exact rational constants `(2 / 3) * (2 / (5 / 6) ^ 3) = 288 / 125 < 231 / 100`
           and `(1 / 3) * (2 / (5 / 6) ^ 3) = 144 / 125 < 116 / 100`, plus the scaled
           near-origin error bound for `(5 / 6) * (n - 1) / R`.
         - Exact `Δ`-margin algebra: if `0 < Δ ≤ 1 / 3`, `e₁ ≤ Δ / 3`, `e₂ ≤ Δ / 6`,
           `e₃ ≤ Δ / 6`, then `(1 + Δ) * (1 - e₁ - e₂) - e₃ ≥ 1 + Δ / 6 > 1`
           (and its scaled `Δ ≤ Δ'` version).
    2. Maria-Split Balance Elimination (Theorem 7.3 Step 2):
         - Exact elimination `(5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) ≤ c`
           from `c + (21 / 20) * α ≥ 5 / (24 * R ^ 2)` and `c ≥ (1 / 2) * m_f * α`.
         - Strict lower bound `m_f / (11 * R ^ 2) < c` for `R ≥ 1` and `0 < m_f ≤ 1 / 340`.
         - Exact constant matching `1 / 33660 = (1 / 11) * (1 / 340) * (1 / 9)` and
           `(1 / (340 * (3 * R ^ 2) ^ 2 * L)) / (11 * R ^ 2) = 1 / (33660 * R ^ 6 * L)`.
    3. Case 0 Variance Contradiction (Theorem 7.3 Case 0):
         - For `R ≥ 1`, `0 < Δ < 1 / (2240 * R ^ 2)`, and
           `V ≤ (2 * Δ + Δ ^ 2) + 8 * (R + 1) ^ 2 * Δ`:
           `V ≤ 35 * R ^ 2 * Δ < 1 / 64`, contradicting `1 / 64 < V`.
    4. Three-Regime Master Assembly of Effective Main Theorem 1 (Theorem 7.6):
         - Abstract exhaustive 3-regime dispatch (`Lock 3`, `Upgraded W₂ Lock 2`, `Effective Lock 1`).
         - Concrete `meanW` / `varAbs` specializations and v1.6 canonical (`m₀ = 1 / R₀`, `V₀ = 1 / 64`)
           assembly wired directly to `CapacityTruncation.capacity_elimination_pow`.
-/

import DualSmaleAsymptotic.EffectiveLockCore
import DualSmaleAsymptotic.CapacityTruncation

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Step-1 Near-Origin Error Integral & `Δ`-Margin Algebra (Theorem 7.4) -/

/-- Exact near-origin gamma-tail integral (Theorem 7.4, Step 1):
    for every `α > 0` and `z₀ : ℝ`,
      `∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-α * u) =
        2 / α ^ 3 - Real.exp (-α * z₀) * (z₀ ^ 2 / α + 2 * z₀ / α ^ 2 + 2 / α ^ 3)`. -/
theorem integral_sq_mul_exp_neg_eq {α : ℝ} (hα : 0 < α) (z₀ : ℝ) :
    ∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-α * u) =
      2 / α ^ 3 - Real.exp (-α * z₀) * (z₀ ^ 2 / α + 2 * z₀ / α ^ 2 + 2 / α ^ 3) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hα2_ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
  have hα3_ne : α ^ 3 ≠ 0 := pow_ne_zero 3 hα_ne
  let F : ℝ → ℝ := fun u =>
    -Real.exp (-α * u) * (u ^ 2 / α + 2 * u / α ^ 2 + 2 / α ^ 3)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) z₀,
      HasDerivAt F (u ^ 2 * Real.exp (-α * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ => -α * s) (-α) u :=
      ((hasDerivAt_id' u).const_mul (-α)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => -Real.exp (-α * s)) (α * Real.exp (-α * u)) u :=
      hlin.exp.neg.congr_deriv (by ring)
    have hp1 : HasDerivAt (fun s : ℝ => s ^ 2 / α) (2 * u / α) u := by
      refine (((hasDerivAt_id' u).pow 2).div_const α).congr_deriv ?_
      simp
    have hp2 : HasDerivAt (fun s : ℝ => 2 * s / α ^ 2) (2 / α ^ 2) u := by
      refine (((hasDerivAt_id' u).const_mul 2).div_const (α ^ 2)).congr_deriv ?_
      ring
    have hp3 : HasDerivAt (fun _ : ℝ => 2 / α ^ 3) 0 u := hasDerivAt_const u (2 / α ^ 3)
    have hpoly := (hp1.add hp2).add hp3
    refine (hexp.mul hpoly).congr_deriv ?_
    simp only [Pi.add_apply]
    apply mul_right_cancel₀ hα3_ne
    have h1 : (u ^ 2 / α) * α ^ 3 = u ^ 2 * α ^ 2 := by
      rw [show α ^ 3 = α * α ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hα_ne]
    have h2 : (2 * u / α ^ 2) * α ^ 3 = 2 * u * α := by
      rw [show α ^ 3 = α ^ 2 * α by ring, ← mul_assoc, div_mul_cancel₀ _ hα2_ne]
    have h3 : (2 / α ^ 3) * α ^ 3 = 2 := div_mul_cancel₀ 2 hα3_ne
    have h4 : (2 * u / α) * α ^ 3 = 2 * u * α ^ 2 := by
      rw [show α ^ 3 = α * α ^ 2 by ring, ← mul_assoc, div_mul_cancel₀ _ hα_ne]
    have h5 : (2 / α ^ 2) * α ^ 3 = 2 * α := by
      rw [show α ^ 3 = α ^ 2 * α by ring, ← mul_assoc, div_mul_cancel₀ _ hα2_ne]
    linear_combination α * Real.exp (-α * u) * (h1 + h2 + h3) - Real.exp (-α * u) * (h4 + h5)
  have hcont : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-α * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 z₀)]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
  ring

/-- **Uniform Step-1 Near-Origin Integral Upper Bound** (Theorem 7.4):
    For every `α > 0` and `z₀ ≥ 0`,
      `∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-α * u) ≤ 2 / α ^ 3`. -/
theorem integral_sq_mul_exp_neg_le {α z₀ : ℝ} (hα : 0 < α) (hz₀ : 0 ≤ z₀) :
    ∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-α * u) ≤ 2 / α ^ 3 := by
  rw [integral_sq_mul_exp_neg_eq hα z₀]
  have htail_nn : 0 ≤ Real.exp (-α * z₀) * (z₀ ^ 2 / α + 2 * z₀ / α ^ 2 + 2 / α ^ 3) := by
    positivity
  linarith

/-- Exact Step-1 near-origin constant `(2 / 3) * (2 / (5 / 6) ^ 3) = 288 / 125 < 231 / 100`. -/
theorem step1_const_exact :
    (2 / 3 : ℝ) * (2 / (5 / 6 : ℝ) ^ 3) = 288 / 125 ∧ (288 / 125 : ℝ) < 231 / 100 := by
  norm_num

/-- Half-factor Step-1 constant `(1 / 3) * (2 / (5 / 6) ^ 3) = 144 / 125 < 116 / 100`. -/
theorem step1_const_half_exact :
    (1 / 3 : ℝ) * (2 / (5 / 6 : ℝ) ^ 3) = 144 / 125 ∧ (144 / 125 : ℝ) < 116 / 100 := by
  norm_num

/-- **Scaled Step-1 Near-Origin Error Bound** (Theorem 7.4):
    For `n ≥ 2`, `R > 0`, and `z₀ ≥ 0`,
      `(2 / 3) * (n - 1) ^ 2 * ∫ u in 0..z₀, u ^ 2 * exp (-(5 / 6) * (n - 1) / R * u)
        ≤ (288 / 125) * R ^ 3 / (n - 1) < (231 / 100) * R ^ 3 / (n - 1)`. -/
theorem step1_near_origin_error_bound {n : ℕ} (hn : 2 ≤ n) {R z₀ : ℝ}
    (hR : 0 < R) (hz₀ : 0 ≤ z₀) :
    (2 / 3 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 *
        ∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-((5 / 6 : ℝ) * ((n - 1 : ℕ) : ℝ) / R) * u) ≤
      (288 / 125 : ℝ) * R ^ 3 / ((n - 1 : ℕ) : ℝ) ∧
    (288 / 125 : ℝ) * R ^ 3 / ((n - 1 : ℕ) : ℝ) <
      (231 / 100 : ℝ) * R ^ 3 / ((n - 1 : ℕ) : ℝ) := by
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR
  set α : ℝ := (5 / 6 : ℝ) * m / R
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hint : ∫ u in (0 : ℝ)..z₀, u ^ 2 * Real.exp (-α * u) ≤ 2 / α ^ 3 :=
    integral_sq_mul_exp_neg_le hα_pos hz₀
  have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * m ^ 2)
  have heq : (2 / 3 : ℝ) * m ^ 2 * (2 / α ^ 3) = (288 / 125 : ℝ) * R ^ 3 / m := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hα_ne) hm_ne)
    have h1 : (2 / α ^ 3) * α ^ 3 = 2 := div_mul_cancel₀ 2 (pow_ne_zero 3 hα_ne)
    have h2 : ((288 / 125 : ℝ) * R ^ 3 / m) * m = (288 / 125 : ℝ) * R ^ 3 :=
      div_mul_cancel₀ _ hm_ne
    have hαR : α * R = (5 / 6 : ℝ) * m := div_mul_cancel₀ _ hR_ne
    have h3 : (α * R) ^ 3 = ((5 / 6 : ℝ) * m) ^ 3 := by rw [hαR]
    calc (2 / 3 : ℝ) * m ^ 2 * (2 / α ^ 3) * (α ^ 3 * m)
        = (2 / 3 : ℝ) * m ^ 3 * ((2 / α ^ 3) * α ^ 3) := by ring
      _ = (4 / 3 : ℝ) * m ^ 3 := by rw [h1]; ring
      _ = (288 / 125 : ℝ) * ((5 / 6 : ℝ) * m) ^ 3 := by ring
      _ = (288 / 125 : ℝ) * (α * R) ^ 3 := by rw [← h3]
      _ = ((288 / 125 : ℝ) * R ^ 3) * α ^ 3 := by ring
      _ = (((288 / 125 : ℝ) * R ^ 3 / m) * m) * α ^ 3 := by rw [h2]
      _ = (288 / 125 : ℝ) * R ^ 3 / m * (α ^ 3 * m) := by ring
  refine ⟨by linarith, ?_⟩
  have hfac_pos : 0 < R ^ 3 / m := div_pos (pow_pos hR 3) hm_pos
  have hlt := mul_lt_mul_of_pos_right step1_const_exact.2 hfac_pos
  have hlhs : (288 / 125 : ℝ) * (R ^ 3 / m) = (288 / 125 : ℝ) * R ^ 3 / m := by ring
  have hrhs : (231 / 100 : ℝ) * (R ^ 3 / m) = (231 / 100 : ℝ) * R ^ 3 / m := by ring
  linarith

/-- **Exact `Δ`-Margin Algebra** (Theorem 7.4):
    If `0 < Δ ≤ 1 / 3`, `e₁ ≤ Δ / 3`, `e₂ ≤ Δ / 6`, and `e₃ ≤ Δ / 6`, then
      `1 + Δ / 6 ≤ (1 + Δ) * (1 - e₁ - e₂) - e₃` and `1 < (1 + Δ) * (1 - e₁ - e₂) - e₃`. -/
theorem step1_delta_margin_ge {Δ e₁ e₂ e₃ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 3)
    (he₁ : e₁ ≤ Δ / 3) (he₂ : e₂ ≤ Δ / 6) (he₃ : e₃ ≤ Δ / 6) :
    1 + Δ / 6 ≤ (1 + Δ) * (1 - e₁ - e₂) - e₃ ∧
    (1 : ℝ) < (1 + Δ) * (1 - e₁ - e₂) - e₃ := by
  have hsub : 1 - Δ / 2 ≤ 1 - e₁ - e₂ := by linarith
  have hmul : (1 + Δ) * (1 - Δ / 2) ≤ (1 + Δ) * (1 - e₁ - e₂) :=
    mul_le_mul_of_nonneg_left hsub (by linarith)
  have hquad_nn : 0 ≤ Δ * (1 / 6 - Δ / 2) :=
    mul_nonneg (le_of_lt hΔ0) (by linarith)
  have hid : (1 + Δ) * (1 - Δ / 2) - Δ / 6 = (1 + Δ / 6) + Δ * (1 / 6 - Δ / 2) := by ring
  have hge : 1 + Δ / 6 ≤ (1 + Δ) * (1 - e₁ - e₂) - e₃ := by linarith
  exact ⟨hge, by linarith⟩

/-- Scaled `Δ`-margin algebra (Theorem 7.4, handling `Δ_*' ≥ Δ_*`):
    for `0 < Δ ≤ 1 / 3`, `Δ ≤ Δ'`, `e₁ ≤ Δ / 3`, `e₂ ≤ Δ / 6`, `e₃ ≤ Δ / 6`,
      `1 + Δ / 6 ≤ (1 + Δ') * (1 - e₁ - e₂) - e₃`. -/
theorem step1_delta_margin_scaled {Δ Δ' e₁ e₂ e₃ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 3) (hΔ' : Δ ≤ Δ')
    (he₁ : e₁ ≤ Δ / 3) (he₂ : e₂ ≤ Δ / 6) (he₃ : e₃ ≤ Δ / 6) :
    1 + Δ / 6 ≤ (1 + Δ') * (1 - e₁ - e₂) - e₃ := by
  have hbase := (step1_delta_margin_ge hΔ0 hΔ1 he₁ he₂ he₃).1
  have hfac_nn : 0 ≤ 1 - e₁ - e₂ := by linarith
  have hmono : (1 + Δ) * (1 - e₁ - e₂) ≤ (1 + Δ') * (1 - e₁ - e₂) :=
    mul_le_mul_of_nonneg_right (by linarith) hfac_nn
  linarith

/-- Near-origin quadratic tail comparison (Theorem 7.4, Step 1):
    for `0 ≤ u ≤ m₁ / 4`, `(2 / 3) * u ^ 2 ≤ (1 / 6) * m₁ * u`. -/
theorem step1_quad_exp_tail_bound {u m₁ : ℝ} (hu0 : 0 ≤ u) (hu_le : u ≤ m₁ / 4) :
    (2 / 3 : ℝ) * u ^ 2 ≤ (1 / 6 : ℝ) * m₁ * u := by
  have hmul := mul_le_mul_of_nonneg_left hu_le (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * u)
  have hlhs : (2 / 3 : ℝ) * u * u = (2 / 3 : ℝ) * u ^ 2 := by ring
  have hrhs : (2 / 3 : ℝ) * u * (m₁ / 4) = (1 / 6 : ℝ) * m₁ * u := by ring
  linarith

/-! ### Part 2: Maria-Split Balance Elimination (Theorem 7.3 Step 2) -/

/-- Exact algebraic elimination of `α` from the Maria-split balance
    `5 / (24 * R ^ 2) ≤ c + (21 / 20) * α` and Fubini lower bound `(1 / 2) * m_f * α ≤ c`
    (Theorem 7.3, Step 2). -/
theorem maria_split_balance_elim_exact {R m_f c α : ℝ}
    (hmf0 : 0 < m_f)
    (hbal : 5 / (24 * R ^ 2) ≤ c + (21 / 20 : ℝ) * α)
    (hfub : (1 / 2 : ℝ) * m_f * α ≤ c) :
    (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) ≤ c := by
  have hden_pos : 0 < m_f + 21 / 10 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbal (le_of_lt hmf0)
  have hfub' : (1 / 2 : ℝ) * (m_f * α) = (1 / 2 : ℝ) * m_f * α := by ring
  have hm_alpha : (21 / 20 : ℝ) * (m_f * α) ≤ (21 / 10 : ℝ) * c := by linarith
  have hcomb : m_f * (5 / (24 * R ^ 2)) ≤ c * (m_f + 21 / 10) := by
    have h1 : m_f * (c + (21 / 20 : ℝ) * α) = m_f * c + (21 / 20 : ℝ) * (m_f * α) := by ring
    have h2 : c * (m_f + 21 / 10) = m_f * c + (21 / 10 : ℝ) * c := by ring
    linarith
  have hquot : (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) * (m_f + 21 / 10) =
      m_f * (5 / (24 * R ^ 2)) := by
    calc (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) * (m_f + 21 / 10)
        = (5 / (24 * R ^ 2)) * ((m_f / (m_f + 21 / 10)) * (m_f + 21 / 10)) := by ring
      _ = (5 / (24 * R ^ 2)) * m_f := by rw [div_mul_cancel₀ m_f (ne_of_gt hden_pos)]
      _ = m_f * (5 / (24 * R ^ 2)) := by ring
  exact le_of_mul_le_mul_right (by linarith) hden_pos

/-- **Maria-Split Balance Elimination** (Theorem 7.3, Step 2):
    For `R ≥ 1`, `0 < m_f ≤ 1 / 340`, `c ≥ (1 / 2) * m_f * α`, and
    `c + (21 / 20) * α ≥ 5 / (24 * R ^ 2)`, we have `m_f / (11 * R ^ 2) < c`. -/
theorem maria_split_balance_elim {R m_f c α : ℝ}
    (hR : 1 ≤ R) (hmf0 : 0 < m_f) (hmf1 : m_f ≤ 1 / 340)
    (hbal : 5 / (24 * R ^ 2) ≤ c + (21 / 20 : ℝ) * α)
    (hfub : (1 / 2 : ℝ) * m_f * α ≤ c) :
    m_f / (11 * R ^ 2) < c := by
  have hR_pos : 0 < R := by linarith
  have hden_pos : 0 < m_f + 21 / 10 := by linarith
  have h264_pos : 0 < 264 * R ^ 2 := by positivity
  have hexact := maria_split_balance_elim_exact hmf0 hbal hfub
  have hlin : 24 * (m_f + 21 / 10) < 55 := by linarith
  have hmul := mul_lt_mul_of_pos_right hlin hmf0
  have hlhs : (m_f / (11 * R ^ 2)) * (m_f + 21 / 10) * (264 * R ^ 2) =
      24 * (m_f + 21 / 10) * m_f := by
    have h11 : (m_f / (11 * R ^ 2)) * (11 * R ^ 2) = m_f :=
      div_mul_cancel₀ m_f (ne_of_gt (by positivity : 0 < 11 * R ^ 2))
    calc (m_f / (11 * R ^ 2)) * (m_f + 21 / 10) * (264 * R ^ 2)
        = 24 * (m_f + 21 / 10) * ((m_f / (11 * R ^ 2)) * (11 * R ^ 2)) := by ring
      _ = 24 * (m_f + 21 / 10) * m_f := by rw [h11]
  have hrhs : (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) * (m_f + 21 / 10) * (264 * R ^ 2) =
      55 * m_f := by
    have h24 : (5 / (24 * R ^ 2)) * (24 * R ^ 2) = 5 :=
      div_mul_cancel₀ 5 (ne_of_gt (by positivity : 0 < 24 * R ^ 2))
    have hmf_cancel : (m_f / (m_f + 21 / 10)) * (m_f + 21 / 10) = m_f :=
      div_mul_cancel₀ m_f (ne_of_gt hden_pos)
    calc (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) * (m_f + 21 / 10) * (264 * R ^ 2)
        = 11 * ((5 / (24 * R ^ 2)) * (24 * R ^ 2)) *
            ((m_f / (m_f + 21 / 10)) * (m_f + 21 / 10)) := by ring
      _ = 11 * 5 * m_f := by rw [h24, hmf_cancel]
      _ = 55 * m_f := by ring
  have hmid : (m_f / (11 * R ^ 2)) * (m_f + 21 / 10) <
      (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) * (m_f + 21 / 10) :=
    lt_of_mul_lt_mul_right (by linarith) (le_of_lt h264_pos)
  have hstrict : m_f / (11 * R ^ 2) < (5 / (24 * R ^ 2)) * (m_f / (m_f + 21 / 10)) :=
    lt_of_mul_lt_mul_right hmid (le_of_lt hden_pos)
  linarith

/-- Exact rational constant `1 / 33660 = (1 / 11) * (1 / 340) * (1 / 9)` defining `c_*(R)`. -/
theorem maria_split_const_33660 :
    (1 / 33660 : ℝ) = (1 / 11 : ℝ) * (1 / 340 : ℝ) * (1 / 9 : ℝ) := by
  norm_num

/-- Exact `c_*(R)` scaling identity: substituting `R₁ = 3 * R ^ 2` into `m_f(R₁) / (11 * R ^ 2)`
    produces `1 / (33660 * R ^ 6 * L)`. -/
theorem maria_split_cstar_eq {R L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) :
    (1 / (340 * (3 * R ^ 2) ^ 2 * L)) / (11 * R ^ 2) = 1 / (33660 * R ^ 6 * L) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hR6 : R ^ 6 ≠ 0 := pow_ne_zero 6 hR
  have hden1 : 340 * (3 * R ^ 2) ^ 2 * L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (by norm_num) hR2))) hL
  have hden2 : 11 * R ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hR2
  have hden3 : 33660 * R ^ 6 * L ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hR6) hL
  apply mul_right_cancel₀ hden3
  have h1 : (1 / (33660 * R ^ 6 * L)) * (33660 * R ^ 6 * L) = 1 := one_div_mul_cancel hden3
  have hprod_eq : 33660 * R ^ 6 * L = (11 * R ^ 2) * (340 * (3 * R ^ 2) ^ 2 * L) := by ring
  have h2 :
      ((1 / (340 * (3 * R ^ 2) ^ 2 * L)) / (11 * R ^ 2)) * (33660 * R ^ 6 * L) = 1 := by
    rw [hprod_eq, ← mul_assoc, div_mul_cancel₀ _ hden2, one_div_mul_cancel hden1]
  linarith

/-! ### Part 3: Case 0 Variance Contradiction (Theorem 7.3 Case 0) -/

/-- **Case 0 Variance Upper Bound** (Theorem 7.3, Case 0):
    For `R ≥ 1`, `0 < Δ < 1 / (2240 * R ^ 2)`, and `V ≤ (2 * Δ + Δ ^ 2) + 8 * (R + 1) ^ 2 * Δ`,
    we have `V ≤ 35 * R ^ 2 * Δ`. -/
theorem case0_variance_le_35_sq {R Δ V : ℝ}
    (hR : 1 ≤ R) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1 / (2240 * R ^ 2))
    (hV : V ≤ (2 * Δ + Δ ^ 2) + 8 * (R + 1) ^ 2 * Δ) :
    V ≤ 35 * R ^ 2 * Δ := by
  have hR_pos : 0 < R := by linarith
  have hR2_ge1 : (1 : ℝ) ≤ R ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ R * R := mul_le_mul hR hR zero_le_one (le_of_lt hR_pos)
      _ = R ^ 2 := (sq R).symm
  have hden_pos : 0 < 2240 * R ^ 2 := by positivity
  have hΔ_mul : Δ * (2240 * R ^ 2) < 1 := by
    have h := mul_lt_mul_of_pos_right hΔ1 hden_pos
    rwa [one_div_mul_cancel (ne_of_gt hden_pos)] at h
  have hΔ_lt1 : Δ < 1 := by
    have h2240 : Δ * 2240 ≤ Δ * (2240 * R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hΔ0)
    linarith
  have hΔ2_le : Δ ^ 2 ≤ Δ := by
    calc Δ ^ 2 = Δ * Δ := sq Δ
      _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left (le_of_lt hΔ_lt1) (le_of_lt hΔ0)
      _ = Δ := mul_one Δ
  have h3Δ_le : 3 * Δ ≤ 3 * R ^ 2 * Δ := by
    have h := mul_le_mul_of_nonneg_right hR2_ge1 (by linarith : 0 ≤ 3 * Δ)
    have hrhs : R ^ 2 * (3 * Δ) = 3 * R ^ 2 * Δ := by ring
    linarith
  have hR1_sq : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by
    have hR1 : R + 1 ≤ 2 * R := by linarith
    calc (R + 1) ^ 2 = (R + 1) * (R + 1) := sq (R + 1)
      _ ≤ (2 * R) * (2 * R) := mul_le_mul hR1 hR1 (by linarith) (by linarith)
      _ = 4 * R ^ 2 := by ring
  have h8_le : 8 * (R + 1) ^ 2 * Δ ≤ 32 * R ^ 2 * Δ := by
    have h := mul_le_mul_of_nonneg_right hR1_sq (by linarith : 0 ≤ 8 * Δ)
    have hlhs : (R + 1) ^ 2 * (8 * Δ) = 8 * (R + 1) ^ 2 * Δ := by ring
    have hrhs : 4 * R ^ 2 * (8 * Δ) = 32 * R ^ 2 * Δ := by ring
    linarith
  linarith

/-- **Case 0 Strict Variance Bound** (Theorem 7.3, Case 0):
    Under the same hypotheses, `V < 1 / 64`. -/
theorem case0_variance_lt_one_div_64 {R Δ V : ℝ}
    (hR : 1 ≤ R) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1 / (2240 * R ^ 2))
    (hV : V ≤ (2 * Δ + Δ ^ 2) + 8 * (R + 1) ^ 2 * Δ) :
    V < 1 / 64 := by
  have h35 := case0_variance_le_35_sq hR hΔ0 hΔ1 hV
  have hR_pos : 0 < R := by linarith
  have hden_pos : 0 < 2240 * R ^ 2 := by positivity
  have hΔ_mul : Δ * (2240 * R ^ 2) < 1 := by
    have h := mul_lt_mul_of_pos_right hΔ1 hden_pos
    rwa [one_div_mul_cancel (ne_of_gt hden_pos)] at h
  have hid : 35 * R ^ 2 * Δ = (Δ * (2240 * R ^ 2)) / 64 := by ring
  linarith

/-- **Case 0 Variance Contradiction** (Theorem 7.3, Case 0):
    Combining `1 / 64 < V` with `V ≤ (2 * Δ + Δ ^ 2) + 8 * (R + 1) ^ 2 * Δ` and
    `0 < Δ < 1 / (2240 * R ^ 2)` (`R ≥ 1`) yields a contradiction. -/
theorem case0_variance_contradiction {R Δ V : ℝ}
    (hR : 1 ≤ R) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1 / (2240 * R ^ 2))
    (hV_gt : 1 / 64 < V) (hV_le : V ≤ (2 * Δ + Δ ^ 2) + 8 * (R + 1) ^ 2 * Δ) :
    False := by
  linarith [case0_variance_lt_one_div_64 hR hΔ0 hΔ1 hV_le]

/-- Markov tail estimate in Case 0: `(1 / 8) * μB ≤ Δ` implies `μB ≤ 8 * Δ`. -/
theorem case0_re_bound_markov {Δ μB : ℝ} (hmarkov : (1 / 8 : ℝ) * μB ≤ Δ) :
    μB ≤ 8 * Δ := by
  linarith

/-! ### Part 4: Three-Regime Master Assembly of Effective Main Theorem 1 (Theorem 7.6) -/

/-- **Abstract Three-Regime Master Dispatch** (Effective Main Theorem 1, Theorem 7.6):
    For any `m₁, m₀, V, V₀, R, M : ℝ`, given the three verified finite-`n` regime implications:
      - Lock 3 (`|m₁| ≤ m₀`),
      - Upgraded `W₂` Lock 2 (`|m₁| > m₀ ∧ R ^ 2 * V ≤ V₀`),
      - Effective Lock 1 (`|m₁| > m₀ ∧ R ^ 2 * V > V₀`),
    unconditionally conclude `1 < M`. -/
theorem effective_main_theorem_three_regime_dispatch {m₁ m₀ V V₀ R M : ℝ}
    (hlock3 : |m₁| ≤ m₀ → 1 < M)
    (hlock2 : m₀ < |m₁| → R ^ 2 * V ≤ V₀ → 1 < M)
    (hlock1 : m₀ < |m₁| → V₀ < R ^ 2 * V → 1 < M) :
    1 < M := by
  by_cases h1 : |m₁| ≤ m₀
  · exact hlock3 h1
  · have hm₁ : m₀ < |m₁| := lt_of_not_ge h1
    by_cases h2 : R ^ 2 * V ≤ V₀
    · exact hlock2 hm₁ h2
    · exact hlock1 hm₁ (lt_of_not_ge h2)

/-- Concrete degree-`n` empirical-measure specialization of the three-regime assembly
    using `meanW (n - 1) w` and `varAbs (n - 1) w` (Theorem 7.6). -/
theorem effective_main_theorem_assembly_n {n : ℕ} (w : Fin (n - 1) → ℂ) {m₀ V₀ M : ℝ}
    (hlock3 : ‖meanW (n - 1) w‖ ≤ m₀ → 1 < M)
    (hlock2 : m₀ < ‖meanW (n - 1) w‖ →
      (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w ≤ V₀ → 1 < M)
    (hlock1 : m₀ < ‖meanW (n - 1) w‖ →
      V₀ < (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w → 1 < M) :
    1 < M := by
  by_cases h1 : ‖meanW (n - 1) w‖ ≤ m₀
  · exact hlock3 h1
  · have hm₁ : m₀ < ‖meanW (n - 1) w‖ := lt_of_not_ge h1
    by_cases h2 : (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w ≤ V₀
    · exact hlock2 hm₁ h2
    · exact hlock1 hm₁ (lt_of_not_ge h2)

/-- Canonical v1.6 three-regime assembly at `m₀ = 1 / R₀` and `V₀ = 1 / 64` (Theorem 7.6). -/
theorem effective_main_theorem_v16_canonical {n : ℕ} (w : Fin (n - 1) → ℂ) {R₀ M : ℝ}
    (hlock3 : ‖meanW (n - 1) w‖ ≤ 1 / R₀ → 1 < M)
    (hlock2 : 1 / R₀ < ‖meanW (n - 1) w‖ →
      (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w ≤ 1 / 64 → 1 < M)
    (hlock1 : 1 / R₀ < ‖meanW (n - 1) w‖ →
      1 / 64 < (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w → 1 < M) :
    1 < M :=
  effective_main_theorem_assembly_n w hlock3 hlock2 hlock1

/-- **Lock 3 Strict Exceedance From Capacity Truncation** (Theorem 7.6, Regime 1):
    Directly lifts `CapacityTruncation.capacity_elimination_pow` to `1 < M` whenever
    `4 ^ n < (δ * n * R) ^ K`. -/
theorem lock3_capacity_exceeds_one {n K : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    {L R M δ : ℝ} (hL_pos : 0 < L) (hR_pos : 0 < R) (hM_pos : 0 < M) (hδ_nn : 0 ≤ δ)
    (hL_ge : ∀ k : Fin (n - 1), 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖w k‖)).card = K)
    (hcap : (L / ((n : ℝ) * R)) * ∏ k : Fin (n - 1), (‖w k‖ * L) ≤ (4 : ℝ) ^ n)
    (hRmax : (n : ℝ) * R ≤ M * L)
    (hthr : (4 : ℝ) ^ n < (δ * (n : ℝ) * R) ^ K) :
    1 < M := by
  have hpow := capacity_elimination_pow hn w hL_pos hR_pos hM_pos hδ_nn hL_ge hK hcap hRmax
  rw [zpow_neg, zpow_natCast] at hpow
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hgt_one : (1 : ℝ) < ((4 : ℝ) ^ n)⁻¹ * (δ * (n : ℝ) * R) ^ K := by
    have hmul := mul_lt_mul_of_pos_left hthr (inv_pos.mpr h4n_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt h4n_pos)] at hmul
  have hMpow : (1 : ℝ) < M ^ (K + 1) := lt_of_lt_of_le hgt_one hpow
  refine lt_of_not_ge (fun hM_le => ?_)
  have hle : M ^ (K + 1) ≤ 1 := by
    calc M ^ (K + 1) ≤ (1 : ℝ) ^ (K + 1) := pow_le_pow_left₀ (le_of_lt hM_pos) hM_le (K + 1)
      _ = 1 := one_pow (K + 1)
  linarith

/-- Monotonicity of the Effective Lock 1 and Lock 2 polynomial scales in `R ≤ R₀`
    (Theorem 7.6): `1 / (33660 * R₀ ^ 6) ≤ 1 / (33660 * R ^ 6)` and `R ^ 2 ≤ R₀ ^ 2`. -/
theorem effective_lock1_threshold_monotone {R R₀ : ℝ} (hR : 1 ≤ R) (hRR₀ : R ≤ R₀) :
    1 / (33660 * R₀ ^ 6) ≤ 1 / (33660 * R ^ 6) ∧ R ^ 2 ≤ R₀ ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hR₀_pos : 0 < R₀ := by linarith
  have hpow6 : R ^ 6 ≤ R₀ ^ 6 := pow_le_pow_left₀ (le_of_lt hR_pos) hRR₀ 6
  have hpow2 : R ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (le_of_lt hR_pos) hRR₀ 2
  refine ⟨?_, hpow2⟩
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 33660 * R₀ ^ 6)
    (by positivity : (0 : ℝ) < 33660 * R ^ 6)]
  linarith

/-- End-to-end Effective Main Theorem 1 assembly wiring `CapacityTruncation` (Lock 3)
    directly together with the Upgraded `W₂` Lock 2 (`V ≤ 1 / 64`) and Effective Lock 1
    (`V > 1 / 64`) branches (Theorem 7.6). -/
theorem effective_main_theorem_with_lock3_capacity {n K : ℕ} (hn : 2 ≤ n)
    (w : Fin (n - 1) → ℂ) {R₀ L R M δ : ℝ}
    (hL_pos : 0 < L) (hR_pos : 0 < R) (hM_pos : 0 < M) (hδ_nn : 0 ≤ δ)
    (hL_ge : ∀ k : Fin (n - 1), 1 ≤ ‖w k‖ * L)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖w k‖)).card = K)
    (hcap : (L / ((n : ℝ) * R)) * ∏ k : Fin (n - 1), (‖w k‖ * L) ≤ (4 : ℝ) ^ n)
    (hRmax : (n : ℝ) * R ≤ M * L)
    (hlock3_thr : ‖meanW (n - 1) w‖ ≤ 1 / R₀ → (4 : ℝ) ^ n < (δ * (n : ℝ) * R) ^ K)
    (hlock2 : 1 / R₀ < ‖meanW (n - 1) w‖ →
      (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w ≤ 1 / 64 → 1 < M)
    (hlock1 : 1 / R₀ < ‖meanW (n - 1) w‖ →
      1 / 64 < (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w → 1 < M) :
    1 < M :=
  effective_main_theorem_v16_canonical w
    (fun hsmall =>
      lock3_capacity_exceeds_one hn w hL_pos hR_pos hM_pos hδ_nn hL_ge hK hcap hRmax
        (hlock3_thr hsmall))
    hlock2 hlock1

end DualSmaleAsymptotic
