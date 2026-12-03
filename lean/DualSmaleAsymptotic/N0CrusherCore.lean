/-
  DualSmaleAsymptotic/N0CrusherCore.lean

  Pure-kernel Lean 4.36.0 formalization of the Wave-7 N₀-Crusher (Report 19,
  Theorems 2', 3', 4', 5', 6') and Wave-7 Final δ₀ Closure algebraic engines
  (Report 20, Lemma W7-B, Theorem W7-3(1), and Theorem W7-5(2)):
    1. Lemma B — 6-Line Universal Tangent-Line Lemma & Segment-2 Exact Identity
       (Report 19, Theorem 3'):
         - `log 5 > 8 / 5` proved cleanly from `log_two_gt_693_div_1000` + FTC on `[0, 1/9]`.
         - `tangentLine B t₀ t := (1 / 2) * log (B ^ 2 + t₀ ^ 2) + (t₀ / (B ^ 2 + t₀ ^ 2)) * (t - t₀)`.
         - Positivity at `t = 0`: `0 < tangentLine B t₀ 0 - (1 / 2) * log (B ^ 2)` (`t₀ ≥ 2 * B`).
         - Universal upper bound: `(1 / 2) * log (B ^ 2 + t ^ 2) ≤ tangentLine B t₀ t` (`∀ t ≥ 0`).
         - Universal gap bound: `tangentLine B t₀ M - (1 / 2) * log (τ ^ 2 + M ^ 2) ≤ -(τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + t₀ ^ 2))`
           for `0 < B ≤ (4 / 5) * τ`, `M ≥ 0`, `t₀ = max M (2 * B)`.
         - Exact Segment-2 vertical identity and strip bound `B₂ ^ 2 = 3456 / 10000`.
    2. Split-Integral Step 1 Exact Rational Inequalities & Theorem 4' Margin (Report 19):
         - `0 < (500 / 999) * 2 * (1998 / 1997) ^ 3 < 1003 / 1000`.
         - Near-origin `ψ(u)` bound on `[0, 1 / (1000 * R)]`.
         - Outer tail constants `1 - 1 / (2 * (100 / 89)) = 555 / 1000`, `1 / 0.555 < 1.802`, `1 + 1.802 < 2.81`.
         - Exact outer exponential integral on `[z₁, z₀]` and sharpened `Δ`-margin (`Δ < 0.005`).
    3. Exterior Containment `R₁ = (100 / 89) * R ^ 2 + R`, Sharpened `R₀`, & High-`b` 2D ACF
       (Report 19, Theorems 2', 3', 6'):
         - Exact identity `R ^ 2 * ρ / (1 - R * ρ) = 89 / 100` for `ρ = 1 / ((100 / 89) * R ^ 2 + R)`.
         - Strict exterior cap margin `109 / 10000 < √(1 - (89 / 100) ^ 2) - 89 / 200`.
         - `R₁ ≥ 235 / 100` for `R ≥ 107 / 100`, and `R₀(1/2, 1/2) = 404 / 5 = 80.8`.
         - High-`b` tail integral `∫ r in ((1 + ε) * R₁)..T, 1 / r ^ 3 ≤ 1 / (2 * (1 + ε) ^ 2 * R₁ ^ 2)`.
         - 4-term FTC bound `6931 / 10000 < log 2` and explicit high-`b` bounds
           `(396 / 100) / R₁ ^ 2 < J_hi(R₁)` and `(382 / 1000) / R₁ ^ 2 < m_f^hi(R₁)` (`R₁ ≥ 7416`).
    4. Decoupled Lock 2 (`V_cut = 3 / 20`) & Exact `N₀(0.5, 0.5) < 4.4e18` Certificate
       (Report 19, Theorems 5' & 6'):
         - 1-Line Variance–Modulus Miracle: `V_S + 2 * (1 - τ₂) * q / p + (1 - τ₂) ^ 2 * q ^ 2 / p ^ 2 ≤ M ^ 2 - 1`.
         - Decoupled Chebyshev `p ≥ 1 / 16`, AM–GM decay `(1 / 20) * t / M ^ 2`, Branch 1 `W₂` bound.
         - Unconditional end-to-end `N₀(0.5, 0.5) < 4.4 × 10^18` arithmetic assembly certificate.
    5. Report 20 Algebraic Miracles:
         - Lemma W7-B single-step & exact telescoping identity over `Finset.range m`.
         - Half-plane cone sum inequality and 1-line elimination of `c_* > 0` / `σ ≠ δ₀`.
         - Universal Genus-1 log bound `log ‖1 - w‖ + w.re ≤ (1 / 2) * ‖w‖ ^ 2`.
-/

import DualSmaleAsymptotic.EffectiveThresholdAssembly
import DualSmaleAsymptotic.GraceHeawoodUnivalence

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Exponential & Logarithm Helpers -/

/-- Elementary logarithm upper bound `log y ≤ y - 1` for `y > 0`, derived directly
    from `Real.add_one_le_exp`. -/
private lemma log_le_sub_one_of_pos' {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (Real.log y)
  rw [Real.exp_log hy] at h
  linarith

/-- Auxiliary degree-3 Taylor lower bound `1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x`
    for `x ≥ 0`, proved via iterated FTC. -/
private lemma exp_taylor3_le' {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2)) (Real.exp t - (1 + t)) t := by
      intro t _
      have hexp := (hasDerivAt_id' t).exp
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      have hp := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add hsq
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp t])
    have h0 : Real.exp 0 - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2) = 0 := by simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
        (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t _
    have hexp := (hasDerivAt_id' t).exp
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
  have h0 : Real.exp 0 - (1 + (0 : ℝ) + (0 : ℝ) ^ 2 / 2 + (0 : ℝ) ^ 3 / 6) = 0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

/-! ### Part 1: Lemma B — 6-Line Universal Tangent-Line Lemma & Segment-2 Identity (Report 19) -/

/-- The affine tangent line to `t ↦ (1 / 2) * log (B ^ 2 + t ^ 2)` at `t = t₀`
    (Report 19, Lemma B). -/
noncomputable def tangentLine (B t₀ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (B ^ 2 + t₀ ^ 2) + (t₀ / (B ^ 2 + t₀ ^ 2)) * (t - t₀)

/-- Self-contained rational lower bound `8 / 5 < Real.log 5`, proved from
    `log_two_gt_693_div_1000` and `2 / 9 ≤ Real.log (5 / 4)` via FTC on `[0, 1/9]`. -/
theorem log_five_gt_eight_fifths : (8 / 5 : ℝ) < Real.log 5 := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let g' : ℝ → ℝ := fun t => 2 * t ^ 2 / ((1 + t) * (1 - t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 9), HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 9)] at ht
    have h1p_ne : 1 + t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have h1m_ne : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have hlin1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1p_ne).comp t hlin1
    have hlin2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1m_ne).comp t hlin2
    have h2t : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
      ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
    refine ((hlog1.sub hlog2).sub h2t).congr_deriv ?_
    have hden_ne : (1 + t) * (1 - t) ≠ 0 := mul_ne_zero h1p_ne h1m_ne
    apply mul_right_cancel₀ hden_ne
    have ha : (1 + t)⁻¹ * ((1 + t) * (1 - t)) = 1 - t := by
      rw [← mul_assoc, inv_mul_cancel₀ h1p_ne, one_mul]
    have hb : (1 - t)⁻¹ * ((1 + t) * (1 - t)) = 1 + t := by
      rw [mul_comm (1 + t) (1 - t), ← mul_assoc, inv_mul_cancel₀ h1m_ne, one_mul]
    have hc : (2 * t ^ 2 / ((1 + t) * (1 - t))) * ((1 + t) * (1 - t)) = 2 * t ^ 2 :=
      div_mul_cancel₀ _ hden_ne
    dsimp only [g']
    linear_combination ha + hb - hc
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) (1 / 9)) := by
    dsimp only [g']
    refine (continuousOn_const.mul (continuousOn_id.pow 2)).div
      ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 9)] at ht
    change ((1 : ℝ) + t) * (1 - t) ≠ 0
    exact mul_ne_zero (ne_of_gt (by linarith [ht.1])) (ne_of_gt (by linarith [ht.2]))
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 9), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 9), g' t :=
    intervalIntegral.integral_nonneg (by norm_num) hnn
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp [Real.log_one]
  have hlog54 : (2 / 9 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    have hdiv : Real.log (1 + 1 / 9 : ℝ) - Real.log (1 - 1 / 9 : ℝ) = Real.log (5 / 4 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    dsimp only [g] at hftc
    linarith
  have hlog5 : Real.log (5 : ℝ) = Real.log 2 + Real.log 2 + Real.log (5 / 4 : ℝ) := by
    have h4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1
      norm_num
    rw [← h4, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith [log_two_gt_693_div_1000]

/-- Positivity of the Universal Tangent-Line gap at `t = 0` (Report 19, Lemma B):
    for `0 < B` and `2 * B ≤ t₀`,
      `0 < tangentLine B t₀ 0 - (1 / 2) * Real.log (B ^ 2)`. -/
theorem tangentLine_zero_gap_pos {B t₀ : ℝ} (hB : 0 < B) (ht₀ : 2 * B ≤ t₀) :
    0 < tangentLine B t₀ 0 - (1 / 2 : ℝ) * Real.log (B ^ 2) := by
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
  have hB2_ne : B ^ 2 ≠ 0 := ne_of_gt hB2_pos
  have hden_pos : 0 < B ^ 2 + t₀ ^ 2 := by positivity
  have hden_ne : B ^ 2 + t₀ ^ 2 ≠ 0 := ne_of_gt hden_pos
  set u : ℝ := t₀ ^ 2 / B ^ 2
  have hu_ge4 : (4 : ℝ) ≤ u := by
    rw [le_div_iff₀ hB2_pos]
    have hsq : (2 * B) ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (by linarith) ht₀ 2
    have h2B : (2 * B) ^ 2 = 4 * B ^ 2 := by ring
    linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_ne : 1 + u ≠ 0 := ne_of_gt h1u_pos
  have h1u_eq : 1 + u = (B ^ 2 + t₀ ^ 2) / B ^ 2 := by
    apply mul_right_cancel₀ hB2_ne
    have h1 : u * B ^ 2 = t₀ ^ 2 := div_mul_cancel₀ _ hB2_ne
    have h2 : ((B ^ 2 + t₀ ^ 2) / B ^ 2) * B ^ 2 = B ^ 2 + t₀ ^ 2 := div_mul_cancel₀ _ hB2_ne
    linear_combination h1 - h2
  have hfrac_eq : u / (1 + u) = t₀ ^ 2 / (B ^ 2 + t₀ ^ 2) := by
    apply mul_right_cancel₀ (mul_ne_zero h1u_ne hden_ne)
    have h1 : (u / (1 + u)) * (1 + u) = u := div_mul_cancel₀ _ h1u_ne
    have h2 : (t₀ ^ 2 / (B ^ 2 + t₀ ^ 2)) * (B ^ 2 + t₀ ^ 2) = t₀ ^ 2 := div_mul_cancel₀ _ hden_ne
    have h3 : u * B ^ 2 = t₀ ^ 2 := div_mul_cancel₀ _ hB2_ne
    have h4 : (1 + u) * B ^ 2 = B ^ 2 + t₀ ^ 2 := by linear_combination h3
    apply mul_right_cancel₀ hB2_ne
    calc (u / (1 + u)) * ((1 + u) * (B ^ 2 + t₀ ^ 2)) * B ^ 2
        = ((u / (1 + u)) * (1 + u)) * B ^ 2 * (B ^ 2 + t₀ ^ 2) := by ring
      _ = (u * B ^ 2) * (B ^ 2 + t₀ ^ 2) := by rw [h1]
      _ = t₀ ^ 2 * (B ^ 2 + t₀ ^ 2) := by rw [h3]
      _ = ((t₀ ^ 2 / (B ^ 2 + t₀ ^ 2)) * (B ^ 2 + t₀ ^ 2)) * ((1 + u) * B ^ 2) := by
          rw [h2, h4]
      _ = (t₀ ^ 2 / (B ^ 2 + t₀ ^ 2)) * ((1 + u) * (B ^ 2 + t₀ ^ 2)) * B ^ 2 := by ring
  have hgap_eq : tangentLine B t₀ 0 - (1 / 2 : ℝ) * Real.log (B ^ 2) =
      (1 / 2 : ℝ) * Real.log (1 + u) - u / (1 + u) := by
    unfold tangentLine
    rw [hfrac_eq, h1u_eq, Real.log_div hden_ne hB2_ne]
    ring
  rw [hgap_eq]
  let φ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.log (1 + s) - s / (1 + s)
  let φ' : ℝ → ℝ := fun s => (s - 1) / (2 * (1 + s) ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (4 : ℝ) u, HasDerivAt φ (φ' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hu_ge4] at hs
    have h1s_pos : 0 < 1 + s := by linarith [hs.1]
    have h1s_ne : 1 + s ≠ 0 := ne_of_gt h1s_pos
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (1 + x))
        ((1 / 2 : ℝ) * ((1 + s)⁻¹ * 1)) s :=
      ((Real.hasDerivAt_log h1s_ne).comp s hlin).const_mul (1 / 2 : ℝ)
    have hrat : HasDerivAt (fun x : ℝ => x / (1 + x)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
      (hasDerivAt_id' s).div hlin h1s_ne
    refine (hlog.sub hrat).congr_deriv ?_
    have hden_ne2 : 2 * (1 + s) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h1s_ne)
    apply mul_right_cancel₀ hden_ne2
    have ha : (1 + s)⁻¹ * (2 * (1 + s) ^ 2) = 2 * (1 + s) := by
      rw [show 2 * (1 + s) ^ 2 = (1 + s) * (2 * (1 + s)) by ring, ← mul_assoc,
        inv_mul_cancel₀ h1s_ne, one_mul]
    have hb : ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) * (2 * (1 + s) ^ 2) = 2 * (1 * (1 + s) - s * 1) := by
      rw [show 2 * (1 + s) ^ 2 = (1 + s) ^ 2 * 2 by ring, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 h1s_ne)]
      ring
    have hc : ((s - 1) / (2 * (1 + s) ^ 2)) * (2 * (1 + s) ^ 2) = s - 1 :=
      div_mul_cancel₀ _ hden_ne2
    dsimp only [φ']
    linear_combination (1 / 2 : ℝ) * ha - hb - hc
  have hcont : ContinuousOn φ' (Set.uIcc (4 : ℝ) u) := by
    dsimp only [φ']
    refine (continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2)) ?_
    intro s hs
    rw [Set.uIcc_of_le hu_ge4] at hs
    change 2 * ((1 : ℝ) + s) ^ 2 ≠ 0
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt (by linarith [hs.1])))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ s in (4 : ℝ)..u, φ' s := by
    refine intervalIntegral.integral_nonneg hu_ge4 (fun s hs => ?_)
    dsimp only [φ']
    have hs1 : 0 ≤ s - 1 := by linarith [hs.1]
    have h1s : 0 < 1 + s := by linarith [hs.1]
    positivity
  have hφ4 : 0 < φ 4 := by
    dsimp only [φ]
    have h14 : (1 + 4 : ℝ) = 5 := by norm_num
    rw [h14]
    linarith [log_five_gt_eight_fifths]
  dsimp only [φ] at hftc hφ4
  linarith

/-- **Lemma B, Part 1 (Universal Tangent-Line Upper Bound)** (Report 19):
    For `0 < B`, `2 * B ≤ t₀`, and EVERY `t ≥ 0`,
      `(1 / 2) * Real.log (B ^ 2 + t ^ 2) ≤ tangentLine B t₀ t`. -/
theorem universal_tangent_line_le {B t₀ t : ℝ} (hB : 0 < B) (ht₀ : 2 * B ≤ t₀) (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.log (B ^ 2 + t ^ 2) ≤ tangentLine B t₀ t := by
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
  have ht₀_pos : 0 < t₀ := by linarith
  have hden₀_pos : 0 < B ^ 2 + t₀ ^ 2 := by positivity
  have hden₀_ne : B ^ 2 + t₀ ^ 2 ≠ 0 := ne_of_gt hden₀_pos
  let D : ℝ → ℝ := fun x => tangentLine B t₀ x - (1 / 2 : ℝ) * Real.log (B ^ 2 + x ^ 2)
  let D' : ℝ → ℝ := fun x => (x - t₀) * (t₀ * x - B ^ 2) / ((B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2))
  have hD_deriv : ∀ x : ℝ, HasDerivAt D (D' x) x := by
    intro x
    have hdenx_pos : 0 < B ^ 2 + x ^ 2 := by positivity
    have hdenx_ne : B ^ 2 + x ^ 2 ≠ 0 := ne_of_gt hdenx_pos
    have hlin : HasDerivAt (fun s : ℝ => tangentLine B t₀ s) (t₀ / (B ^ 2 + t₀ ^ 2)) x := by
      unfold tangentLine
      have hsub : HasDerivAt (fun s : ℝ => s - t₀) 1 x :=
        ((hasDerivAt_id' x).sub (hasDerivAt_const x t₀)).congr_deriv (by ring)
      have hmul := hsub.const_mul (t₀ / (B ^ 2 + t₀ ^ 2))
      exact ((hasDerivAt_const x _).add hmul).congr_deriv (by ring)
    have hquad : HasDerivAt (fun s : ℝ => B ^ 2 + s ^ 2) (2 * x) x := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
        refine ((hasDerivAt_id' x).pow 2).congr_deriv ?_
        simp
      exact ((hasDerivAt_const x (B ^ 2)).add hsq).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log (B ^ 2 + s ^ 2))
        ((1 / 2 : ℝ) * ((B ^ 2 + x ^ 2)⁻¹ * (2 * x))) x :=
      ((Real.hasDerivAt_log hdenx_ne).comp x hquad).const_mul (1 / 2 : ℝ)
    refine (hlin.sub hlog).congr_deriv ?_
    have hprod_ne : (B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2) ≠ 0 := mul_ne_zero hden₀_ne hdenx_ne
    apply mul_right_cancel₀ hprod_ne
    have h1 : (t₀ / (B ^ 2 + t₀ ^ 2)) * ((B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2)) =
        t₀ * (B ^ 2 + x ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden₀_ne]
    have h2 : (B ^ 2 + x ^ 2)⁻¹ * ((B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2)) = B ^ 2 + t₀ ^ 2 := by
      rw [mul_comm (B ^ 2 + t₀ ^ 2) (B ^ 2 + x ^ 2), ← mul_assoc, inv_mul_cancel₀ hdenx_ne, one_mul]
    have h3 : D' x * ((B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2)) = (x - t₀) * (t₀ * x - B ^ 2) :=
      div_mul_cancel₀ _ hprod_ne
    linear_combination h1 - x * h2 - h3
  have hD'_contOn : ∀ a b : ℝ, ContinuousOn D' (Set.uIcc a b) := by
    intro a b
    dsimp only [D']
    refine ((continuousOn_id.sub continuousOn_const).mul
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)).div
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.pow 2))) ?_
    intro x _
    have hdenx : 0 < B ^ 2 + x ^ 2 := by positivity
    exact ne_of_gt (mul_pos hden₀_pos hdenx)
  have hDt₀ : D t₀ = 0 := by
    dsimp only [D, tangentLine]
    ring
  have hD0 : 0 < D 0 := by
    have h := tangentLine_zero_gap_pos hB ht₀
    dsimp only [D]
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact h
  have hcrit_lt : B ^ 2 / t₀ < t₀ := by
    rw [div_lt_iff₀ ht₀_pos]
    have hsq : (2 * B) ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (by linarith) ht₀ 2
    have h2B : (2 * B) ^ 2 = 4 * B ^ 2 := by ring
    linarith [sq t₀]
  suffices hD_nn : 0 ≤ D t by
    dsimp only [D] at hD_nn
    linarith
  by_cases h1 : t₀ ≤ t
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hD_deriv x) (hD'_contOn t₀ t).intervalIntegrable
    have hnn : 0 ≤ ∫ x in t₀..t, D' x := by
      refine intervalIntegral.integral_nonneg h1 (fun x hx => ?_)
      dsimp only [D']
      have hfac1 : 0 ≤ x - t₀ := by linarith [hx.1]
      have hfac2 : 0 ≤ t₀ * x - B ^ 2 := by
        have hmul : t₀ * t₀ ≤ t₀ * x := mul_le_mul_of_nonneg_left hx.1 (le_of_lt ht₀_pos)
        have hsq : (2 * B) ^ 2 ≤ t₀ ^ 2 := pow_le_pow_left₀ (by linarith) ht₀ 2
        have h2B : (2 * B) ^ 2 = 4 * B ^ 2 := by ring
        linarith [sq t₀]
      have hdenx : 0 < B ^ 2 + x ^ 2 := by positivity
      exact div_nonneg (mul_nonneg hfac1 hfac2) (le_of_lt (mul_pos hden₀_pos hdenx))
    linarith
  · have ht_lt : t < t₀ := lt_of_not_ge h1
    by_cases h2 : B ^ 2 / t₀ ≤ t
    · have hneg_deriv : ∀ x ∈ Set.uIcc t t₀, HasDerivAt (fun s => -D s) (-D' x) x :=
        fun x _ => (hD_deriv x).neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        hneg_deriv ((hD'_contOn t t₀).neg).intervalIntegrable
      have hnn : 0 ≤ ∫ x in t..t₀, -D' x := by
        refine intervalIntegral.integral_nonneg (le_of_lt ht_lt) (fun x hx => ?_)
        have hfac1 : 0 ≤ t₀ - x := by linarith [hx.2]
        have hfac2 : 0 ≤ t₀ * x - B ^ 2 := by
          have hmul : B ^ 2 ≤ x * t₀ := (div_le_iff₀ ht₀_pos).mp (le_trans h2 hx.1)
          rw [mul_comm] at hmul
          linarith
        have hdenx : 0 < B ^ 2 + x ^ 2 := by positivity
        have hrewrite : -D' x = (t₀ - x) * (t₀ * x - B ^ 2) / ((B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2)) := by
          dsimp only [D']
          ring
        rw [hrewrite]
        exact div_nonneg (mul_nonneg hfac1 hfac2) (le_of_lt (mul_pos hden₀_pos hdenx))
      linarith
    · have ht_le_crit : t ≤ B ^ 2 / t₀ := le_of_lt (lt_of_not_ge h2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hD_deriv x) (hD'_contOn 0 t).intervalIntegrable
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..t, D' x := by
        refine intervalIntegral.integral_nonneg ht (fun x hx => ?_)
        have hfac1 : 0 ≤ t₀ - x := by linarith [hx.2, hcrit_lt]
        have hfac2 : 0 ≤ B ^ 2 - t₀ * x := by
          have hmul : x * t₀ ≤ B ^ 2 := (le_div_iff₀ ht₀_pos).mp (le_trans hx.2 ht_le_crit)
          rw [mul_comm] at hmul
          linarith
        have hdenx : 0 < B ^ 2 + x ^ 2 := by positivity
        have hrewrite : D' x = (t₀ - x) * (B ^ 2 - t₀ * x) / ((B ^ 2 + t₀ ^ 2) * (B ^ 2 + x ^ 2)) := by
          dsimp only [D']
          ring
        rw [hrewrite]
        exact div_nonneg (mul_nonneg hfac1 hfac2) (le_of_lt (mul_pos hden₀_pos hdenx))
      linarith

/-- **Lemma B, Part 2 (Universal Tangent-Line Gap Inequality)** (Report 19):
    For `0 < τ`, `0 < B ≤ (4 / 5) * τ`, `0 ≤ M`, and `t₀ = max M (2 * B)`:
      `tangentLine B t₀ M - (1 / 2) * Real.log (τ ^ 2 + M ^ 2) ≤ -((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + t₀ ^ 2)))`. -/
theorem universal_tangent_line_gap {τ B M : ℝ}
    (hτ : 0 < τ) (hB : 0 < B) (hBτ : B ≤ (4 / 5 : ℝ) * τ) (hM : 0 ≤ M) :
    tangentLine B (max M (2 * B)) M - (1 / 2 : ℝ) * Real.log (τ ^ 2 + M ^ 2) ≤
      -((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + (max M (2 * B)) ^ 2))) := by
  by_cases hcase : 2 * B ≤ M
  · have hmax : max M (2 * B) = M := max_eq_left hcase
    rw [hmax]
    unfold tangentLine
    have hnum_pos : 0 < B ^ 2 + M ^ 2 := by positivity
    have hden_pos : 0 < τ ^ 2 + M ^ 2 := by positivity
    have hratio_pos : 0 < (B ^ 2 + M ^ 2) / (τ ^ 2 + M ^ 2) := div_pos hnum_pos hden_pos
    have hlog_sub : (1 / 2 : ℝ) * Real.log (B ^ 2 + M ^ 2) +
        M / (B ^ 2 + M ^ 2) * (M - M) - (1 / 2 : ℝ) * Real.log (τ ^ 2 + M ^ 2) =
        (1 / 2 : ℝ) * Real.log ((B ^ 2 + M ^ 2) / (τ ^ 2 + M ^ 2)) := by
      rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
      ring
    rw [hlog_sub]
    have hle := log_le_sub_one_of_pos' hratio_pos
    have hid : (1 / 2 : ℝ) * ((B ^ 2 + M ^ 2) / (τ ^ 2 + M ^ 2) - 1) =
        -((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + M ^ 2))) := by
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hden_pos))
      have h1 : ((B ^ 2 + M ^ 2) / (τ ^ 2 + M ^ 2)) * (τ ^ 2 + M ^ 2) = B ^ 2 + M ^ 2 :=
        div_mul_cancel₀ _ (ne_of_gt hden_pos)
      have h2 : ((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + M ^ 2))) * (2 * (τ ^ 2 + M ^ 2)) =
          τ ^ 2 - B ^ 2 :=
        div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ne_of_gt hden_pos))
      linear_combination h1 + h2
    linarith
  · have hM_le : M ≤ 2 * B := le_of_lt (lt_of_not_ge hcase)
    have hmax : max M (2 * B) = 2 * B := max_eq_right hM_le
    rw [hmax]
    let Φ : ℝ → ℝ := fun s => tangentLine B (2 * B) s - (1 / 2 : ℝ) * Real.log (τ ^ 2 + s ^ 2)
    let Φ' : ℝ → ℝ := fun s => (2 : ℝ) / (5 * B) - s / (τ ^ 2 + s ^ 2)
    have h5B2 : B ^ 2 + (2 * B) ^ 2 = 5 * B ^ 2 := by ring
    have hderiv : ∀ s ∈ Set.uIcc M (2 * B), HasDerivAt Φ (Φ' s) s := by
      intro s _
      have hdens_pos : 0 < τ ^ 2 + s ^ 2 := by positivity
      have hdens_ne : τ ^ 2 + s ^ 2 ≠ 0 := ne_of_gt hdens_pos
      have hlin : HasDerivAt (fun x : ℝ => tangentLine B (2 * B) x) (2 * B / (B ^ 2 + (2 * B) ^ 2)) s := by
        unfold tangentLine
        have hsub : HasDerivAt (fun x : ℝ => x - 2 * B) 1 s :=
          ((hasDerivAt_id' s).sub (hasDerivAt_const s (2 * B))).congr_deriv (by ring)
        exact ((hasDerivAt_const s _).add (hsub.const_mul _)).congr_deriv (by ring)
      have hquad : HasDerivAt (fun x : ℝ => τ ^ 2 + x ^ 2) (2 * s) s := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
          refine ((hasDerivAt_id' s).pow 2).congr_deriv ?_
          simp
        exact ((hasDerivAt_const s (τ ^ 2)).add hsq).congr_deriv (by ring)
      have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (τ ^ 2 + x ^ 2))
          ((1 / 2 : ℝ) * ((τ ^ 2 + s ^ 2)⁻¹ * (2 * s))) s :=
        ((Real.hasDerivAt_log hdens_ne).comp s hquad).const_mul (1 / 2 : ℝ)
      refine (hlin.sub hlog).congr_deriv ?_
      have hcoef : 2 * B / (B ^ 2 + (2 * B) ^ 2) = 2 / (5 * B) := by
        rw [h5B2]
        apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (5 : ℝ) ≠ 0) (pow_ne_zero 2 (ne_of_gt hB)))
        have h1 : (2 * B / (5 * B ^ 2)) * (5 * B ^ 2) = 2 * B :=
          div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt hB)))
        have h2 : (2 / (5 * B)) * (5 * B ^ 2) = 2 * B := by
          rw [show 5 * B ^ 2 = (5 * B) * B by ring, ← mul_assoc,
            div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ne_of_gt hB))]
        linarith
      have hterm2 : (1 / 2 : ℝ) * ((τ ^ 2 + s ^ 2)⁻¹ * (2 * s)) = s / (τ ^ 2 + s ^ 2) := by
        rw [div_eq_mul_inv]
        ring
      dsimp only [Φ']
      linarith
    have hcont : ContinuousOn Φ' (Set.uIcc M (2 * B)) := by
      dsimp only [Φ']
      refine continuousOn_const.sub (continuousOn_id.div (continuousOn_const.add (continuousOn_id.pow 2)) ?_)
      intro s _
      exact ne_of_gt (by positivity : 0 < τ ^ 2 + s ^ 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hnn : 0 ≤ ∫ s in M..(2 * B), Φ' s := by
      refine intervalIntegral.integral_nonneg hM_le (fun s _ => ?_)
      dsimp only [Φ']
      have hge_half : 1 / (2 * τ) ≤ 2 / (5 * B) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ) (by positivity : (0 : ℝ) < 5 * B)]
        linarith
      have hle_half : s / (τ ^ 2 + s ^ 2) ≤ 1 / (2 * τ) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < τ ^ 2 + s ^ 2) (by positivity : (0 : ℝ) < 2 * τ)]
        have hsq : 0 ≤ (τ - s) ^ 2 := sq_nonneg (τ - s)
        have hexp : 1 * (τ ^ 2 + s ^ 2) - s * (2 * τ) = (τ - s) ^ 2 := by ring
        linarith
      linarith
    have hΦ_top : Φ (2 * B) ≤ -((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + (2 * B) ^ 2))) := by
      dsimp only [Φ, tangentLine]
      have hnum_pos : 0 < B ^ 2 + (2 * B) ^ 2 := by positivity
      have hden_pos : 0 < τ ^ 2 + (2 * B) ^ 2 := by positivity
      have hratio_pos : 0 < (B ^ 2 + (2 * B) ^ 2) / (τ ^ 2 + (2 * B) ^ 2) := div_pos hnum_pos hden_pos
      have hlog_sub : (1 / 2 : ℝ) * Real.log (B ^ 2 + (2 * B) ^ 2) +
          2 * B / (B ^ 2 + (2 * B) ^ 2) * (2 * B - 2 * B) -
          (1 / 2 : ℝ) * Real.log (τ ^ 2 + (2 * B) ^ 2) =
          (1 / 2 : ℝ) * Real.log ((B ^ 2 + (2 * B) ^ 2) / (τ ^ 2 + (2 * B) ^ 2)) := by
        rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
        ring
      rw [hlog_sub]
      have hle := log_le_sub_one_of_pos' hratio_pos
      have hid : (1 / 2 : ℝ) * ((B ^ 2 + (2 * B) ^ 2) / (τ ^ 2 + (2 * B) ^ 2) - 1) =
          -((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + (2 * B) ^ 2))) := by
        apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hden_pos))
        have h1 : ((B ^ 2 + (2 * B) ^ 2) / (τ ^ 2 + (2 * B) ^ 2)) * (τ ^ 2 + (2 * B) ^ 2) =
            B ^ 2 + (2 * B) ^ 2 := div_mul_cancel₀ _ (ne_of_gt hden_pos)
        have h2 : ((τ ^ 2 - B ^ 2) / (2 * (τ ^ 2 + (2 * B) ^ 2))) * (2 * (τ ^ 2 + (2 * B) ^ 2)) =
            τ ^ 2 - B ^ 2 := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ne_of_gt hden_pos))
        linear_combination h1 + h2
      linarith
    dsimp only [Φ] at hftc hΦ_top
    linarith

/-- **Segment-2 Exact Vertical-Line Algebraic Identity** (Report 19, Step 2 Subcase B2):
    For `u = ⟨1 + d, y⟩` and `z = ⟨1 / (1 + M ^ 2), -(λ * M / (1 + M ^ 2))⟩`,
      `(1 + M ^ 2) * ‖1 - u * z‖ ^ 2 = (M - λ * y) ^ 2 +
         (-(1 - λ ^ 2) * (M ^ 2 - y ^ 2) - 2 * d * M ^ 2 * (1 - λ ^ 2) + d ^ 2 * (1 + λ ^ 2 * M ^ 2)) / (1 + M ^ 2)`. -/
theorem segment2_vertical_identity (d y M lam : ℝ) :
    (1 + M ^ 2) * ‖(1 : ℂ) - (⟨1 + d, y⟩ : ℂ) * (⟨1 / (1 + M ^ 2), -(lam * M / (1 + M ^ 2))⟩ : ℂ)‖ ^ 2 =
      (M - lam * y) ^ 2 +
        (-(1 - lam ^ 2) * (M ^ 2 - y ^ 2) - 2 * d * M ^ 2 * (1 - lam ^ 2) +
          d ^ 2 * (1 + lam ^ 2 * M ^ 2)) / (1 + M ^ 2) := by
  have hden_pos : 0 < 1 + M ^ 2 := by positivity
  have hden_ne : 1 + M ^ 2 ≠ 0 := ne_of_gt hden_pos
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im]
  apply mul_right_cancel₀ hden_ne
  have h1 : (1 / (1 + M ^ 2)) * (1 + M ^ 2) = 1 := one_div_mul_cancel hden_ne
  have h2 : (lam * M / (1 + M ^ 2)) * (1 + M ^ 2) = lam * M := div_mul_cancel₀ _ hden_ne
  have h3 : ((-(1 - lam ^ 2) * (M ^ 2 - y ^ 2) - 2 * d * M ^ 2 * (1 - lam ^ 2) +
      d ^ 2 * (1 + lam ^ 2 * M ^ 2)) / (1 + M ^ 2)) * (1 + M ^ 2) =
      -(1 - lam ^ 2) * (M ^ 2 - y ^ 2) - 2 * d * M ^ 2 * (1 - lam ^ 2) +
        d ^ 2 * (1 + lam ^ 2 * M ^ 2) := div_mul_cancel₀ _ hden_ne
  have ha : (1 - ((1 + d) * (1 / (1 + M ^ 2)) - y * -(lam * M / (1 + M ^ 2)))) * (1 + M ^ 2) =
      M ^ 2 - lam * M * y - d := by
    linear_combination -(1 + d) * h1 - y * h2
  have hb : (0 - ((1 + d) * -(lam * M / (1 + M ^ 2)) + y * (1 / (1 + M ^ 2)))) * (1 + M ^ 2) =
      lam * M + lam * M * d - y := by
    linear_combination (1 + d) * h2 - y * h1
  have hlhs :
      (1 + M ^ 2) *
        ((1 - ((1 + d) * (1 / (1 + M ^ 2)) - y * -(lam * M / (1 + M ^ 2)))) *
          (1 - ((1 + d) * (1 / (1 + M ^ 2)) - y * -(lam * M / (1 + M ^ 2)))) +
         (0 - ((1 + d) * -(lam * M / (1 + M ^ 2)) + y * (1 / (1 + M ^ 2)))) *
          (0 - ((1 + d) * -(lam * M / (1 + M ^ 2)) + y * (1 / (1 + M ^ 2))))) * (1 + M ^ 2) =
      (M ^ 2 - lam * M * y - d) ^ 2 + (lam * M + lam * M * d - y) ^ 2 := by
    calc (1 + M ^ 2) *
          ((1 - ((1 + d) * (1 / (1 + M ^ 2)) - y * -(lam * M / (1 + M ^ 2)))) *
            (1 - ((1 + d) * (1 / (1 + M ^ 2)) - y * -(lam * M / (1 + M ^ 2)))) +
           (0 - ((1 + d) * -(lam * M / (1 + M ^ 2)) + y * (1 / (1 + M ^ 2)))) *
            (0 - ((1 + d) * -(lam * M / (1 + M ^ 2)) + y * (1 / (1 + M ^ 2))))) * (1 + M ^ 2)
        = ((1 - ((1 + d) * (1 / (1 + M ^ 2)) - y * -(lam * M / (1 + M ^ 2)))) * (1 + M ^ 2)) ^ 2 +
          ((0 - ((1 + d) * -(lam * M / (1 + M ^ 2)) + y * (1 / (1 + M ^ 2)))) * (1 + M ^ 2)) ^ 2 := by
          ring
      _ = (M ^ 2 - lam * M * y - d) ^ 2 + (lam * M + lam * M * d - y) ^ 2 := by rw [ha, hb]
  rw [hlhs]
  linear_combination -h3

/-- **Segment-2 Strip Upper Bound** (Report 19, Step 2 Subcase B2):
    For `|y| ≤ M`, `0 ≤ λ ≤ 1`, and `-(16 / 100) ≤ d ≤ 30 / 100`, with `B₂ ^ 2 = 3456 / 10000`:
      `‖1 - u * z(λ)‖ ^ 2 ≤ ((M - λ * y) ^ 2 + 3456 / 10000) / (1 + M ^ 2)`. -/
theorem segment2_strip_bound {d y M lam : ℝ}
    (hyM : |y| ≤ M) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hd_lo : -(16 / 100 : ℝ) ≤ d) (hd_hi : d ≤ 30 / 100) :
    ‖(1 : ℂ) - (⟨1 + d, y⟩ : ℂ) * (⟨1 / (1 + M ^ 2), -(lam * M / (1 + M ^ 2))⟩ : ℂ)‖ ^ 2 ≤
      ((M - lam * y) ^ 2 + 3456 / 10000) / (1 + M ^ 2) := by
  have hden_pos : 0 < 1 + M ^ 2 := by positivity
  have hlam2_le : lam ^ 2 ≤ 1 := by
    calc lam ^ 2 = lam * lam := sq lam
      _ ≤ 1 * 1 := mul_le_mul hlam1 hlam1 hlam0 zero_le_one
      _ = 1 := one_mul 1
  have h1mlam2 : 0 ≤ 1 - lam ^ 2 := by linarith
  have hy2_le : y ^ 2 ≤ M ^ 2 := by
    have hM0 : 0 ≤ M := le_trans (abs_nonneg y) hyM
    have h := pow_le_pow_left₀ (abs_nonneg y) hyM 2
    rwa [sq_abs] at h
  have hterm1 : 0 ≤ (1 - lam ^ 2) * (M ^ 2 - y ^ 2) := mul_nonneg h1mlam2 (by linarith)
  have hnum_le :
      -(1 - lam ^ 2) * (M ^ 2 - y ^ 2) - 2 * d * M ^ 2 * (1 - lam ^ 2) +
        d ^ 2 * (1 + lam ^ 2 * M ^ 2) ≤ (3456 / 10000 : ℝ) * (1 + M ^ 2) := by
    have hfac_le : 1 + lam ^ 2 * M ^ 2 ≤ 1 + M ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlam2_le (sq_nonneg M)
      linarith
    by_cases hd0 : d ≤ 0
    · have hnd : 0 ≤ -d := by linarith
      have hnd_le : -d ≤ 16 / 100 := by linarith
      have hd2_le : d ^ 2 ≤ (16 / 100 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ hnd hnd_le 2
        have hsq : (-d) ^ 2 = d ^ 2 := by ring
        linarith
      have hlin_le : -2 * d * M ^ 2 * (1 - lam ^ 2) ≤ (32 / 100 : ℝ) * (1 + M ^ 2) := by
        have h1 : 2 * (-d) ≤ 32 / 100 := by linarith
        have h2 : M ^ 2 * (1 - lam ^ 2) ≤ 1 + M ^ 2 := by
          have := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg lam] : 1 - lam ^ 2 ≤ 1) (sq_nonneg M)
          linarith
        have h3 : (2 * (-d)) * (M ^ 2 * (1 - lam ^ 2)) ≤ (32 / 100 : ℝ) * (1 + M ^ 2) :=
          mul_le_mul h1 h2 (mul_nonneg (sq_nonneg M) h1mlam2) (by norm_num)
        have heq : -2 * d * M ^ 2 * (1 - lam ^ 2) = (2 * (-d)) * (M ^ 2 * (1 - lam ^ 2)) := by ring
        linarith
      have hquad_le : d ^ 2 * (1 + lam ^ 2 * M ^ 2) ≤ (16 / 100 : ℝ) ^ 2 * (1 + M ^ 2) :=
        mul_le_mul hd2_le hfac_le (by positivity) (by norm_num)
      have hsum_c : (32 / 100 : ℝ) * (1 + M ^ 2) + (16 / 100 : ℝ) ^ 2 * (1 + M ^ 2) =
          (3456 / 10000 : ℝ) * (1 + M ^ 2) := by ring
      linarith
    · have hd_pos : 0 ≤ d := le_of_lt (lt_of_not_ge hd0)
      have hd2_le : d ^ 2 ≤ (30 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos hd_hi 2
      have hlin_nn : 0 ≤ 2 * d * M ^ 2 * (1 - lam ^ 2) := by positivity
      have hquad_le : d ^ 2 * (1 + lam ^ 2 * M ^ 2) ≤ (30 / 100 : ℝ) ^ 2 * (1 + M ^ 2) :=
        mul_le_mul hd2_le hfac_le (by positivity) (by norm_num)
      have hconst : (30 / 100 : ℝ) ^ 2 ≤ 3456 / 10000 := by norm_num
      have hmul_c : (30 / 100 : ℝ) ^ 2 * (1 + M ^ 2) ≤ (3456 / 10000 : ℝ) * (1 + M ^ 2) :=
        mul_le_mul_of_nonneg_right hconst (le_of_lt hden_pos)
      linarith
  have hdiv_le :
      (-(1 - lam ^ 2) * (M ^ 2 - y ^ 2) - 2 * d * M ^ 2 * (1 - lam ^ 2) +
        d ^ 2 * (1 + lam ^ 2 * M ^ 2)) / (1 + M ^ 2) ≤ 3456 / 10000 :=
    (div_le_iff₀ hden_pos).mpr hnum_le
  have hid := segment2_vertical_identity d y M lam
  rw [le_div_iff₀ hden_pos, mul_comm]
  linarith

/-! ### Part 2: Split-Integral Step 1 Exact Rational Inequalities & Theorem 4' Margin (Report 19) -/

/-- Exact Split-Integral Step 1 constant inequality (Report 19, Theorem 4'):
    `0 < (500 / 999) * 2 * (1998 / 1997) ^ 3 < 1003 / 1000`. -/
theorem split_step1_const_bound :
    (0 : ℝ) < (500 / 999 : ℝ) * 2 * (1998 / 1997 : ℝ) ^ 3 ∧
    (500 / 999 : ℝ) * 2 * (1998 / 1997 : ℝ) ^ 3 < 1003 / 1000 := by
  norm_num

/-- Near-origin `ψ(u)` upper bound on `[0, 1 / (1000 * R)]` (Report 19, Theorem 4' Step 1):
    for `1 ≤ R` and `0 ≤ u ≤ 1 / (1000 * R)`:
      `u ^ 2 / (2 * (1 - u)) ≤ (500 / 999) * u ^ 2` and
      `(500 / 999) * u ^ 2 ≤ (1 / 1998) * (1 / R) * u`. -/
theorem split_step1_near_origin_psi_bound {R u : ℝ}
    (hR : 1 ≤ R) (hu0 : 0 ≤ u) (hu_le : u ≤ 1 / (1000 * R)) :
    u ^ 2 / (2 * (1 - u)) ≤ (500 / 999 : ℝ) * u ^ 2 ∧
    (500 / 999 : ℝ) * u ^ 2 ≤ (1 / 1998 : ℝ) * (1 / R) * u := by
  have hR_pos : 0 < R := by linarith
  have hu_le_1000 : u ≤ 1 / 1000 := by
    have h1 : 1 / (1000 * R) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * R) (by norm_num : (0 : ℝ) < 1000)]
      linarith
    linarith
  have h1mu_ge : 999 / 1000 ≤ 1 - u := by linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - u))]
    have hcoef : (1 : ℝ) ≤ (500 / 999 : ℝ) * (2 * (1 - u)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcoef (sq_nonneg u)
    have hlhs : u ^ 2 * 1 = u ^ 2 := mul_one _
    have hrhs : u ^ 2 * ((500 / 999 : ℝ) * (2 * (1 - u))) =
        (500 / 999 : ℝ) * u ^ 2 * (2 * (1 - u)) := by ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hu_le (by positivity : (0 : ℝ) ≤ (500 / 999 : ℝ) * u)
    have hlhs : (500 / 999 : ℝ) * u * u = (500 / 999 : ℝ) * u ^ 2 := by ring
    have hrhs : (500 / 999 : ℝ) * u * (1 / (1000 * R)) = (1 / 1998 : ℝ) * (1 / R) * u := by
      apply mul_right_cancel₀ (ne_of_gt hR_pos)
      have h1 : (1 / (1000 * R)) * R = 1 / 1000 := by
        apply mul_right_cancel₀ (by norm_num : (1000 : ℝ) ≠ 0)
        calc (1 / (1000 * R)) * R * 1000 = (1 / (1000 * R)) * (1000 * R) := by ring
          _ = 1 := one_div_mul_cancel (mul_ne_zero (by norm_num) (ne_of_gt hR_pos))
          _ = (1 / 1000) * 1000 := by norm_num
      have h2 : (1 / R) * R = 1 := one_div_mul_cancel (ne_of_gt hR_pos)
      linear_combination (500 / 999 : ℝ) * u * h1 - (1 / 1998 : ℝ) * u * h2
    linarith

/-- Exact outer tail constants for Split-Integral Step 1 on `[z₁, z₀]` (Report 19, Theorem 4'):
    `1 - 1 / (2 * (100 / 89)) = 555 / 1000`, `1 / 0.555 < 1.802`, and `1 + 1.802 < 2.81`. -/
theorem split_step1_outer_tail_const :
    1 - 1 / (2 * (100 / 89 : ℝ)) = 555 / 1000 ∧
    (1 : ℝ) / (555 / 1000 : ℝ) < 1802 / 1000 ∧
    (1 : ℝ) + 1802 / 1000 < 281 / 100 := by
  norm_num

/-- Exact outer exponential integral on `[z₁, z₀]` (Report 19, Theorem 4' Step 1):
    for `α > 0` and `z₁ ≤ z₀`,
      `∫ u in z₁..z₀, exp (-α * u) = (exp (-α * z₁) - exp (-α * z₀)) / α ≤ exp (-α * z₁) / α`. -/
theorem split_step1_outer_integral_bound {α z₁ z₀ : ℝ} (hα : 0 < α) (hz : z₁ ≤ z₀) :
    ∫ u in z₁..z₀, Real.exp (-α * u) = (Real.exp (-α * z₁) - Real.exp (-α * z₀)) / α ∧
    ∫ u in z₁..z₀, Real.exp (-α * u) ≤ Real.exp (-α * z₁) / α := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hderiv : ∀ u ∈ Set.uIcc z₁ z₀,
      HasDerivAt (fun s : ℝ => -(Real.exp (-α * s)) / α) (Real.exp (-α * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ => -α * s) (-α) u :=
      ((hasDerivAt_id' u).const_mul (-α)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-α * s)) (Real.exp (-α * u) * (-α)) u :=
      hlin.exp
    refine (hexp.neg.div_const α).congr_deriv ?_
    have hnum : -(Real.exp (-α * u) * (-α)) = Real.exp (-α * u) * α := by ring
    rw [hnum, mul_div_cancel_right₀ _ hα_ne]
  have hcont : Continuous (fun u : ℝ => Real.exp (-α * u)) := by fun_prop
  have heq : ∫ u in z₁..z₀, Real.exp (-α * u) = (Real.exp (-α * z₁) - Real.exp (-α * z₀)) / α := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable z₁ z₀)]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have htail_pos : 0 < Real.exp (-α * z₀) / α := div_pos (Real.exp_pos _) hα
  have hsub : (Real.exp (-α * z₁) - Real.exp (-α * z₀)) / α =
      Real.exp (-α * z₁) / α - Real.exp (-α * z₀) / α := sub_div _ _ _
  linarith

/-- **Sharpened Theorem 4' `Δ`-Margin Algebra** (Report 19, line 202):
    If `0 < Δ < 5 / 1000`, `e₁ ≤ (96 / 100) * Δ`, `e₂ ≤ (15 / 1000) * Δ`, and
    `e₃ ≤ (15 / 1000) * Δ`, then `1 < (1 + Δ) * (1 - e₁ - e₂) - e₃`. -/
theorem split_step1_delta_margin {Δ e₁ e₂ e₃ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 5 / 1000)
    (he₁ : e₁ ≤ (96 / 100 : ℝ) * Δ)
    (he₂ : e₂ ≤ (15 / 1000 : ℝ) * Δ)
    (he₃ : e₃ ≤ (15 / 1000 : ℝ) * Δ) :
    (1 : ℝ) < (1 + Δ) * (1 - e₁ - e₂) - e₃ := by
  have hsub : 1 - (975 / 1000 : ℝ) * Δ ≤ 1 - e₁ - e₂ := by linarith
  have hmul : (1 + Δ) * (1 - (975 / 1000 : ℝ) * Δ) ≤ (1 + Δ) * (1 - e₁ - e₂) :=
    mul_le_mul_of_nonneg_left hsub (by linarith)
  have hquad_pos : 0 < Δ * ((10 / 1000 : ℝ) - (975 / 1000 : ℝ) * Δ) :=
    mul_pos hΔ0 (by linarith)
  have hid : (1 + Δ) * (1 - (975 / 1000 : ℝ) * Δ) - (15 / 1000 : ℝ) * Δ =
      1 + Δ * ((10 / 1000 : ℝ) - (975 / 1000 : ℝ) * Δ) := by ring
  linarith

/-! ### Part 3: Exterior Containment `R₁`, Sharpened `R₀`, & High-`b` 2D ACF (Report 19) -/

/-- **Sharpened Exterior Containment Exact Identity** (Report 19, Step 1.2):
    With `R₁ = (100 / 89) * R ^ 2 + R` and `ρ = 1 / R₁`, for every `R > 0`:
      `R ^ 2 * ρ / (1 - R * ρ) = 89 / 100`. -/
theorem exterior_containment_kappa_identity {R : ℝ} (hR : 0 < R) :
    let R₁ : ℝ := (100 / 89 : ℝ) * R ^ 2 + R
    let ρ : ℝ := 1 / R₁
    R ^ 2 * ρ / (1 - R * ρ) = 89 / 100 := by
  dsimp only
  set R₁ : ℝ := (100 / 89 : ℝ) * R ^ 2 + R
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  have hR₁_ne : R₁ ≠ 0 := ne_of_gt hR₁_pos
  have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hR)
  have h1m : 1 - R * (1 / R₁) = ((100 / 89 : ℝ) * R ^ 2) / R₁ := by
    apply mul_right_cancel₀ hR₁_ne
    have h1 : (1 / R₁) * R₁ = 1 := one_div_mul_cancel hR₁_ne
    have h2 : (((100 / 89 : ℝ) * R ^ 2) / R₁) * R₁ = (100 / 89 : ℝ) * R ^ 2 :=
      div_mul_cancel₀ _ hR₁_ne
    have hR₁_def : R₁ = (100 / 89 : ℝ) * R ^ 2 + R := rfl
    linear_combination -R * h1 - h2 + hR₁_def
  rw [h1m]
  have hden_ne : ((100 / 89 : ℝ) * R ^ 2) / R₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hR2_ne) hR₁_ne
  apply mul_right_cancel₀ hden_ne
  rw [div_mul_cancel₀ _ hden_ne]
  ring

/-- **Strict Exterior Cap Margin** (Report 19, line 111):
    For `κ = 89 / 100`, `109 / 10000 < √(1 - κ ^ 2) - κ / 2`. -/
theorem exterior_cap_margin_pos :
    (109 / 10000 : ℝ) < Real.sqrt (1 - (89 / 100 : ℝ) ^ 2) - (89 / 100 : ℝ) / 2 := by
  have hsq_lt : (4559 / 10000 : ℝ) ^ 2 < 1 - (89 / 100 : ℝ) ^ 2 := by norm_num
  have hsqrt_gt : (4559 / 10000 : ℝ) < Real.sqrt (1 - (89 / 100 : ℝ) ^ 2) := by
    refine lt_of_not_ge (fun hle => ?_)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (89 / 100 : ℝ) ^ 2)] at hpow
    linarith
  linarith

/-- Lower bound `235 / 100 ≤ R₁(R)` for all `R ≥ 107 / 100` (Report 19, Theorem 3'). -/
theorem r1_ge_235_div_100 {R : ℝ} (hR : (107 / 100 : ℝ) ≤ R) :
    (235 / 100 : ℝ) ≤ (100 / 89 : ℝ) * R ^ 2 + R := by
  have hsq : (107 / 100 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) hR 2
  linarith

/-- Exact evaluation of the Wave-7 sharpened Lock 3 radius `R₀(δ, η) = 2.525 * 4 ^ (1 / η) / δ`
    at `(δ, η) = (1 / 2, 1 / 2)`: `R₀(1/2, 1/2) = 404 / 5 = 80.8` (Report 19, Table 1). -/
theorem r0_wave7_eval_half_half :
    (2525 / 1000 : ℝ) * (4 : ℝ) ^ (1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 404 / 5 := by
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_two]
  norm_num

/-- **High-`b` 2D ACF Tail Integral Bound** (Report 19, Theorem 2' line 84):
    For `0 < R₁`, `0 < ε`, and `(1 + ε) * R₁ ≤ T`:
      `∫ r in ((1 + ε) * R₁)..T, 1 / r ^ 3 ≤ 1 / (2 * (1 + ε) ^ 2 * R₁ ^ 2)`. -/
theorem high_b_acf_tail_integral_bound {R₁ ε T : ℝ}
    (hR₁ : 0 < R₁) (hε : 0 < ε) (hT : (1 + ε) * R₁ ≤ T) :
    ∫ r in ((1 + ε) * R₁)..T, (1 : ℝ) / r ^ 3 ≤ 1 / (2 * (1 + ε) ^ 2 * R₁ ^ 2) := by
  have hlo_pos : 0 < (1 + ε) * R₁ := mul_pos (by linarith) hR₁
  have hT_pos : 0 < T := lt_of_lt_of_le hlo_pos hT
  have huicc : ∀ r ∈ Set.uIcc ((1 + ε) * R₁) T, 0 < r := by
    intro r hr
    rw [Set.uIcc_of_le hT] at hr
    linarith [hr.1]
  have hderiv : ∀ r ∈ Set.uIcc ((1 + ε) * R₁) T,
      HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2)⁻¹) ((1 : ℝ) / r ^ 3) r := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt (huicc r hr)
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      refine ((hasDerivAt_id' r).pow 2).congr_deriv ?_
      simp
    have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      hpow.inv (pow_ne_zero 2 hr_ne)
    refine (hinv.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_ne
    apply mul_right_cancel₀ hr4_ne
    have h1 : (-(2 * r) / (r ^ 2) ^ 2) * r ^ 4 = -(2 * r) := by
      rw [show (r ^ 2) ^ 2 = r ^ 4 by ring]
      exact div_mul_cancel₀ _ hr4_ne
    have h2 : ((1 : ℝ) / r ^ 3) * r ^ 4 = r := by
      rw [show r ^ 4 = r ^ 3 * r by ring, ← mul_assoc,
        one_div_mul_cancel (pow_ne_zero 3 hr_ne), one_mul]
    linear_combination -(1 / 2 : ℝ) * h1 - h2
  have hcont : ContinuousOn (fun r : ℝ => (1 : ℝ) / r ^ 3) (Set.uIcc ((1 + ε) * R₁) T) :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun r hr => pow_ne_zero 3 (ne_of_gt (huicc r hr)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hT_nn : 0 ≤ (1 / 2 : ℝ) * (T ^ 2)⁻¹ := by positivity
  have heq : (1 / 2 : ℝ) * (((1 + ε) * R₁) ^ 2)⁻¹ = 1 / (2 * (1 + ε) ^ 2 * R₁ ^ 2) := by
    have hden_ne : 2 * (1 + ε) ^ 2 * R₁ ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 2 * (1 + ε) ^ 2 * R₁ ^ 2)
    apply mul_right_cancel₀ hden_ne
    have h1 : (((1 + ε) * R₁) ^ 2)⁻¹ * ((1 + ε) * R₁) ^ 2 = 1 :=
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hlo_pos))
    have h2 : (1 / (2 * (1 + ε) ^ 2 * R₁ ^ 2)) * (2 * (1 + ε) ^ 2 * R₁ ^ 2) = 1 :=
      one_div_mul_cancel hden_ne
    calc (1 / 2 : ℝ) * (((1 + ε) * R₁) ^ 2)⁻¹ * (2 * (1 + ε) ^ 2 * R₁ ^ 2)
        = (((1 + ε) * R₁) ^ 2)⁻¹ * ((1 + ε) * R₁) ^ 2 := by ring
      _ = 1 := h1
      _ = (1 / (2 * (1 + ε) ^ 2 * R₁ ^ 2)) * (2 * (1 + ε) ^ 2 * R₁ ^ 2) := h2.symm
  linarith

/-- Sharpened 4-term FTC rational lower bound `6931 / 10000 < Real.log 2`, giving
    `3862 / 10000 < 2 * Real.log 2 - 1` for the high-`b` 2D ACF constant `m_f^hi`. -/
theorem log_two_gt_6931_div_10000 : (6931 / 10000 : ℝ) < Real.log 2 := by
  let g : ℝ → ℝ := fun t =>
    Real.log (1 + t) - Real.log (1 - t) -
      (2 * t + (2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5 + (2 / 7 : ℝ) * t ^ 7)
  let g' : ℝ → ℝ := fun t => 2 * t ^ 8 / ((1 + t) * (1 - t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 3), HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    have h1p_ne : 1 + t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have h1m_ne : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have hlin1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1p_ne).comp t hlin1
    have hlin2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (Real.hasDerivAt_log h1m_ne).comp t hlin2
    have hp1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
      ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
      refine (((hasDerivAt_id' t).pow 3).const_mul (2 / 3 : ℝ)).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    have hp5 : HasDerivAt (fun s : ℝ => (2 / 5 : ℝ) * s ^ 5) (2 * t ^ 4) t := by
      refine (((hasDerivAt_id' t).pow 5).const_mul (2 / 5 : ℝ)).congr_deriv ?_
      simp only [show ((5 : ℕ) : ℝ) = 5 by norm_num, show (5 : ℕ) - 1 = 4 by norm_num, mul_one]
      ring
    have hp7 : HasDerivAt (fun s : ℝ => (2 / 7 : ℝ) * s ^ 7) (2 * t ^ 6) t := by
      refine (((hasDerivAt_id' t).pow 7).const_mul (2 / 7 : ℝ)).congr_deriv ?_
      simp only [show ((7 : ℕ) : ℝ) = 7 by norm_num, show (7 : ℕ) - 1 = 6 by norm_num, mul_one]
      ring
    refine ((hlog1.sub hlog2).sub (((hp1.add hp3).add hp5).add hp7)).congr_deriv ?_
    have hden_ne : (1 + t) * (1 - t) ≠ 0 := mul_ne_zero h1p_ne h1m_ne
    apply mul_right_cancel₀ hden_ne
    have ha : (1 + t)⁻¹ * ((1 + t) * (1 - t)) = 1 - t := by
      rw [← mul_assoc, inv_mul_cancel₀ h1p_ne, one_mul]
    have hb : (1 - t)⁻¹ * ((1 + t) * (1 - t)) = 1 + t := by
      rw [mul_comm (1 + t) (1 - t), ← mul_assoc, inv_mul_cancel₀ h1m_ne, one_mul]
    have hc : (2 * t ^ 8 / ((1 + t) * (1 - t))) * ((1 + t) * (1 - t)) = 2 * t ^ 8 :=
      div_mul_cancel₀ _ hden_ne
    dsimp only [g']
    linear_combination ha + hb - hc
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) (1 / 3)) := by
    dsimp only [g']
    refine (continuousOn_const.mul (continuousOn_id.pow 8)).div
      ((continuousOn_const.add continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
    change ((1 : ℝ) + t) * (1 - t) ≠ 0
    exact mul_ne_zero (ne_of_gt (by linarith [ht.1])) (ne_of_gt (by linarith [ht.2]))
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 3), g' t :=
    intervalIntegral.integral_nonneg (by norm_num) hnn
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp [Real.log_one]
  have hg13 : g (1 / 3) = Real.log 2 - 53056 / 76545 := by
    dsimp only [g]
    have hlog2 : Real.log (1 + 1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      congr 1
      norm_num
    have hpoly :
        2 * (1 / 3 : ℝ) + (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ 3 +
          (2 / 5 : ℝ) * (1 / 3 : ℝ) ^ 5 + (2 / 7 : ℝ) * (1 / 3 : ℝ) ^ 7 =
          53056 / 76545 := by norm_num
    linarith
  linarith

/-- High-`b` 2D ACF functional `J_hi(R₁)` from Report 19, Theorem 2'(2). -/
noncomputable def jHi (R₁ : ℝ) : ℝ :=
  let a_r : ℝ := 1 / (400 * R₁)
  let b_r : ℝ := 1 / (2 * R₁ * Real.log (1 + R₁))
  (1 / R₁ ^ 2) *
    (2 * Real.pi / ((1 + a_r) * (Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r) *
      (1 + 5 / 1000 : ℝ) ^ 2))

/-- High-`b` 2D ACF mass lower bound `m_f^hi(R₁)` from Report 19, Theorem 2'(2). -/
noncomputable def mfHi (R₁ : ℝ) : ℝ :=
  (9998 / 10000 : ℝ) * ((2 * Real.log 2 - 1) / 4) * jHi R₁

/-- **Dual-Regime High-`b` 2D ACF Quantitative Lower Bounds** (Report 19, Theorem 2'(2)):
    For every `R₁ ≥ 7416` (in particular at `(δ, η) = (0.5, 0.5)` where `R₁ ≈ 7416.35`):
      `(396 / 100) / R₁ ^ 2 < jHi R₁` and `(382 / 1000) / R₁ ^ 2 < mfHi R₁`. -/
theorem high_b_acf_mf_hi_lower_bound {R₁ : ℝ} (hR₁ : 7416 ≤ R₁) :
    (396 / 100 : ℝ) / R₁ ^ 2 < jHi R₁ ∧
    (382 / 1000 : ℝ) / R₁ ^ 2 < mfHi R₁ := by
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁2_pos : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := three_lt_pi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog_gt8 : (8 : ℝ) < Real.log (1 + R₁) := by
    have hlog4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hlog16 : Real.log (16 : ℝ) = Real.log 4 + Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hlog256 : Real.log (256 : ℝ) = Real.log 16 + Real.log 16 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hlog4096 : Real.log (4096 : ℝ) = Real.log 256 + Real.log 16 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) (by linarith : (4096 : ℝ) ≤ 1 + R₁)
    linarith [log_two_gt_693_div_1000]
  have hlog_pos : 0 < Real.log (1 + R₁) := by linarith
  set a_r : ℝ := 1 / (400 * R₁)
  set b_r : ℝ := 1 / (2 * R₁ * Real.log (1 + R₁))
  have ha_pos : 0 < a_r := by dsimp only [a_r]; positivity
  have hb_pos : 0 < b_r := by dsimp only [b_r]; positivity
  have ha_le : a_r ≤ 1 / (400 * 7416 : ℝ) := by
    dsimp only [a_r]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 400 * R₁) (by norm_num : (0 : ℝ) < 400 * 7416)]
    linarith
  have hb_le : b_r ≤ 1 / (16 * 7416 : ℝ) := by
    dsimp only [b_r]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R₁ * Real.log (1 + R₁))
      (by norm_num : (0 : ℝ) < 16 * 7416)]
    have hmul : 16 * 7416 ≤ 2 * R₁ * Real.log (1 + R₁) := by
      have h1 : (14832 : ℝ) ≤ 2 * R₁ := by linarith
      have h2 : (8 : ℝ) ≤ Real.log (1 + R₁) := le_of_lt hlog_gt8
      have h3 := mul_le_mul h1 h2 (by norm_num) (by linarith)
      linarith
    linarith
  have hab_le : a_r * b_r ≤ (1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)) :=
    mul_le_mul ha_le hb_le (le_of_lt hb_pos) (by norm_num)
  have hmid_le :
      Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r ≤
        (Real.pi / 2) * (1 + (4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ)) +
          (4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ)) +
          4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)))) := by
    have h2a : 2 * a_r ≤ (Real.pi / 2) * ((4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ))) := by
      have h1 : 2 * a_r ≤ 2 * (1 / (400 * 7416 : ℝ)) := by linarith
      have h2 : (2 : ℝ) * (1 / (400 * 7416 : ℝ)) ≤
          (Real.pi / 2) * ((4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ))) := by
        have h3 : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ (4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ)))
        linarith
      linarith
    have h2b : 2 * b_r ≤ (Real.pi / 2) * ((4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ))) := by
      have h1 : 2 * b_r ≤ 2 * (1 / (16 * 7416 : ℝ)) := by linarith
      have h2 : (2 : ℝ) * (1 / (16 * 7416 : ℝ)) ≤
          (Real.pi / 2) * ((4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ))) := by
        have h3 : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith
        have h4 := mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ (4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ)))
        linarith
      linarith
    have h2ab : 2 * Real.pi * a_r * b_r ≤
        (Real.pi / 2) * (4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)))) := by
      have h1 := mul_le_mul_of_nonneg_left hab_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hlhs : 2 * Real.pi * (a_r * b_r) = 2 * Real.pi * a_r * b_r := by ring
      have hrhs : 2 * Real.pi * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ))) =
          (Real.pi / 2) * (4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)))) := by ring
      linarith
    have hdist : (Real.pi / 2) * (1 + (4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ)) +
        (4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ)) +
        4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)))) =
        Real.pi / 2 + (Real.pi / 2) * ((4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ))) +
        (Real.pi / 2) * ((4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ))) +
        (Real.pi / 2) * (4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)))) := by ring
    linarith
  set C_fac : ℝ :=
    (1 + 1 / (400 * 7416 : ℝ)) *
      (1 + (4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ)) +
        (4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ)) +
        4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ)))) *
      (1 + 5 / 1000 : ℝ) ^ 2
  have hden_pos :
      0 < (1 + a_r) * (Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r) *
        (1 + 5 / 1000 : ℝ) ^ 2 := by positivity
  have hden_le :
      (1 + a_r) * (Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r) *
        (1 + 5 / 1000 : ℝ) ^ 2 ≤ (Real.pi / 2) * C_fac := by
    have h1 : 1 + a_r ≤ 1 + 1 / (400 * 7416 : ℝ) := by linarith
    have hprod := mul_le_mul h1 hmid_le (by positivity) (by norm_num)
    have hprod2 := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ (1 + 5 / 1000 : ℝ) ^ 2)
    have hrhs : (1 + 1 / (400 * 7416 : ℝ)) *
        ((Real.pi / 2) * (1 + (4 / 3 : ℝ) * (1 / (400 * 7416 : ℝ)) +
          (4 / 3 : ℝ) * (1 / (16 * 7416 : ℝ)) +
          4 * ((1 / (400 * 7416 : ℝ)) * (1 / (16 * 7416 : ℝ))))) *
        (1 + 5 / 1000 : ℝ) ^ 2 = (Real.pi / 2) * C_fac := by
      dsimp only [C_fac]
      ring
    linarith
  have hC_lt : (396 / 100 : ℝ) * C_fac < 4 := by
    dsimp only [C_fac]
    norm_num
  have hquot_gt : (396 / 100 : ℝ) <
      2 * Real.pi / ((1 + a_r) * (Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r) *
        (1 + 5 / 1000 : ℝ) ^ 2) := by
    rw [lt_div_iff₀ hden_pos]
    have hmul1 : (396 / 100 : ℝ) *
        ((1 + a_r) * (Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r) *
          (1 + 5 / 1000 : ℝ) ^ 2) ≤ (396 / 100 : ℝ) * ((Real.pi / 2) * C_fac) :=
      mul_le_mul_of_nonneg_left hden_le (by norm_num)
    have hmul2 : (396 / 100 : ℝ) * ((Real.pi / 2) * C_fac) < (Real.pi / 2) * 4 := by
      have h := mul_lt_mul_of_pos_left hC_lt (by positivity : (0 : ℝ) < Real.pi / 2)
      have hlhs : (Real.pi / 2) * ((396 / 100 : ℝ) * C_fac) =
          (396 / 100 : ℝ) * ((Real.pi / 2) * C_fac) := by ring
      linarith
    linarith
  have hjhi_gt : (396 / 100 : ℝ) / R₁ ^ 2 < jHi R₁ := by
    change (396 / 100 : ℝ) / R₁ ^ 2 <
      (1 / R₁ ^ 2) *
        (2 * Real.pi / ((1 + a_r) * (Real.pi / 2 + 2 * a_r + 2 * b_r + 2 * Real.pi * a_r * b_r) *
          (1 + 5 / 1000 : ℝ) ^ 2))
    have hmul := mul_lt_mul_of_pos_left hquot_gt (div_pos one_pos hR₁2_pos)
    have hlhs : (1 / R₁ ^ 2) * (396 / 100 : ℝ) = (396 / 100 : ℝ) / R₁ ^ 2 := by ring
    linarith
  refine ⟨hjhi_gt, ?_⟩
  unfold mfHi
  have hlog2_fac : (3862 / 40000 : ℝ) < (2 * Real.log 2 - 1) / 4 := by
    linarith [log_two_gt_6931_div_10000]
  have hcoef_gt : (382 / 1000 : ℝ) < (9998 / 10000 : ℝ) * ((2 * Real.log 2 - 1) / 4) * (396 / 100 : ℝ) := by
    have h1 : (9998 / 10000 : ℝ) * (3862 / 40000 : ℝ) * (396 / 100 : ℝ) <
        (9998 / 10000 : ℝ) * ((2 * Real.log 2 - 1) / 4) * (396 / 100 : ℝ) := by
      have := mul_lt_mul_of_pos_left hlog2_fac (by norm_num : (0 : ℝ) < 9998 / 10000)
      have := mul_lt_mul_of_pos_right this (by norm_num : (0 : ℝ) < 396 / 100)
      linarith
    have h2 : (382 / 1000 : ℝ) < (9998 / 10000 : ℝ) * (3862 / 40000 : ℝ) * (396 / 100 : ℝ) := by
      norm_num
    linarith
  have hfac_pos : 0 < (9998 / 10000 : ℝ) * ((2 * Real.log 2 - 1) / 4) := by
    have : 0 < (2 * Real.log 2 - 1) / 4 := by linarith
    positivity
  have hstep1 := mul_lt_mul_of_pos_left hjhi_gt hfac_pos
  have hstep2 := mul_lt_mul_of_pos_right hcoef_gt (div_pos one_pos hR₁2_pos)
  have heq1 : (382 / 1000 : ℝ) * (1 / R₁ ^ 2) = (382 / 1000 : ℝ) / R₁ ^ 2 := by ring
  have heq2 : (9998 / 10000 : ℝ) * ((2 * Real.log 2 - 1) / 4) * (396 / 100 : ℝ) * (1 / R₁ ^ 2) =
      (9998 / 10000 : ℝ) * ((2 * Real.log 2 - 1) / 4) * ((396 / 100 : ℝ) / R₁ ^ 2) := by ring
  linarith

/-! ### Part 4: Decoupled Lock 2 (`V_cut = 0.15`) & Exact `N₀(0.5, 0.5) < 4.4e18` Certificate -/

/-- **1-Line Variance–Modulus Miracle** (Report 19, Theorem 5' Branch 2):
    Retaining `‖a‖ ^ 2 ≥ a.re ^ 2` eliminates the `V < 2(1 - τ)^3` barrier:
    if `0 < p`, `0 ≤ q`, `p + q = 1`, `τ₂ < 1`, `a + b = 1` in `ℂ`, `b.re ≤ τ₂ * q`, and
    `‖a‖ ^ 2 ≤ p ^ 2 * (M ^ 2 - V_S)`, then
      `V_S + 2 * (1 - τ₂) * q / p + (1 - τ₂) ^ 2 * q ^ 2 / p ^ 2 ≤ M ^ 2 - 1`
    and in particular `V_S + 2 * (1 - τ₂) * q / p ≤ M ^ 2 - 1`. -/
theorem variance_modulus_miracle {p q τ₂ M V_S : ℝ} {a b : ℂ}
    (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q = 1) (hτ₂ : τ₂ < 1)
    (hab : a + b = 1) (hbre : b.re ≤ τ₂ * q)
    (ha_bound : ‖a‖ ^ 2 ≤ p ^ 2 * (M ^ 2 - V_S)) :
    V_S + 2 * (1 - τ₂) * q / p + (1 - τ₂) ^ 2 * q ^ 2 / p ^ 2 ≤ M ^ 2 - 1 ∧
    V_S + 2 * (1 - τ₂) * q / p ≤ M ^ 2 - 1 := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp
  have hp2_ne : p ^ 2 ≠ 0 := ne_of_gt hp2_pos
  have hare_eq : a.re = 1 - b.re := by
    have h := congr_arg Complex.re hab
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hare_ge : p + (1 - τ₂) * q ≤ a.re := by linarith
  have hpos_lhs : 0 ≤ p + (1 - τ₂) * q := by
    have : 0 ≤ (1 - τ₂) * q := mul_nonneg (by linarith) hq
    linarith
  have hsq_re : (p + (1 - τ₂) * q) ^ 2 ≤ ‖a‖ ^ 2 := by
    have h1 : (p + (1 - τ₂) * q) ^ 2 ≤ a.re ^ 2 := pow_le_pow_left₀ hpos_lhs hare_ge 2
    have h2 : a.re ^ 2 ≤ ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him : 0 ≤ a.im * a.im := mul_self_nonneg a.im
      linarith [sq a.re]
    linarith
  have hcomb : (p + (1 - τ₂) * q) ^ 2 ≤ p ^ 2 * (M ^ 2 - V_S) := le_trans hsq_re ha_bound
  have hmain : V_S + 2 * (1 - τ₂) * q / p + (1 - τ₂) ^ 2 * q ^ 2 / p ^ 2 ≤ M ^ 2 - 1 := by
    apply le_of_mul_le_mul_right _ hp2_pos
    have h1 : (2 * (1 - τ₂) * q / p) * p ^ 2 = 2 * (1 - τ₂) * q * p := by
      rw [show p ^ 2 = p * p by ring, ← mul_assoc, div_mul_cancel₀ _ hp_ne]
    have h2 : ((1 - τ₂) ^ 2 * q ^ 2 / p ^ 2) * p ^ 2 = (1 - τ₂) ^ 2 * q ^ 2 :=
      div_mul_cancel₀ _ hp2_ne
    have hlhs : (V_S + 2 * (1 - τ₂) * q / p + (1 - τ₂) ^ 2 * q ^ 2 / p ^ 2) * p ^ 2 =
        V_S * p ^ 2 + 2 * (1 - τ₂) * q * p + (1 - τ₂) ^ 2 * q ^ 2 := by
      linear_combination h1 + h2
    have hrhs : (M ^ 2 - 1) * p ^ 2 = p ^ 2 * (M ^ 2 - V_S) + V_S * p ^ 2 - p ^ 2 := by ring
    have hexp : (p + (1 - τ₂) * q) ^ 2 = p ^ 2 + 2 * (1 - τ₂) * q * p + (1 - τ₂) ^ 2 * q ^ 2 := by
      ring
    linarith
  have hsq_nn : 0 ≤ (1 - τ₂) ^ 2 * q ^ 2 / p ^ 2 := by positivity
  exact ⟨hmain, by linarith⟩

/-- Decoupled Lock 2 Chebyshev bound at `V_cut = 3 / 20` and `τ₂ = 3 / 5` (Report 19, Theorem 5'):
    `q ≤ V / (1 - 3 / 5) ^ 2` implies `q ≤ 15 / 16` and `1 / 16 ≤ 1 - q`. -/
theorem decoupled_lock2_chebyshev_p_ge {V q : ℝ}
    (hV : V ≤ 3 / 20) (hq : q ≤ V / (1 - (3 / 5 : ℝ)) ^ 2) :
    q ≤ 15 / 16 ∧ (1 / 16 : ℝ) ≤ 1 - q := by
  have h1 : V / (1 - (3 / 5 : ℝ)) ^ 2 ≤ (3 / 20 : ℝ) / (1 - (3 / 5 : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_right hV (by norm_num)
  have h2 : (3 / 20 : ℝ) / (1 - (3 / 5 : ℝ)) ^ 2 = 15 / 16 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- **Decoupled Lock 2 AM–GM Pointwise Decay Bound at `V ≤ 3 / 20` and `τ₂ = 3 / 5`**
    (Report 19, Theorem 5' Branch 2):
      `‖1 - t * u‖ ^ 2 + (t ^ 2 / M ^ 2) * V ≤ 1 - (1 / 20) * t / M ^ 2`. -/
theorem decoupled_lock2_amgm_decay {t V M : ℝ} {u : ℂ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hV : V ≤ 3 / 20) (hM : 0 < M)
    (hu_re : (3 / 5 : ℝ) / M ^ 2 ≤ u.re) (hu_norm : ‖u‖ = 1 / M) :
    ‖1 - (t : ℂ) * u‖ ^ 2 + (t ^ 2 / M ^ 2) * V ≤ 1 - (1 / 20 : ℝ) * t / M ^ 2 := by
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  have hM2_ne : M ^ 2 ≠ 0 := ne_of_gt hM2_pos
  have hnorm_exp : ‖1 - (t : ℂ) * u‖ ^ 2 = 1 - 2 * t * u.re + t ^ 2 * ‖u‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hu_sq : ‖u‖ ^ 2 = 1 / M ^ 2 := by rw [hu_norm, div_pow, one_pow]
  rw [hnorm_exp, hu_sq]
  apply le_of_mul_le_mul_right _ hM2_pos
  have h1 : (1 / M ^ 2) * M ^ 2 = 1 := one_div_mul_cancel hM2_ne
  have h2 : (t ^ 2 / M ^ 2) * M ^ 2 = t ^ 2 := div_mul_cancel₀ _ hM2_ne
  have h3 : ((1 / 20 : ℝ) * t / M ^ 2) * M ^ 2 = (1 / 20 : ℝ) * t := div_mul_cancel₀ _ hM2_ne
  have hlhs : (1 - 2 * t * u.re + t ^ 2 * (1 / M ^ 2) + (t ^ 2 / M ^ 2) * V) * M ^ 2 =
      M ^ 2 - 2 * t * (u.re * M ^ 2) + t ^ 2 + t ^ 2 * V := by
    linear_combination t ^ 2 * h1 + V * h2
  have hrhs : (1 - (1 / 20 : ℝ) * t / M ^ 2) * M ^ 2 = M ^ 2 - (1 / 20 : ℝ) * t := by
    linear_combination -h3
  have hu_re_mul : (3 / 5 : ℝ) ≤ u.re * M ^ 2 := (div_le_iff₀ hM2_pos).mp hu_re
  have h2t_re : (6 / 5 : ℝ) * t ≤ 2 * t * (u.re * M ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hu_re_mul (by linarith : (0 : ℝ) ≤ 2 * t)
    have heq : 2 * t * (3 / 5 : ℝ) = (6 / 5 : ℝ) * t := by ring
    linarith
  have ht2_le : t ^ 2 ≤ t := by
    calc t ^ 2 = t * t := sq t
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht0
      _ = t := mul_one t
  have ht2V : t ^ 2 * V ≤ (3 / 20 : ℝ) * t := by
    calc t ^ 2 * V ≤ t ^ 2 * (3 / 20 : ℝ) := mul_le_mul_of_nonneg_left hV (sq_nonneg t)
      _ ≤ t * (3 / 20 : ℝ) := mul_le_mul_of_nonneg_right ht2_le (by norm_num)
      _ = (3 / 20 : ℝ) * t := by ring
  linarith

/-- Decoupled Lock 2 Branch 1 `W₂` bound at `V ≤ 3 / 20` (Report 19, line 215):
    `‖1 - z_*‖ ^ 2 ≤ 1 - 1 / (2 * R ^ 2)` and `R ^ 2 * V_raw ≤ 3 / 20` imply
      `‖1 - z_*‖ ^ 2 + V_raw ≤ 1 - 2 * ((7 / 40) / R ^ 2)`. -/
theorem decoupled_lock2_branch1_w2_bound {R V_raw : ℝ} {z_star : ℂ}
    (hR : 0 < R)
    (hz : ‖(1 : ℂ) - z_star‖ ^ 2 ≤ 1 - 1 / (2 * R ^ 2))
    (hV : R ^ 2 * V_raw ≤ 3 / 20) :
    ‖(1 : ℂ) - z_star‖ ^ 2 + V_raw ≤ 1 - 2 * ((7 / 40 : ℝ) / R ^ 2) := by
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  have hV_le : V_raw ≤ (3 / 20 : ℝ) / R ^ 2 := by
    rw [le_div_iff₀ hR2_pos, mul_comm]
    exact hV
  have hid : (1 : ℝ) - 1 / (2 * R ^ 2) + (3 / 20 : ℝ) / R ^ 2 = 1 - 2 * ((7 / 40 : ℝ) / R ^ 2) := by
    apply mul_right_cancel₀ (ne_of_gt hR2_pos)
    have h1 : (1 / (2 * R ^ 2)) * R ^ 2 = 1 / 2 := by
      apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      calc (1 / (2 * R ^ 2)) * R ^ 2 * 2 = (1 / (2 * R ^ 2)) * (2 * R ^ 2) := by ring
        _ = 1 := one_div_mul_cancel (mul_ne_zero (by norm_num) (ne_of_gt hR2_pos))
        _ = (1 / 2) * 2 := by norm_num
    have h2 : ((3 / 20 : ℝ) / R ^ 2) * R ^ 2 = 3 / 20 := div_mul_cancel₀ _ (ne_of_gt hR2_pos)
    have h3 : ((7 / 40 : ℝ) / R ^ 2) * R ^ 2 = 7 / 40 := div_mul_cancel₀ _ (ne_of_gt hR2_pos)
    linear_combination -h1 + h2 + 2 * h3
  linarith

/-- **Unconditional Wave-7 `N₀(0.5, 0.5) < 4.4 × 10^18` Exact Arithmetic Assembly Certificate**
    (Report 19, Table 1 & Theorem 6'):
    For `R₀ = 404 / 5 = 80.8`, `R₁ = (100 / 89) * R₀ ^ 2 + R₀`, `γ₀ = 1 / (73 * R₀ ^ 2 + 106 * R₀ + 1850)`,
    `b_max = (1 / 1000 + log (1 + R₁)) / γ₀`, and `Δ_hi = (97 / 100) * mfHi R₁ / b_max`:
      1. `7416 < R₁ ∧ R₁ < 7417`;
      2. `Real.log (1 + R₁) < 892 / 100`;
      3. `3100 * R₀ ^ 6 + 3400 < 864 * 10 ^ 12` (`N_Lock2 < 8.64 × 10^14`);
      4. `(1003 / 1000) * R₀ ^ 2 / ((96 / 100) * Δ_hi) + 2 < 44 * 10 ^ 17` (`N_Lock1^alg < 4.4 × 10^18`). -/
theorem n0_wave7_half_half_lt_4_4e18 :
    let R₀ : ℝ := 404 / 5
    let R₁ : ℝ := (100 / 89 : ℝ) * R₀ ^ 2 + R₀
    let γ₀ : ℝ := 1 / (73 * R₀ ^ 2 + 106 * R₀ + 1850)
    let b_max : ℝ := (1 / 1000 + Real.log (1 + R₁)) / γ₀
    let Δ_hi : ℝ := (97 / 100 : ℝ) * mfHi R₁ / b_max
    (7416 < R₁ ∧ R₁ < 7417) ∧
    Real.log (1 + R₁) < 892 / 100 ∧
    3100 * R₀ ^ 6 + 3400 < 864 * (10 : ℝ) ^ 12 ∧
    (1003 / 1000 : ℝ) * R₀ ^ 2 / ((96 / 100 : ℝ) * Δ_hi) + 2 < 44 * (10 : ℝ) ^ 17 := by
  dsimp only
  set R₀ : ℝ := 404 / 5
  set R₁ : ℝ := (100 / 89 : ℝ) * R₀ ^ 2 + R₀
  set γ₀ : ℝ := 1 / (73 * R₀ ^ 2 + 106 * R₀ + 1850)
  set b_max : ℝ := (1 / 1000 + Real.log (1 + R₁)) / γ₀
  set Δ_hi : ℝ := (97 / 100 : ℝ) * mfHi R₁ / b_max
  have hR₁_lo : (7416 : ℝ) < R₁ := by dsimp only [R₁, R₀]; norm_num
  have hR₁_hi : R₁ < 7417 := by dsimp only [R₁, R₀]; norm_num
  have hlock2 : 3100 * R₀ ^ 6 + 3400 < 864 * (10 : ℝ) ^ 12 := by dsimp only [R₀]; norm_num
  -- Prove `Real.log (1 + R₁) < 892 / 100` via 3-term Taylor lower bound + 5 squarings.
  have hlog_lt : Real.log (1 + R₁) < 892 / 100 := by
    have hexp1 : (132116 / 100000 : ℝ) < Real.exp (8919 / 32000 : ℝ) := by
      have ht := exp_taylor3_le' (by norm_num : (0 : ℝ) ≤ 8919 / 32000)
      have hnum : (132116 / 100000 : ℝ) <
          1 + (8919 / 32000 : ℝ) + (8919 / 32000 : ℝ) ^ 2 / 2 + (8919 / 32000 : ℝ) ^ 3 / 6 := by
        norm_num
      linarith
    have hexp2 : (174546 / 100000 : ℝ) < Real.exp (2 * (8919 / 32000 : ℝ)) := by
      have hsq : (132116 / 100000 : ℝ) ^ 2 < (Real.exp (8919 / 32000 : ℝ)) ^ 2 := by
        calc (132116 / 100000 : ℝ) ^ 2 = (132116 / 100000 : ℝ) * (132116 / 100000 : ℝ) := sq _
          _ < Real.exp (8919 / 32000 : ℝ) * Real.exp (8919 / 32000 : ℝ) :=
              mul_lt_mul'' hexp1 hexp1 (by norm_num) (by norm_num)
          _ = (Real.exp (8919 / 32000 : ℝ)) ^ 2 := (sq _).symm
      rw [sq (Real.exp _), ← Real.exp_add] at hsq
      have hnum : (174546 / 100000 : ℝ) < (132116 / 100000 : ℝ) ^ 2 := by norm_num
      have harg : (8919 / 32000 : ℝ) + 8919 / 32000 = 2 * (8919 / 32000 : ℝ) := by ring
      rw [harg] at hsq
      linarith
    have hexp4 : (304663 / 100000 : ℝ) < Real.exp (4 * (8919 / 32000 : ℝ)) := by
      have hsq : (174546 / 100000 : ℝ) ^ 2 < (Real.exp (2 * (8919 / 32000 : ℝ))) ^ 2 := by
        calc (174546 / 100000 : ℝ) ^ 2 = (174546 / 100000 : ℝ) * (174546 / 100000 : ℝ) := sq _
          _ < Real.exp (2 * (8919 / 32000 : ℝ)) * Real.exp (2 * (8919 / 32000 : ℝ)) :=
              mul_lt_mul'' hexp2 hexp2 (by norm_num) (by norm_num)
          _ = (Real.exp (2 * (8919 / 32000 : ℝ))) ^ 2 := (sq _).symm
      rw [sq (Real.exp _), ← Real.exp_add] at hsq
      have hnum : (304663 / 100000 : ℝ) < (174546 / 100000 : ℝ) ^ 2 := by norm_num
      have harg : 2 * (8919 / 32000 : ℝ) + 2 * (8919 / 32000 : ℝ) = 4 * (8919 / 32000 : ℝ) := by ring
      rw [harg] at hsq
      linarith
    have hexp8 : (92819 / 10000 : ℝ) < Real.exp (8 * (8919 / 32000 : ℝ)) := by
      have hsq : (304663 / 100000 : ℝ) ^ 2 < (Real.exp (4 * (8919 / 32000 : ℝ))) ^ 2 := by
        calc (304663 / 100000 : ℝ) ^ 2 = (304663 / 100000 : ℝ) * (304663 / 100000 : ℝ) := sq _
          _ < Real.exp (4 * (8919 / 32000 : ℝ)) * Real.exp (4 * (8919 / 32000 : ℝ)) :=
              mul_lt_mul'' hexp4 hexp4 (by norm_num) (by norm_num)
          _ = (Real.exp (4 * (8919 / 32000 : ℝ))) ^ 2 := (sq _).symm
      rw [sq (Real.exp _), ← Real.exp_add] at hsq
      have hnum : (92819 / 10000 : ℝ) < (304663 / 100000 : ℝ) ^ 2 := by norm_num
      have harg : 4 * (8919 / 32000 : ℝ) + 4 * (8919 / 32000 : ℝ) = 8 * (8919 / 32000 : ℝ) := by ring
      rw [harg] at hsq
      linarith
    have hexp16 : (86153 / 1000 : ℝ) < Real.exp (16 * (8919 / 32000 : ℝ)) := by
      have hsq : (92819 / 10000 : ℝ) ^ 2 < (Real.exp (8 * (8919 / 32000 : ℝ))) ^ 2 := by
        calc (92819 / 10000 : ℝ) ^ 2 = (92819 / 10000 : ℝ) * (92819 / 10000 : ℝ) := sq _
          _ < Real.exp (8 * (8919 / 32000 : ℝ)) * Real.exp (8 * (8919 / 32000 : ℝ)) :=
              mul_lt_mul'' hexp8 hexp8 (by norm_num) (by norm_num)
          _ = (Real.exp (8 * (8919 / 32000 : ℝ))) ^ 2 := (sq _).symm
      rw [sq (Real.exp _), ← Real.exp_add] at hsq
      have hnum : (86153 / 1000 : ℝ) < (92819 / 10000 : ℝ) ^ 2 := by norm_num
      have harg : 8 * (8919 / 32000 : ℝ) + 8 * (8919 / 32000 : ℝ) = 16 * (8919 / 32000 : ℝ) := by ring
      rw [harg] at hsq
      linarith
    have hexp32 : (7418 : ℝ) < Real.exp (8919 / 1000 : ℝ) := by
      have hsq : (86153 / 1000 : ℝ) ^ 2 < (Real.exp (16 * (8919 / 32000 : ℝ))) ^ 2 := by
        calc (86153 / 1000 : ℝ) ^ 2 = (86153 / 1000 : ℝ) * (86153 / 1000 : ℝ) := sq _
          _ < Real.exp (16 * (8919 / 32000 : ℝ)) * Real.exp (16 * (8919 / 32000 : ℝ)) :=
              mul_lt_mul'' hexp16 hexp16 (by norm_num) (by norm_num)
          _ = (Real.exp (16 * (8919 / 32000 : ℝ))) ^ 2 := (sq _).symm
      rw [sq (Real.exp _), ← Real.exp_add] at hsq
      have hnum : (7418 : ℝ) < (86153 / 1000 : ℝ) ^ 2 := by norm_num
      have harg : 16 * (8919 / 32000 : ℝ) + 16 * (8919 / 32000 : ℝ) = 8919 / 1000 := by norm_num
      rw [harg] at hsq
      linarith
    have hle_exp : 1 + R₁ ≤ Real.exp (8919 / 1000 : ℝ) := by linarith
    have hlog := Real.log_le_log (by linarith : 0 < 1 + R₁) hle_exp
    rw [Real.log_exp] at hlog
    linarith
  -- Lower bound `mfHi R₁` and `Δ_hi` to close `N_Lock1^alg < 4.4 × 10^18`.
  have hmf_gt : (382 / 1000 : ℝ) / 7417 ^ 2 < mfHi R₁ := by
    have h1 := (high_b_acf_mf_hi_lower_bound (le_of_lt hR₁_lo)).2
    have hsq : R₁ ^ 2 < 7417 ^ 2 := by
      calc R₁ ^ 2 = R₁ * R₁ := sq R₁
        _ < 7417 * 7417 := mul_lt_mul'' hR₁_hi hR₁_hi (by linarith) (by linarith)
        _ = 7417 ^ 2 := (sq 7417).symm
    have h2 : (382 / 1000 : ℝ) / 7417 ^ 2 < (382 / 1000 : ℝ) / R₁ ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7417 ^ 2) (by positivity : 0 < R₁ ^ 2)]
      linarith
    linarith
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀, R₀]; norm_num
  have hlog_pos : 0 < Real.log (1 + R₁) := Real.log_pos (by linarith)
  have hbmax_pos : 0 < b_max := by dsimp only [b_max]; positivity
  have hbmax_lt : b_max < (8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850) := by
    dsimp only [b_max, γ₀]
    rw [div_eq_mul_inv, one_div (73 * R₀ ^ 2 + 106 * R₀ + 1850), inv_inv]
    have hfac_pos : 0 < 73 * R₀ ^ 2 + 106 * R₀ + 1850 := by dsimp only [R₀]; norm_num
    have h1 : 1 / 1000 + Real.log (1 + R₁) < 8921 / 1000 := by linarith
    exact mul_lt_mul_of_pos_right h1 hfac_pos
  have hΔ_pos : 0 < Δ_hi := by
    dsimp only [Δ_hi]
    have hmf_pos : 0 < mfHi R₁ := lt_trans (by norm_num) hmf_gt
    positivity
  have hΔ_gt :
      (97 / 100 : ℝ) * ((382 / 1000 : ℝ) / 7417 ^ 2) /
        ((8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850)) < Δ_hi := by
    dsimp only [Δ_hi]
    have hnum_lt : (97 / 100 : ℝ) * ((382 / 1000 : ℝ) / 7417 ^ 2) < (97 / 100 : ℝ) * mfHi R₁ :=
      mul_lt_mul_of_pos_left hmf_gt (by norm_num)
    have hB_pos : 0 < (8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850) := by
      dsimp only [R₀]; norm_num
    rw [div_lt_div_iff₀ hB_pos hbmax_pos]
    have h1 : (97 / 100 : ℝ) * ((382 / 1000 : ℝ) / 7417 ^ 2) * b_max <
        (97 / 100 : ℝ) * ((382 / 1000 : ℝ) / 7417 ^ 2) *
          ((8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850)) :=
      mul_lt_mul_of_pos_left hbmax_lt (by norm_num)
    have h2 : (97 / 100 : ℝ) * ((382 / 1000 : ℝ) / 7417 ^ 2) *
          ((8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850)) <
        (97 / 100 : ℝ) * mfHi R₁ *
          ((8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850)) :=
      mul_lt_mul_of_pos_right hnum_lt hB_pos
    linarith
  refine ⟨⟨hR₁_lo, hR₁_hi⟩, hlog_lt, hlock2, ?_⟩
  set Δ_lo : ℝ :=
    (97 / 100 : ℝ) * ((382 / 1000 : ℝ) / 7417 ^ 2) /
      ((8921 / 1000 : ℝ) * (73 * R₀ ^ 2 + 106 * R₀ + 1850))
  have hΔlo_pos : 0 < Δ_lo := by dsimp only [Δ_lo, R₀]; norm_num
  have hstep1 :
      (1003 / 1000 : ℝ) * R₀ ^ 2 / ((96 / 100 : ℝ) * Δ_hi) <
        (1003 / 1000 : ℝ) * R₀ ^ 2 / ((96 / 100 : ℝ) * Δ_lo) := by
    rw [div_lt_div_iff₀ (by positivity : 0 < (96 / 100 : ℝ) * Δ_hi)
      (by positivity : 0 < (96 / 100 : ℝ) * Δ_lo)]
    have hR0_num : 0 < (1003 / 1000 : ℝ) * R₀ ^ 2 := by dsimp only [R₀]; norm_num
    have h96 : (96 / 100 : ℝ) * Δ_lo < (96 / 100 : ℝ) * Δ_hi :=
      mul_lt_mul_of_pos_left hΔ_gt (by norm_num)
    exact mul_lt_mul_of_pos_left h96 hR0_num
  have hstep2 :
      (1003 / 1000 : ℝ) * R₀ ^ 2 / ((96 / 100 : ℝ) * Δ_lo) + 2 < 44 * (10 : ℝ) ^ 17 := by
    dsimp only [Δ_lo, R₀]
    norm_num
  linarith

/-! ### Part 5: Report 20 Algebraic Miracles — Lemma W7-B, Half-Plane Cone, & Genus-1 Log Bound -/

/-- Single-step algebraic identity behind Lemma W7-B (Report 20, Section 2.3):
    for any `α₀ α₁ u : ℂ` with `α₀ - α₁ = u`:
      `2 * (α₀ * starRingEnd ℂ u).re = ‖α₀‖ ^ 2 - ‖α₁‖ ^ 2 + ‖u‖ ^ 2`. -/
theorem telescoping_step_identity {α₀ α₁ u : ℂ} (hsub : α₀ - α₁ = u) :
    2 * (α₀ * starRingEnd ℂ u).re = ‖α₀‖ ^ 2 - ‖α₁‖ ^ 2 + ‖u‖ ^ 2 := by
  have hα₁ : α₁ = α₀ - u := by
    linear_combination -hsub
  rw [hα₁]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **Lemma W7-B (Exact Telescoping Identity)** (Report 20, Eq. (5)):
    For any sequences `α w : ℕ → ℂ` and `D : ℝ` (`D ≠ 0`) satisfying
    `∀ k, α k - α (k + 1) = w k / (D : ℂ)`, and every `m : ℕ`:
      `(1 / D) * ∑ k ∈ Finset.range m, (α k * starRingEnd ℂ (w k)).re =
         (1 / 2) * (‖α 0‖ ^ 2 - ‖α m‖ ^ 2) + (1 / (2 * D ^ 2)) * ∑ k ∈ Finset.range m, ‖w k‖ ^ 2`. -/
theorem lemma_w7b_telescoping_identity (α w : ℕ → ℂ) {D : ℝ} (hD : D ≠ 0)
    (hstep : ∀ k : ℕ, α k - α (k + 1) = w k / (D : ℂ)) (m : ℕ) :
    (1 / D) * (∑ k ∈ Finset.range m, (α k * starRingEnd ℂ (w k)).re) =
      (1 / 2 : ℝ) * (‖α 0‖ ^ 2 - ‖α m‖ ^ 2) +
        (1 / (2 * D ^ 2)) * (∑ k ∈ Finset.range m, ‖w k‖ ^ 2) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, ih]
    have hD_c : (D : ℂ) ≠ 0 := by exact_mod_cast hD
    have hscaled : (D : ℂ) * α m - (D : ℂ) * α (m + 1) = w m := by
      calc (D : ℂ) * α m - (D : ℂ) * α (m + 1)
          = (D : ℂ) * (α m - α (m + 1)) := by ring
        _ = (D : ℂ) * (w m / (D : ℂ)) := by rw [hstep m]
        _ = w m := mul_div_cancel₀ _ hD_c
    have h1 := telescoping_step_identity hscaled
    have hre_scaled :
        ((D : ℂ) * α m * starRingEnd ℂ (w m)).re = D * (α m * starRingEnd ℂ (w m)).re := by
      rw [mul_assoc]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnorm_scaled : ∀ z : ℂ, ‖(D : ℂ) * z‖ ^ 2 = D ^ 2 * ‖z‖ ^ 2 := by
      intro z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hre_scaled, hnorm_scaled (α m), hnorm_scaled (α (m + 1))] at h1
    have hD2_ne : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
    have hstep_eq : (1 / D) * (α m * starRingEnd ℂ (w m)).re =
        (1 / 2 : ℝ) * (‖α m‖ ^ 2 - ‖α (m + 1)‖ ^ 2) + (1 / (2 * D ^ 2)) * ‖w m‖ ^ 2 := by
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD2_ne)
      have ha : (1 / D) * (α m * starRingEnd ℂ (w m)).re * (2 * D ^ 2) =
          2 * (D * (α m * starRingEnd ℂ (w m)).re) := by
        have hD_cancel : (1 / D) * D = 1 := one_div_mul_cancel hD
        calc (1 / D) * (α m * starRingEnd ℂ (w m)).re * (2 * D ^ 2)
            = 2 * ((1 / D) * D) * (D * (α m * starRingEnd ℂ (w m)).re) := by ring
          _ = 2 * 1 * (D * (α m * starRingEnd ℂ (w m)).re) := by rw [hD_cancel]
          _ = 2 * (D * (α m * starRingEnd ℂ (w m)).re) := by ring
      have hb : (1 / (2 * D ^ 2)) * ‖w m‖ ^ 2 * (2 * D ^ 2) = ‖w m‖ ^ 2 := by
        have h2D2_cancel : (1 / (2 * D ^ 2)) * (2 * D ^ 2) = 1 :=
          one_div_mul_cancel (mul_ne_zero (by norm_num) hD2_ne)
        calc (1 / (2 * D ^ 2)) * ‖w m‖ ^ 2 * (2 * D ^ 2)
            = ((1 / (2 * D ^ 2)) * (2 * D ^ 2)) * ‖w m‖ ^ 2 := by ring
          _ = 1 * ‖w m‖ ^ 2 := by rw [h2D2_cancel]
          _ = ‖w m‖ ^ 2 := one_mul _
      linear_combination ha - hb + h1
    linarith

/-- **Half-Plane Cone Sum Inequality & 1-Line Flat-Potential Elimination**
    (Report 20, Theorem W7-3(1)):
    If `0 < c₀` and `∀ k : Fin m, c₀ * ‖u k‖ ≤ (u k).re`, then:
      1. `c₀ * (∑ k : Fin m, ‖u k‖) ≤ (∑ k : Fin m, u k).re`;
      2. If `(∑ k : Fin m, u k).re ≤ 0`, then `∀ k : Fin m, u k = 0`. -/
theorem half_plane_cone_sum_ineq {m : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (u : Fin m → ℂ)
    (hcone : ∀ k : Fin m, c₀ * ‖u k‖ ≤ (u k).re) :
    c₀ * (∑ k : Fin m, ‖u k‖) ≤ (∑ k : Fin m, u k).re ∧
    ((∑ k : Fin m, u k).re ≤ 0 → ∀ k : Fin m, u k = 0) := by
  have hsum : c₀ * (∑ k : Fin m, ‖u k‖) ≤ (∑ k : Fin m, u k).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_le_sum (fun k _ => hcone k)
  refine ⟨hsum, ?_⟩
  intro hle k
  have hsum_nn : 0 ≤ ∑ j : Fin m, ‖u j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg (u j))
  have hsum_le0 : ∑ j : Fin m, ‖u j‖ ≤ 0 := by
    refine le_of_not_gt (fun hpos => ?_)
    have hmul : 0 < c₀ * ∑ j : Fin m, ‖u j‖ := mul_pos hc₀ hpos
    linarith
  have hsum_eq0 : ∑ j : Fin m, ‖u j‖ = 0 := le_antisymm hsum_le0 hsum_nn
  have hk0 : ‖u k‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg (u j))).mp hsum_eq0 k (Finset.mem_univ k)
  exact norm_eq_zero.mp hk0

/-- **Universal Genus-1 Log Inequality** (Report 20, Theorem W7-5(2) line 206):
    For every `w : ℂ` with `w ≠ 1`,
      `Real.log ‖1 - w‖ + w.re ≤ (1 / 2) * ‖w‖ ^ 2`. -/
theorem genus1_universal_log_bound {w : ℂ} (hw : w ≠ 1) :
    Real.log ‖(1 : ℂ) - w‖ + w.re ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  have h1w_ne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have h1w_pos : 0 < ‖(1 : ℂ) - w‖ := norm_pos_iff.mpr h1w_ne
  have h1w_sq_pos : 0 < ‖(1 : ℂ) - w‖ ^ 2 := sq_pos_of_pos h1w_pos
  have hlog := log_le_sub_one_of_pos' h1w_sq_pos
  rw [sq, Real.log_mul (ne_of_gt h1w_pos) (ne_of_gt h1w_pos), ← sq] at hlog
  have hnorm_id : ‖(1 : ℂ) - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub]
    ring
  rw [hnorm_id] at hlog
  linarith

end DualSmaleAsymptotic
