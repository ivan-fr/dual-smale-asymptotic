/-
  DualSmaleAsymptotic/ValleyBridgeCore.lean

  Pure-kernel Lean 4.36.0 formalization of the Wave-10 O(R₀^4 log R₀) Exponential Lock
  and O(R₀^5 log R₀) Overall Effective N₀ Breakthrough (Report 28, v1.10):
    1. Exact Valley Bridge Polynomial Factorization & 1-Line Star-Shaped Identity (`Lemma 3D`):
         - `valleyBridgePoly c = (4 * (9 / 8) / 3) * c ^ 3 - c ^ 2 - (9 / 8) * c + 1 / 2`.
         - Exact cubic factorization:
             `valleyBridgePoly c + 1 / 8 = (1 / 8) * (c - 1) * (2 * c - 1) * (6 * c + 5)`.
         - Exact non-positivity `valleyBridgePoly c ≤ -(1 / 8)` on `[1 / 2, 1]`,
           exact endpoint equality at `c = 1 / 2` and `c = 1`, and strict `< -(1 / 8)` on `(1 / 2, 1)`.
         - Exact trigonometric equivalence on the circular arc `|z| = r_turn`:
             `-(1 / 2) * cos (2 * α) - ((9 / 8) / 3) * (-cos (3 * α)) = valleyBridgePoly (cos α)`.
         - Exact 1-line Star-Shaped Identity:
             `cos (2 * α + φ) / (2 * cos α) = cos (α + φ) - cos φ / (2 * cos α)`
           and universal bound `≤ 1 - cos φ / 2` (`cos α > 0, cos φ ≥ 0`).
         - Case-4 two-zone `E₄` absorption constants `g3_end = 13 / 48`, `s_dir = 24 / 13`,
           and `q_br > 95 / 1000` across all four `|Δ|`-bands (`β_max ∈ {6, 5.5, 4.4}`).
    2. 2-Line Cantelli (One-Sided Chebyshev) Angular Concentration & Dual ACF (`Theorem 2'''`):
         - Algebraic Cantelli ratio: `p ≤ V / (V + c ^ 2)` (`V ≥ 0, c > 0`) implies `p / (1 - p) ≤ V / c ^ 2`,
           and its angular form `(1 - θ) / θ ≤ V / c ^ 2`.
         - Exact Dual ACF identity: `(1 + x) * u + 1 / u + x - 2 = (1 - u) ^ 2 / u + x * (1 + u)` (`u ≠ 0`).
         - Antitonicity and strict antitonicity of `u ↦ (1 - u) ^ 2 / u` on `(0, 1]`,
           plus the combined angular lower bound `(1 - u_ub) ^ 2 / u_ub ≤ (1 + x) * u + 1 / u + x - 2`.
         - Exact radial power integral `∫ s in a..b, 2 / s ^ 3 = 1 / a ^ 2 - 1 / b ^ 2` (`0 < a ≤ b`).
    3. 2-Line AM–GM Unimodality for ALL `C > √2` (`Lemma 3B'`):
         - Exact sum-of-squares algebraic identity for the AM–GM unimodality quadratic form.
         - Universal quadratic lower bound for all `cos θ ≥ cos α > λ > 0`:
             `(cos α - λ) * (x ^ 2 + y ^ 2) - (2 * cos α - λ + sin α ^ 2 / λ) * x ^ 2 ≤
               (y ^ 2 - x ^ 2) * cos θ + 2 * x * y * sin θ`.
         - Positivity of `1 - 2 / C ^ 2` for ALL `C > √2`.
         - Concrete Tier-1 (`C = 5 / 2, cos α = 17 / 25, λ = 0.285`) and
           Tier-2 (`C = 9 / 2, cos α = 73 / 81, λ = 0.38`) unimodality dominance certificates.
    4. Zero-Gap Disjoint-Max Case B (`Lemma 3C`):
         - 1-line `A_+` distance bound: `(τ - x) ^ 2 + (y - M) ^ 2 ≤ R ^ 2 - M ^ 2 + τ ^ 2 + 2 * τ * R`.
         - Exact `A_+` identity: `√t + (t / 2) * max 0 (log ((1 - t) / t)) ≤ 1` for ALL `t ∈ (0, 1]`.
         - Disjoint-Max linear bound: `c₁ * a + c₂ * b ≤ max c₁ c₂ * (a + b)` (`a, b ≥ 0`).
         - Subcase B1 contradiction bound `< 0.53 < 0.55 = V_cut` for all `R ≥ 1.24` with
           `γ₀(R) = (26 * R ^ 2 + 115 * R + 620)⁻¹`.
         - Segment-2 `λ`-convexity logarithmic bound `M ^ 2 * (1 / 2) * log (1 + R ^ 2 / (1 + M ^ 2) ^ 2) ≤ R / 2`.
    5. Chebyshev-Free `V_cut = 0.55` Lock 2 (`Theorem 5'''`), `0.98`-Allocation (`Theorem 4'''`),
       & Wave-10 Arithmetic Certificate (`Theorem 6'''`):
         - `0.98`-allocation margin `(1 + Δ) * (1 - 0.992 * Δ) - 0.004 * Δ > 1 + 0.002 * Δ > 1` (`0 < Δ ≤ 1 / 500`),
           plus the 4-error-term general form.
         - Chebyshev-free non-empty set `S`: average `1 > τ₂` guarantees `∃ k, τ₂ < x k`.
         - Lock-2 `V_cut = 0.55` margins (`R_min = √1.55 > 1.24`, `c_tail = 0.11`, Weierstrass bound for `140 R^4 + 60000`).
         - Universal Theorem 3''' coupling margin `< 1.035` and Maria-split `-log (1 - (1 + Δ)/(1.538 R)) ≤ 1 / R`.
         - Zero-hypothesis Wave-10 arithmetic assembly certificates at `(0.50, 0.50)`:
             `R₀ = 32.032`, `N_Lock3 < 7.8e7`, `N_Lock2_w10 < 1.5e8`,
             `N_Lock1_alg_w10 < 3.2e9`, and `N_Lock1_exp_w10 < 7.9e10`.
-/

import DualSmaleAsymptotic.SuperCrusherCore

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Taylor & Logarithm Helpers -/

/-- Elementary logarithm upper bound `Real.log y ≤ y - 1` for `y > 0`. -/
private lemma vb_log_le_sub_one {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := by
  have h := Real.add_one_le_exp (Real.log y)
  rw [Real.exp_log hy] at h
  linarith

/-- Self-contained power rule `Real.log (x ^ k) = (k : ℝ) * Real.log x` for `x > 0`. -/
private lemma vb_log_pow_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log (x ^ k) = (k : ℝ) * Real.log x := by
  induction k with
  | zero => simp [Real.log_one]
  | succ k ih =>
    rw [pow_succ, Real.log_mul (ne_of_gt (pow_pos hx k)) (ne_of_gt hx), ih]
    push_cast
    ring

/-- Degree-3 Taylor lower bound `1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x`
    for `x ≥ 0`, proved via iterated FTC. -/
private lemma vb_exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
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

/-- Degree-4 alternating Taylor upper bound
    `Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24` for `x ≥ 0`,
    proved via iterated FTC. -/
private lemma vb_exp_neg_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h2 : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s))
          (Real.exp (-t) - (1 - t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id' t).neg.exp
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hsq
      exact (hp.sub hexp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp (-t) - (1 - t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp (-t) - (1 - t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp (-t)])
    have h0 : (1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2) - Real.exp (-(0 : ℝ)) = 0 := by
      simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have h3 : ∀ y : ℝ, 0 ≤ y → 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
          ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id' t).neg.exp
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
        simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
        ring
      have hp := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hsq).sub hcu
      exact (hexp.sub hp).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => (1 - t + t ^ 2 / 2) - Real.exp (-t)) := by fun_prop
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, ((1 - t + t ^ 2 / 2) - Real.exp (-t)) :=
      intervalIntegral.integral_nonneg hy (fun t ht => by linarith [h2 t ht.1])
    have h0 : Real.exp (-(0 : ℝ)) - (1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 6) = 0 := by
      simp [Real.exp_zero]
    rw [h0, sub_zero] at hf
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s))
        (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
      simp
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    have hq : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
      refine (((hasDerivAt_id' t).pow 4).div_const 24).congr_deriv ?_
      simp only [show ((4 : ℕ) : ℝ) = 4 by norm_num, show (4 : ℕ) - 1 = 3 by norm_num, mul_one]
      ring
    have hp := ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hsq).sub hcu).add hq
    exact (hp.sub hexp).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) := by
    fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => by linarith [h3 t ht.1])
  have h0 :
      (1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 6 + (0 : ℝ) ^ 4 / 24) -
        Real.exp (-(0 : ℝ)) = 0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

/-! ### Part 1: Exact Valley Bridge Polynomial Factorization & Star-Shaped Identity (`Lemma 3D`) -/

/-- The Universal Valley Bridge cubic polynomial `P(c; 9 / 8)` along the turning arc
    `|z| = (9 / 8) * M₂ / M₃` (Report 28, Lemma 3D Eq. (4.2)). -/
noncomputable def valleyBridgePoly (c : ℝ) : ℝ :=
  (4 * (9 / 8 : ℝ) / 3) * c ^ 3 - c ^ 2 - (9 / 8 : ℝ) * c + 1 / 2

/-- **Exact Valley Bridge Polynomial Factorization** (Report 28, Lemma 3D Eq. (4.2)):
    `valleyBridgePoly c + 1 / 8 = (1 / 8) * (c - 1) * (2 * c - 1) * (6 * c + 5)`. -/
theorem valley_bridge_poly_factorization (c : ℝ) :
    valleyBridgePoly c + 1 / 8 = (1 / 8 : ℝ) * (c - 1) * (2 * c - 1) * (6 * c + 5) := by
  unfold valleyBridgePoly
  ring

/-- **Universal Valley Bridge Non-Positivity on `[1 / 2, 1]`** (Report 28, Lemma 3D Eq. (4.2)):
    For every `c ∈ [1 / 2, 1]`, `valleyBridgePoly c ≤ -(1 / 8)`. -/
theorem valley_bridge_poly_le_neg_one_eighth {c : ℝ} (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 1) :
    valleyBridgePoly c ≤ -(1 / 8 : ℝ) := by
  have hfac := valley_bridge_poly_factorization c
  have h1 : 0 ≤ 1 - c := by linarith
  have h2 : 0 ≤ 2 * c - 1 := by linarith
  have h3 : 0 ≤ 6 * c + 5 := by linarith
  have hprod : 0 ≤ (1 / 8 : ℝ) * (1 - c) * (2 * c - 1) * (6 * c + 5) := by positivity
  have hneg :
      (1 / 8 : ℝ) * (c - 1) * (2 * c - 1) * (6 * c + 5) =
        -((1 / 8 : ℝ) * (1 - c) * (2 * c - 1) * (6 * c + 5)) := by ring
  linarith

/-- **Exact Valley Bridge Endpoints** (Report 28, Lemma 3D Eq. (4.2)):
    `valleyBridgePoly (1 / 2) = -(1 / 8)` and `valleyBridgePoly 1 = -(1 / 8)`. -/
theorem valley_bridge_poly_endpoints :
    valleyBridgePoly (1 / 2) = -(1 / 8 : ℝ) ∧ valleyBridgePoly 1 = -(1 / 8 : ℝ) := by
  unfold valleyBridgePoly
  norm_num

/-- **Strict Valley Bridge Interior Inequality**:
    For every `c ∈ (1 / 2, 1)`, `valleyBridgePoly c < -(1 / 8)` strictly. -/
theorem valley_bridge_poly_strict_interior {c : ℝ} (hc1 : 1 / 2 < c) (hc2 : c < 1) :
    valleyBridgePoly c < -(1 / 8 : ℝ) := by
  have hfac := valley_bridge_poly_factorization c
  have h1 : 0 < 1 - c := by linarith
  have h2 : 0 < 2 * c - 1 := by linarith
  have h3 : 0 < 6 * c + 5 := by linarith
  have hprod : 0 < (1 / 8 : ℝ) * (1 - c) * (2 * c - 1) * (6 * c + 5) := by positivity
  have hneg :
      (1 / 8 : ℝ) * (c - 1) * (2 * c - 1) * (6 * c + 5) =
        -((1 / 8 : ℝ) * (1 - c) * (2 * c - 1) * (6 * c + 5)) := by ring
  linarith

/-- **Trigonometric Equivalence of the Valley Bridge Polynomial** (Report 28, Lemma 3D Eq. (4.2)):
    Along the circular arc `θ = θ₂ + α` at worst-case `|Δ| = π / 3`:
      `-(1 / 2) * cos (2 * α) - ((9 / 8) / 3) * (-cos (3 * α)) = valleyBridgePoly (cos α)`. -/
theorem valley_bridge_poly_trig_form (α : ℝ) :
    -(1 / 2 : ℝ) * Real.cos (2 * α) - ((9 / 8 : ℝ) / 3) * (-Real.cos (3 * α)) =
      valleyBridgePoly (Real.cos α) := by
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hcos2 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := by
    rw [show 2 * α = α + α by ring, Real.cos_add]
    linear_combination -htrig
  have hsin2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := by
    rw [show 2 * α = α + α by ring, Real.sin_add]
    ring
  have hcos3 : Real.cos (3 * α) = 4 * Real.cos α ^ 3 - 3 * Real.cos α := by
    rw [show 3 * α = 2 * α + α by ring, Real.cos_add, hcos2, hsin2]
    linear_combination -2 * Real.cos α * htrig
  rw [hcos2, hcos3]
  unfold valleyBridgePoly
  ring

/-- **1-Line Star-Shaped Trigonometric Identity** (Report 28, Section 4 Remark / Suite 4b):
    Whenever `Real.cos α ≠ 0`,
      `Real.cos (2 * α + φ) / (2 * Real.cos α) = Real.cos (α + φ) - Real.cos φ / (2 * Real.cos α)`. -/
theorem star_shaped_trig_identity {α φ : ℝ} (hcosα : Real.cos α ≠ 0) :
    Real.cos (2 * α + φ) / (2 * Real.cos α) =
      Real.cos (α + φ) - Real.cos φ / (2 * Real.cos α) := by
  have hden_ne : 2 * Real.cos α ≠ 0 := mul_ne_zero (by norm_num) hcosα
  have h1 : Real.cos (2 * α + φ) =
      Real.cos (α + φ) * Real.cos α - Real.sin (α + φ) * Real.sin α := by
    rw [show 2 * α + φ = (α + φ) + α by ring, Real.cos_add]
  have h2 : Real.cos φ =
      Real.cos (α + φ) * Real.cos α + Real.sin (α + φ) * Real.sin α := by
    calc Real.cos φ
        = Real.cos ((α + φ) + (-α)) := congrArg Real.cos (by ring)
      _ = Real.cos (α + φ) * Real.cos (-α) - Real.sin (α + φ) * Real.sin (-α) := Real.cos_add _ _
      _ = Real.cos (α + φ) * Real.cos α + Real.sin (α + φ) * Real.sin α := by
          rw [Real.cos_neg, Real.sin_neg]; ring
  apply mul_right_cancel₀ hden_ne
  have hc1 : (Real.cos (2 * α + φ) / (2 * Real.cos α)) * (2 * Real.cos α) =
      Real.cos (2 * α + φ) := div_mul_cancel₀ _ hden_ne
  have hc2 : (Real.cos φ / (2 * Real.cos α)) * (2 * Real.cos α) = Real.cos φ :=
    div_mul_cancel₀ _ hden_ne
  linear_combination hc1 + hc2 + h1 + h2

/-- **1-Line Star-Shaped Upper Bound** (Report 28, Section 4 Remark / Suite 4b):
    For `0 < Real.cos α` and `0 ≤ Real.cos φ`,
      `Real.cos (2 * α + φ) / (2 * Real.cos α) ≤ 1 - Real.cos φ / 2`. -/
theorem star_shaped_trig_upper_bound {α φ : ℝ}
    (hcosα : 0 < Real.cos α) (hcosφ : 0 ≤ Real.cos φ) :
    Real.cos (2 * α + φ) / (2 * Real.cos α) ≤ 1 - Real.cos φ / 2 := by
  rw [star_shaped_trig_identity (ne_of_gt hcosα)]
  have hcos_le1 : Real.cos (α + φ) ≤ 1 := Real.cos_le_one (α + φ)
  have hcosα_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hdiv_ge : Real.cos φ / 2 ≤ Real.cos φ / (2 * Real.cos α) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < 2 * Real.cos α)]
    have h2le : 2 * Real.cos α ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_left h2le hcosφ
  linarith

/-- **Case-4 Two-Zone `E₄` Absorption Constants** (Report 28, Lemma 3D Case 4 / Suite 4c):
    With `u_turn = 9 / 8`, `ξ₄ = 1 / 5`, `s_br = 27 / 20`, `g3_end = 1 / 3 - ξ₄ / (4 * (1 - ξ₄))`:
      1. `g3_end = 13 / 48` and `s_dir = (1 / 2) / g3_end = 24 / 13`;
      2. For all three band caps `β_max ∈ {6, 11 / 2, 22 / 5}`, the 3-segment bridge margin
         `q_br = min (1 / 8 - ε4_arc * u_turn) (min (g3_s * u_turn - 1 / 4) ((g3_end * s_br ^ 2 - (1 / 4) * s_br) / u_turn))`
         strictly exceeds `95 / 1000`. -/
theorem valley_bridge_case4_two_zone_params :
    let u_turn : ℝ := 9 / 8
    let ξ₄ : ℝ := 1 / 5
    let g3_end : ℝ := 1 / 3 - ξ₄ / (4 * (1 - ξ₄))
    let s_br : ℝ := 27 / 20
    let q_of : ℝ → ℝ := fun b =>
      let eps4_a := (u_turn / b ^ 2) / (4 * (1 - u_turn / b))
      let eps4_s := (s_br / b ^ 2) / (4 * (1 - s_br / b))
      min (1 / 8 - eps4_a * u_turn)
        (min ((1 / 3 - eps4_s) * u_turn - 1 / 4)
          ((g3_end * s_br ^ 2 - (1 / 4) * s_br) / u_turn))
    g3_end = 13 / 48 ∧
    (1 / 2 : ℝ) / g3_end = 24 / 13 ∧
    (95 / 1000 : ℝ) < q_of 6 ∧
    (95 / 1000 : ℝ) < q_of (11 / 2) ∧
    (95 / 1000 : ℝ) < q_of (22 / 5) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min (by norm_num) (by norm_num))
  · exact lt_min (by norm_num) (lt_min (by norm_num) (by norm_num))
  · exact lt_min (by norm_num) (lt_min (by norm_num) (by norm_num))

/-! ### Part 2: 2-Line Cantelli Angular Concentration & Dual ACF (`Theorem 2'''`) -/

/-- **Algebraic Cantelli (One-Sided Chebyshev) Ratio Bound** (Report 28, Theorem 2''' Eq. (2.2)):
    If `0 ≤ V`, `0 < c`, and `p ≤ V / (V + c ^ 2)`, then `p / (1 - p) ≤ V / c ^ 2`. -/
theorem cantelli_ratio_bound {p V c : ℝ}
    (hV : 0 ≤ V) (hc : 0 < c) (hp : p ≤ V / (V + c ^ 2)) :
    p / (1 - p) ≤ V / c ^ 2 := by
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hden_pos : 0 < V + c ^ 2 := by linarith
  have hmul : p * (V + c ^ 2) ≤ V := (le_div_iff₀ hden_pos).mp hp
  have hlt1 : V / (V + c ^ 2) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  rw [div_le_div_iff₀ h1mp_pos hc2_pos]
  linarith

/-- **Angular Cantelli Concentration Bound** (Report 28, Theorem 2''' Eq. (2.2)):
    For `0 < θ`, `0 ≤ V`, `0 < c`, and `1 - θ ≤ V / (V + c ^ 2)`:
      `(1 - θ) / θ ≤ V / c ^ 2`. -/
theorem cantelli_one_minus_theta_bound {θ V c : ℝ}
    (hV : 0 ≤ V) (hc : 0 < c) (hprob : 1 - θ ≤ V / (V + c ^ 2)) :
    (1 - θ) / θ ≤ V / c ^ 2 := by
  have h := cantelli_ratio_bound hV hc hprob
  have hsub : 1 - (1 - θ) = θ := by ring
  rwa [hsub] at h

/-- **Exact Dual 2D ACF Algebraic Identity** (Report 28, Theorem 2''' Eq. (2.3)):
    For every `u ≠ 0` and `x : ℝ`,
      `(1 + x) * u + 1 / u + x - 2 = (1 - u) ^ 2 / u + x * (1 + u)`. -/
theorem dual_acf_exact_identity {u : ℝ} (hu : u ≠ 0) (x : ℝ) :
    (1 + x) * u + 1 / u + x - 2 = (1 - u) ^ 2 / u + x * (1 + u) := by
  apply mul_right_cancel₀ hu
  have h1 : (1 / u) * u = 1 := one_div_mul_cancel hu
  have h2 : ((1 - u) ^ 2 / u) * u = (1 - u) ^ 2 := div_mul_cancel₀ _ hu
  linear_combination h1 - h2

/-- **Antitonicity of `u ↦ (1 - u) ^ 2 / u` on `(0, 1]`** (Report 28, Theorem 2''' Step 3):
    For `0 < u ≤ v ≤ 1`, `(1 - v) ^ 2 / v ≤ (1 - u) ^ 2 / u`. -/
theorem dual_acf_angular_term_antitone {u v : ℝ}
    (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    (1 - v) ^ 2 / v ≤ (1 - u) ^ 2 / u := by
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  rw [div_le_div_iff₀ hv0 hu0]
  have huv_le1 : u * v ≤ 1 := by
    calc u * v ≤ v * v := mul_le_mul_of_nonneg_right huv (le_of_lt hv0)
      _ ≤ 1 * 1 := mul_le_mul hv1 hv1 (le_of_lt hv0) zero_le_one
      _ = 1 := one_mul 1
  have hprod : 0 ≤ (v - u) * (1 - u * v) := mul_nonneg (by linarith) (by linarith)
  have hid : (1 - u) ^ 2 * v - (1 - v) ^ 2 * u = (v - u) * (1 - u * v) := by ring
  linarith

/-- **Strict Antitonicity of `u ↦ (1 - u) ^ 2 / u` on `(0, 1]`** (Report 28, Theorem 2''' Step 3):
    For `0 < u < v ≤ 1`, `(1 - v) ^ 2 / v < (1 - u) ^ 2 / u`. -/
theorem dual_acf_angular_term_strictAnti {u v : ℝ}
    (hu0 : 0 < u) (huv : u < v) (hv1 : v ≤ 1) :
    (1 - v) ^ 2 / v < (1 - u) ^ 2 / u := by
  have hv0 : 0 < v := lt_trans hu0 huv
  rw [div_lt_div_iff₀ hv0 hu0]
  have huv_lt1 : u * v < 1 := by
    have h1 : u * v < v * v := mul_lt_mul_of_pos_right huv hv0
    have h2 : v * v ≤ 1 * 1 := mul_le_mul hv1 hv1 (le_of_lt hv0) zero_le_one
    linarith
  have hprod : 0 < (v - u) * (1 - u * v) := mul_pos (by linarith) (by linarith)
  have hid : (1 - u) ^ 2 * v - (1 - v) ^ 2 * u = (v - u) * (1 - u * v) := by ring
  linarith

/-- **Combined Pure-Angular Dual ACF Lower Bound** (Report 28, Theorem 2''' Step 3):
    For `0 < u ≤ u_ub ≤ 1` and `0 ≤ x`:
      `(1 - u_ub) ^ 2 / u_ub ≤ (1 + x) * u + 1 / u + x - 2`. -/
theorem dual_acf_combined_lower_bound {u u_ub x : ℝ}
    (hu0 : 0 < u) (hu_le : u ≤ u_ub) (hub1 : u_ub ≤ 1) (hx : 0 ≤ x) :
    (1 - u_ub) ^ 2 / u_ub ≤ (1 + x) * u + 1 / u + x - 2 := by
  rw [dual_acf_exact_identity (ne_of_gt hu0) x]
  have hant := dual_acf_angular_term_antitone hu0 hu_le hub1
  have hxu : 0 ≤ x * (1 + u) := mul_nonneg hx (by linarith)
  linarith

/-- **Exact Radial Power Integral** (Report 28, Theorem 2''' Step 3):
    For `0 < a ≤ b`, `∫ s in a..b, (2 : ℝ) / s ^ 3 = 1 / a ^ 2 - 1 / b ^ 2`. -/
theorem radial_power_integral_exact {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, (2 : ℝ) / s ^ 3 = 1 / a ^ 2 - 1 / b ^ 2 := by
  let F : ℝ → ℝ := fun s => -(s ^ 2)⁻¹
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F ((2 : ℝ) / s ^ 3) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      refine ((hasDerivAt_id' s).pow 2).congr_deriv ?_
      simp
    have hinv := (hsq.inv hs2_ne).neg
    refine hinv.congr_deriv ?_
    have hs4_ne : s ^ 4 ≠ 0 := pow_ne_zero 4 hs_ne
    apply mul_right_cancel₀ hs4_ne
    have h1 : (-(2 * s) / (s ^ 2) ^ 2) * s ^ 4 = -(2 * s) := by
      have heq : (s ^ 2) ^ 2 = s ^ 4 := by ring
      rw [heq]
      exact div_mul_cancel₀ _ hs4_ne
    have h2 : ((2 : ℝ) / s ^ 3) * s ^ 4 = 2 * s := by
      have hs3_ne : s ^ 3 ≠ 0 := pow_ne_zero 3 hs_ne
      calc ((2 : ℝ) / s ^ 3) * s ^ 4 = (((2 : ℝ) / s ^ 3) * s ^ 3) * s := by ring
        _ = 2 * s := by rw [div_mul_cancel₀ _ hs3_ne]
    linear_combination -h1 - h2
  have hcont : ContinuousOn (fun s : ℝ => (2 : ℝ) / s ^ 3) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_id.pow 3) ?_
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ha hs.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [one_div (a ^ 2), one_div (b ^ 2)]
  ring

/-! ### Part 3: 2-Line AM–GM Unimodality for ALL `C > √2` (`Lemma 3B'`) -/

/-- **Exact Sum-of-Squares Identity for the AM–GM Unimodality Quadratic Form**
    (Report 28, Lemma 3B' Eq. (3.1)):
    Setting `A = cos θ - cos α + λ`, for every `x y θ α : ℝ` and `λ ≠ 0`:
      `A * (((y ^ 2 - x ^ 2) * cos θ + 2 * x * y * sin θ) -
            ((cos α - λ) * (x ^ 2 + y ^ 2) - (2 * cos α - λ + sin α ^ 2 / λ) * x ^ 2)) =
        (A * y + sin θ * x) ^ 2 + (cos θ - cos α) * (2 * cos α - λ + sin α ^ 2 / λ) * x ^ 2`. -/
theorem amgm_unimodality_exact_identity (x y θ α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (Real.cos θ - Real.cos α + lam) *
      (((y ^ 2 - x ^ 2) * Real.cos θ + 2 * x * y * Real.sin θ) -
        ((Real.cos α - lam) * (x ^ 2 + y ^ 2) -
          (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2)) =
      ((Real.cos θ - Real.cos α + lam) * y + Real.sin θ * x) ^ 2 +
        (Real.cos θ - Real.cos α) *
          (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2 := by
  have htrig_θ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have htrig_α : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hdiv : (Real.sin α ^ 2 / lam) * lam = Real.sin α ^ 2 := div_mul_cancel₀ _ hlam
  linear_combination x ^ 2 * (hdiv - htrig_θ + htrig_α)

/-- **2-Line AM–GM Unimodality Quadratic Lower Bound** (Report 28, Lemma 3B' Eq. (3.1)):
    Whenever `0 < λ < cos α ≤ cos θ` (automatically encompassing `|sin θ| ≤ sin α`),
      `(cos α - λ) * (x ^ 2 + y ^ 2) - (2 * cos α - λ + sin α ^ 2 / λ) * x ^ 2 ≤
        (y ^ 2 - x ^ 2) * cos θ + 2 * x * y * sin θ`. -/
theorem amgm_unimodality_quadratic_bound {x y θ α lam : ℝ}
    (hlam : 0 < lam) (hcosα : lam < Real.cos α) (hcos : Real.cos α ≤ Real.cos θ) :
    (Real.cos α - lam) * (x ^ 2 + y ^ 2) -
        (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2 ≤
      (y ^ 2 - x ^ 2) * Real.cos θ + 2 * x * y * Real.sin θ := by
  have hA_pos : 0 < Real.cos θ - Real.cos α + lam := by linarith
  have hid := amgm_unimodality_exact_identity x y θ α (ne_of_gt hlam)
  have hcoef_pos : 0 ≤ 2 * Real.cos α - lam + Real.sin α ^ 2 / lam := by
    have h1 : 0 ≤ Real.sin α ^ 2 / lam := div_nonneg (sq_nonneg _) (le_of_lt hlam)
    linarith
  have hrhs_nn :
      0 ≤ ((Real.cos θ - Real.cos α + lam) * y + Real.sin θ * x) ^ 2 +
        (Real.cos θ - Real.cos α) * (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2 := by
    have ht1 : 0 ≤ ((Real.cos θ - Real.cos α + lam) * y + Real.sin θ * x) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ (Real.cos θ - Real.cos α) *
        (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2 := by
      have h1 : 0 ≤ Real.cos θ - Real.cos α := by linarith
      exact mul_nonneg (mul_nonneg h1 hcoef_pos) (sq_nonneg x)
    linarith
  have hprod_nn :
      0 ≤ (Real.cos θ - Real.cos α + lam) *
        (((y ^ 2 - x ^ 2) * Real.cos θ + 2 * x * y * Real.sin θ) -
          ((Real.cos α - lam) * (x ^ 2 + y ^ 2) -
            (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2)) := by
    linarith
  have hdiff_nn :
      0 ≤ ((y ^ 2 - x ^ 2) * Real.cos θ + 2 * x * y * Real.sin θ) -
        ((Real.cos α - lam) * (x ^ 2 + y ^ 2) -
          (2 * Real.cos α - lam + Real.sin α ^ 2 / lam) * x ^ 2) :=
    nonneg_of_mul_nonneg_right hprod_nn hA_pos
  linarith

/-- **AM–GM Positivity Threshold for ALL `C > √2`** (Report 28, Lemma 3B'):
    For every `C > Real.sqrt 2`, `0 < 1 - 2 / C ^ 2`. -/
theorem amgm_unimodality_all_C_gt_sqrt_two {C : ℝ} (hC : Real.sqrt 2 < C) :
    0 < 1 - 2 / C ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hC_pos : 0 < C := lt_trans hsqrt_pos hC
  have hsq : 2 < C ^ 2 := by
    have hpow : Real.sqrt 2 ^ 2 < C ^ 2 := by
      calc Real.sqrt 2 ^ 2 = Real.sqrt 2 * Real.sqrt 2 := sq _
        _ < C * C := mul_lt_mul'' hC hC (le_of_lt hsqrt_pos) (le_of_lt hsqrt_pos)
        _ = C ^ 2 := (sq C).symm
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  have hdiv : 2 / C ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hC_pos)]
    exact hsq
  linarith

/-- **Concrete Tier-1 & Tier-2 Unimodality Positivity & Dominance** (Report 28, Lemma 3B' / Suite 3b):
    1. Tier 1 (`C₁ = 5 / 2, λ₁ = 285 / 1000`): `cos α₁ = 17 / 25 > λ₁`, `sin² α₁ = 336 / 625`,
       and at `R₁ ≥ 80.5`, `M₂ₓ ≤ 3 / 2`, `Γ₀ ≤ 3 / 100`, the unimodality LHS strictly exceeds RHS;
    2. Tier 2 (`C₂ = 9 / 2, λ₂ = 38 / 100`): `cos α₂ = 73 / 81 > λ₂`, `sin² α₂ = 1232 / 6561`,
       and for ALL `R ≥ 1.24` (`R₁ = 9 / 2 * R + 24`, `M₂ₓ ≤ 1 + (2 / 10) * R`, `Γ₀ ≤ 1 / 10`),
       the Tier-2 unimodality LHS strictly exceeds RHS! -/
theorem amgm_tier1_tier2_dominance :
    let cos1 : ℝ := 1 - 2 / (5 / 2 : ℝ) ^ 2
    let sin2_1 : ℝ := 1 - cos1 ^ 2
    let lam1 : ℝ := 285 / 1000
    let invp1 : ℝ := 1 / (1 + 2 / 5 : ℝ) ^ 2
    let invm1 : ℝ := 1 / (1 - 2 / 5 : ℝ) ^ 2
    let cos2 : ℝ := 1 - 2 / (9 / 2 : ℝ) ^ 2
    let sin2_2 : ℝ := 1 - cos2 ^ 2
    let lam2 : ℝ := 38 / 100
    let invp2 : ℝ := 1 / (1 + 2 / 9 : ℝ) ^ 2
    let invm2 : ℝ := 1 / (1 - 2 / 9 : ℝ) ^ 2
    (cos1 = 17 / 25 ∧ 0 < cos1 - lam1 ∧
      (2 * cos1 - lam1 + sin2_1 / lam1) * invm1 * (3 / 2 : ℝ) <
        (805 / 10 : ℝ) * (cos1 - lam1) * (invp1 - invm1 * (3 / 100 : ℝ))) ∧
    (cos2 = 73 / 81 ∧ 0 < cos2 - lam2 ∧
      ∀ R : ℝ, (124 / 100 : ℝ) ≤ R →
        (2 * cos2 - lam2 + sin2_2 / lam2) * invm2 * (1 + (2 / 10 : ℝ) * R) <
          ((9 / 2 : ℝ) * R + 24) * (cos2 - lam2) * (invp2 - invm2 * (1 / 10 : ℝ))) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  intro R hR
  have hA :
      (2 * (1 - 2 / (9 / 2 : ℝ) ^ 2) - 38 / 100 +
          (1 - (1 - 2 / (9 / 2 : ℝ) ^ 2) ^ 2) / (38 / 100 : ℝ)) *
        (1 / (1 - 2 / 9 : ℝ) ^ 2) =
      (1706597 / 538650 : ℝ) := by norm_num
  have hB :
      (1 - 2 / (9 / 2 : ℝ) ^ 2 - 38 / 100) *
        (1 / (1 + 2 / 9 : ℝ) ^ 2 - 1 / (1 - 2 / 9 : ℝ) ^ 2 * (1 / 10 : ℝ)) =
      (778959 / 2964500 : ℝ) := by norm_num
  rw [mul_assoc ((9 / 2 : ℝ) * R + 24), hA, hB]
  linarith

/-! ### Part 4: Zero-Gap Disjoint-Max Case B (`Lemma 3C`) -/

/-- **1-Line `A_+` Distance Bound** (Report 28, Lemma 3C Subcase B2):
    If `0 < M < y`, `|x| ≤ R`, `x ^ 2 + y ^ 2 ≤ R ^ 2`, and `0 ≤ τ`, then
      `(τ - x) ^ 2 + (y - M) ^ 2 ≤ R ^ 2 - M ^ 2 + τ ^ 2 + 2 * τ * R`. -/
theorem caseB_aplus_distance_bound {x y M R τ : ℝ}
    (hM : 0 < M) (hy : M < y) (hx : |x| ≤ R) (hxy : x ^ 2 + y ^ 2 ≤ R ^ 2) (hτ : 0 ≤ τ) :
    (τ - x) ^ 2 + (y - M) ^ 2 ≤ R ^ 2 - M ^ 2 + τ ^ 2 + 2 * τ * R := by
  have hy_sub : (y - M) ^ 2 ≤ y ^ 2 - M ^ 2 := by
    have hpos : 0 < 2 * M * (y - M) := mul_pos (by linarith) (by linarith)
    have hid : y ^ 2 - M ^ 2 - (y - M) ^ 2 = 2 * M * (y - M) := by ring
    linarith
  have hx_neg : -x ≤ R := by linarith [(abs_le.mp hx).1]
  have hτx : -2 * τ * x ≤ 2 * τ * R := by
    have h := mul_le_mul_of_nonneg_left hx_neg (by linarith : 0 ≤ 2 * τ)
    linarith
  have hexp : (τ - x) ^ 2 = τ ^ 2 - 2 * τ * x + x ^ 2 := by ring
  linarith

/-- **Exact `A_+` Logarithmic Identity** (Report 28, Lemma 3C Eq. (3.2)):
    For every `t ∈ (0, 1]`,
      `Real.sqrt t + (t / 2) * max 0 (Real.log ((1 - t) / t)) ≤ 1`.
    Proved in 5 elementary lines via `log((1 - t) / t) = 2 * log(√(1 - t) / √t) ≤ 2 * (√(1 - t) / √t - 1)`. -/
theorem caseB_aplus_exact_log_identity {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.sqrt t + (t / 2) * max 0 (Real.log ((1 - t) / t)) ≤ 1 := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ t
  · have hratio_le1 : (1 - t) / t ≤ 1 := by
      rw [div_le_one ht0]
      linarith
    have hlog_le0 : Real.log ((1 - t) / t) ≤ 0 := by
      by_cases h1 : t = 1
      · rw [h1]
        simp [Real.log_zero]
      · have hpos : 0 < (1 - t) / t := div_pos (by linarith [lt_of_le_of_ne ht1 h1]) ht0
        have hle := Real.log_le_log hpos hratio_le1
        rwa [Real.log_one] at hle
    rw [max_eq_left hlog_le0, mul_zero, add_zero]
    calc Real.sqrt t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ht1
      _ = 1 := Real.sqrt_one
  · have ht_lt1 : t < 1 := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq1mt_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt_pos
    set u : ℝ := Real.sqrt (1 - t) / Real.sqrt t
    have hu_pos : 0 < u := div_pos hsq1mt_pos hsqt_pos
    have hu_sq : u * u = (1 - t) / t := by
      dsimp only [u]
      have h1 : Real.sqrt (1 - t) / Real.sqrt t * (Real.sqrt (1 - t) / Real.sqrt t) =
          (Real.sqrt (1 - t) * Real.sqrt (1 - t)) / (Real.sqrt t * Real.sqrt t) := by ring
      rw [h1, Real.mul_self_sqrt (le_of_lt h1mt_pos), Real.mul_self_sqrt (le_of_lt ht0)]
    have hlog_eq : Real.log ((1 - t) / t) = 2 * Real.log u := by
      rw [← hu_sq, Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hu_pos)]
      ring
    have hlog_ub : Real.log u ≤ u - 1 := vb_log_le_sub_one hu_pos
    have htu_eq : t * u = Real.sqrt t * Real.sqrt (1 - t) := by
      dsimp only [u]
      have ht_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt (le_of_lt ht0)).symm
      have hdiv_cancel : Real.sqrt t * (Real.sqrt (1 - t) / Real.sqrt t) = Real.sqrt (1 - t) := by
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hsqt_pos)]
      calc t * (Real.sqrt (1 - t) / Real.sqrt t)
          = Real.sqrt t * (Real.sqrt t * (Real.sqrt (1 - t) / Real.sqrt t)) := by
              rw [← mul_assoc, ← ht_eq]
        _ = Real.sqrt t * Real.sqrt (1 - t) := by rw [hdiv_cancel]
    have hsq1mt_le1 : Real.sqrt (1 - t) ≤ 1 := by
      calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    have hprod_le : Real.sqrt t * Real.sqrt (1 - t) ≤ Real.sqrt t := by
      calc Real.sqrt t * Real.sqrt (1 - t) ≤ Real.sqrt t * 1 :=
            mul_le_mul_of_nonneg_left hsq1mt_le1 (le_of_lt hsqt_pos)
        _ = Real.sqrt t := mul_one _
    have hterm_le : (t / 2) * Real.log ((1 - t) / t) ≤ Real.sqrt t - t := by
      rw [hlog_eq]
      have h1 : (t / 2) * (2 * Real.log u) = t * Real.log u := by ring
      rw [h1]
      have h2 : t * Real.log u ≤ t * (u - 1) := mul_le_mul_of_nonneg_left hlog_ub (le_of_lt ht0)
      linarith
    have hmax_le : max 0 (Real.log ((1 - t) / t)) = Real.log ((1 - t) / t) := by
      have hgt1 : (1 : ℝ) ≤ (1 - t) / t := by
        rw [le_div_iff₀ ht0]
        linarith
      have hlog_nn : 0 ≤ Real.log ((1 - t) / t) := by
        have h := Real.log_le_log zero_lt_one hgt1
        rwa [Real.log_one] at h
      exact max_eq_right hlog_nn
    rw [hmax_le]
    have hsq_nn : 0 ≤ (1 - Real.sqrt t) ^ 2 := sq_nonneg _
    have hid : (1 - Real.sqrt t) ^ 2 = 1 - 2 * Real.sqrt t + t := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht0)
      linear_combination hsq
    linarith

/-- **Disjoint-Max Linear Coupling Bound** (Report 28, Lemma 3C Subcase B2):
    For `0 ≤ a` and `0 ≤ b`, `c₁ * a + c₂ * b ≤ max c₁ c₂ * (a + b)`. -/
theorem disjoint_max_linear_bound {c₁ c₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c₁ * a + c₂ * b ≤ max c₁ c₂ * (a + b) := by
  have h1 : c₁ * a ≤ max c₁ c₂ * a := mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) ha
  have h2 : c₂ * b ≤ max c₁ c₂ * b := mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hb
  linarith

/-- **Zero-Gap Case B Subcase B1 Contradiction Bound** (Report 28, Lemma 3C Subcase B1):
    With `η₋ = 21 / 100`, `η₊ = 62 / 100`, `y₀ = 1 / 4`, and
    `γ₀(R) = (26 * R ^ 2 + 115 * R + 620)⁻¹`, for every `R ≥ 0` and `0 ≤ Γ₀ ≤ γ₀(R)`:
      `Γ₀ * ((R + 1) ^ 2 / (21 / 100) + R ^ 2 / (62 / 100) + 2 + 2 * (62 / 100) + 9 / 100) + (1 / 4) ^ 2 < 53 / 100`. -/
theorem caseB_subcase_B1_contradiction_bound {R Γ₀ : ℝ}
    (hR : 0 ≤ R) (hΓ₀ : Γ₀ ≤ 1 / (26 * R ^ 2 + 115 * R + 620)) :
    Γ₀ * ((R + 1) ^ 2 / (21 / 100 : ℝ) + R ^ 2 / (62 / 100 : ℝ) + 2 + 2 * (62 / 100 : ℝ) + 9 / 100) +
      (1 / 4 : ℝ) ^ 2 < 53 / 100 := by
  have hden_pos : 0 < 26 * R ^ 2 + 115 * R + 620 := by positivity
  have hbrack_pos :
      0 ≤ (R + 1) ^ 2 / (21 / 100 : ℝ) + R ^ 2 / (62 / 100 : ℝ) + 2 + 2 * (62 / 100 : ℝ) + 9 / 100 := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hΓ₀ hbrack_pos
  have hdom :
      (1 / (26 * R ^ 2 + 115 * R + 620)) *
        ((R + 1) ^ 2 / (21 / 100 : ℝ) + R ^ 2 / (62 / 100 : ℝ) + 2 + 2 * (62 / 100 : ℝ) + 9 / 100) <
      53 / 100 - (1 / 4 : ℝ) ^ 2 := by
    have heq :
        (1 / (26 * R ^ 2 + 115 * R + 620)) *
          ((R + 1) ^ 2 / (21 / 100 : ℝ) + R ^ 2 / (62 / 100 : ℝ) + 2 + 2 * (62 / 100 : ℝ) + 9 / 100) =
        ((R + 1) ^ 2 / (21 / 100 : ℝ) + R ^ 2 / (62 / 100 : ℝ) + 2 + 2 * (62 / 100 : ℝ) + 9 / 100) /
          (26 * R ^ 2 + 115 * R + 620) := by ring
    rw [heq, div_lt_iff₀ hden_pos]
    have hexp :
        (R + 1) ^ 2 / (21 / 100 : ℝ) + R ^ 2 / (62 / 100 : ℝ) + 2 + 2 * (62 / 100 : ℝ) + 9 / 100 =
          (4150 / 651 : ℝ) * R ^ 2 + (200 / 21 : ℝ) * R + (16993 / 2100 : ℝ) := by ring
    rw [hexp]
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    linarith
  linarith

/-- **Segment-2 `λ`-Convexity Logarithmic Bound** (Report 28, Lemma 3C Eq. after (3.2)):
    1. Elementary universal bound `Real.log (1 + t ^ 2) ≤ t` for all `t ≥ 0`
       (from `1 + t ^ 2 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ exp t`);
    2. For all `R > 0` and `M > 0`,
         `M ^ 2 * (1 / 2) * Real.log (1 + R ^ 2 / (1 + M ^ 2) ^ 2) ≤ (1 / 2) * R`. -/
theorem caseB_aplus_lambda_convexity_bound {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    (∀ t : ℝ, 0 ≤ t → Real.log (1 + t ^ 2) ≤ t) ∧
    M ^ 2 * (1 / 2 : ℝ) * Real.log (1 + R ^ 2 / (1 + M ^ 2) ^ 2) ≤ (1 / 2 : ℝ) * R := by
  have hlog_sq : ∀ t : ℝ, 0 ≤ t → Real.log (1 + t ^ 2) ≤ t := by
    intro t ht
    have hpoly : 1 + t ^ 2 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
      have hsq_pos : 0 ≤ (t - 3 / 2 : ℝ) ^ 2 + 15 / 4 := by positivity
      have hprod : 0 ≤ (t / 6) * ((t - 3 / 2 : ℝ) ^ 2 + 15 / 4) :=
        mul_nonneg (by linarith) hsq_pos
      have hid : (1 + t + t ^ 2 / 2 + t ^ 3 / 6) - (1 + t ^ 2) =
          (t / 6) * ((t - 3 / 2 : ℝ) ^ 2 + 15 / 4) := by ring
      linarith
    have hexp := le_trans hpoly (vb_exp_taylor3_le ht)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1 + t ^ 2) hexp
    rwa [Real.log_exp] at hlog
  refine ⟨hlog_sq, ?_⟩
  set t : ℝ := R / (1 + M ^ 2)
  have hden_pos : 0 < 1 + M ^ 2 := by positivity
  have ht_pos : 0 < t := div_pos hR hden_pos
  have ht2 : R ^ 2 / (1 + M ^ 2) ^ 2 = t ^ 2 := by
    dsimp only [t]
    rw [div_pow]
  rw [ht2]
  have h1 := hlog_sq t (le_of_lt ht_pos)
  have h2 : M ^ 2 * (1 / 2 : ℝ) * Real.log (1 + t ^ 2) ≤ M ^ 2 * (1 / 2 : ℝ) * t :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfrac : M ^ 2 / (1 + M ^ 2) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  have h3 : M ^ 2 * (1 / 2 : ℝ) * t = (M ^ 2 / (1 + M ^ 2)) * ((1 / 2 : ℝ) * R) := by
    dsimp only [t]
    ring
  have h4 : (M ^ 2 / (1 + M ^ 2)) * ((1 / 2 : ℝ) * R) ≤ 1 * ((1 / 2 : ℝ) * R) :=
    mul_le_mul_of_nonneg_right hfrac (by linarith)
  linarith

/-! ### Part 5: Chebyshev-Free `V_cut = 0.55` Lock 2, `0.98`-Allocation, & Wave-10 Certificate -/

/-- **Wave-10 `0.98`-Allocation Step-1 `Δ`-Margin** (Report 28, Theorem 4''' / Suite 6):
    For every `0 < Δ ≤ 1 / 500`,
      `1 + (2 / 1000) * Δ < (1 + Δ) * (1 - (992 / 1000) * Δ) - (4 / 1000) * Δ`
    and hence `1 < (1 + Δ) * (1 - (992 / 1000) * Δ) - (4 / 1000) * Δ`. -/
theorem step1_wave10_delta_margin {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 500) :
    (1 : ℝ) + (2 / 1000 : ℝ) * Δ < (1 + Δ) * (1 - (992 / 1000 : ℝ) * Δ) - (4 / 1000 : ℝ) * Δ ∧
    (1 : ℝ) < (1 + Δ) * (1 - (992 / 1000 : ℝ) * Δ) - (4 / 1000 : ℝ) * Δ := by
  have hquad : 0 < Δ * ((2 / 1000 : ℝ) - (992 / 1000 : ℝ) * Δ) := mul_pos hΔ0 (by linarith)
  have hid :
      (1 + Δ) * (1 - (992 / 1000 : ℝ) * Δ) - (4 / 1000 : ℝ) * Δ =
        1 + (2 / 1000 : ℝ) * Δ + Δ * ((2 / 1000 : ℝ) - (992 / 1000 : ℝ) * Δ) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Wave-10 General 4-Error-Term `0.98`-Allocation Margin** (Report 28, Theorem 4'''):
    For `0 < Δ ≤ 1 / 500`, `e₁ ≤ 0.980 * Δ`, `e₂ ≤ 0.008 * Δ`, `e₃ ≤ 0.004 * Δ`, `e₄ ≤ 0.004 * Δ`:
      `1 < (1 + Δ) * (1 - e₁ - e₂ - e₃) - e₄`. -/
theorem step1_wave10_general_margin {Δ e₁ e₂ e₃ e₄ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 500)
    (he₁ : e₁ ≤ (980 / 1000 : ℝ) * Δ)
    (he₂ : e₂ ≤ (8 / 1000 : ℝ) * Δ)
    (he₃ : e₃ ≤ (4 / 1000 : ℝ) * Δ)
    (he₄ : e₄ ≤ (4 / 1000 : ℝ) * Δ) :
    (1 : ℝ) < (1 + Δ) * (1 - e₁ - e₂ - e₃) - e₄ := by
  have hsub : 1 - (992 / 1000 : ℝ) * Δ ≤ 1 - e₁ - e₂ - e₃ := by linarith
  have hmul : (1 + Δ) * (1 - (992 / 1000 : ℝ) * Δ) ≤ (1 + Δ) * (1 - e₁ - e₂ - e₃) :=
    mul_le_mul_of_nonneg_left hsub (by linarith)
  have hbase := (step1_wave10_delta_margin hΔ0 hΔ1).2
  linarith

/-- **Chebyshev-Free Non-Empty Set `S`** (Report 28, Theorem 5''' Branch 2):
    If the arithmetic mean of `m ≥ 1` real numbers equals `1 > τ₂`, then at least one
    element strictly exceeds `τ₂` — eliminating Report 19's artificial Chebyshev variance cap! -/
theorem chebyshev_free_nonempty_set {m : ℕ} (hm : 1 ≤ m) {τ₂ : ℝ} (hτ₂ : τ₂ < 1)
    (x : Fin m → ℝ) (havg : (1 / (m : ℝ)) * (∑ k : Fin m, x k) = 1) :
    ∃ k : Fin m, τ₂ < x k := by
  by_contra h
  push Not at h
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hsum : ∑ k : Fin m, x k ≤ ∑ _k : Fin m, τ₂ := Finset.sum_le_sum (fun k _ => h k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hm_pos))
  have hcancel : (1 / (m : ℝ)) * ((m : ℝ) * τ₂) = τ₂ := by
    rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
  linarith

/-- **Wave-10 Lock 2 `V_cut = 0.55` Constants & Weierstrass Threshold** (Report 28, Theorem 5'''):
    With `V_cut = 55 / 100`, `τ₁ = 88 / 100`, `τ₂ = 83 / 100`:
      1. `2 * τ₂ - 1 - V_cut = 11 / 100 > 0` and `2 * τ₁ - 1 - V_cut = 21 / 100 > 0`;
      2. `(124 / 100) ^ 2 < 1 + V_cut` (hence `V > V_cut` implies `R = √(1 + V) > 1.24`);
      3. For all `R ≥ 1` and `n ≥ 140 * R ^ 4 + 60000`, `2 * R ^ 4 * n / (n - 1) ^ 2 ≤ 2 / 100`
         (covering both `C_w_b1 = 1.460 < 2` and `C_w_22 = 1.820 < 2`). -/
theorem lock2_wave10_vcut_margins :
    (2 * (83 / 100 : ℝ) - 1 - 55 / 100 = 11 / 100) ∧
    (2 * (88 / 100 : ℝ) - 1 - 55 / 100 = 21 / 100) ∧
    ((124 / 100 : ℝ) ^ 2 < 1 + 55 / 100) ∧
    (∀ R n : ℝ, 1 ≤ R → 140 * R ^ 4 + 60000 ≤ n →
      2 * R ^ 4 * n / (n - 1) ^ 2 ≤ 2 / 100) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro R n hR hn
  have hR4_pos : 0 < R ^ 4 := pow_pos (by linarith) 4
  have hnm1_pos : 0 < n - 1 := by linarith
  have hden_pos : 0 < (n - 1) ^ 2 := sq_pos_of_pos hnm1_pos
  rw [div_le_iff₀ hden_pos]
  have h1 : 100 * R ^ 4 ≤ (100 / 140 : ℝ) * (n - 1) := by linarith
  have h2 : n ≤ (60000 / 59999 : ℝ) * (n - 1) := by linarith
  have hprod :
      (100 * R ^ 4) * n ≤ ((100 / 140 : ℝ) * (n - 1)) * ((60000 / 59999 : ℝ) * (n - 1)) :=
    mul_le_mul h1 h2 (by linarith) (by positivity)
  have hcoef : ((100 / 140 : ℝ) * (60000 / 59999 : ℝ)) * (n - 1) ^ 2 ≤ (n - 1) ^ 2 := by
    have hc : (100 / 140 : ℝ) * (60000 / 59999 : ℝ) ≤ 1 := by norm_num
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (n - 1))
    linarith
  have heq :
      ((100 / 140 : ℝ) * (n - 1)) * ((60000 / 59999 : ℝ) * (n - 1)) =
        ((100 / 140 : ℝ) * (60000 / 59999 : ℝ)) * (n - 1) ^ 2 := by ring
  linarith

/-- **Wave-10 Theorem 3''' Coupling & Maria-Split `H₁(w_deep)` Margins** (Report 28, §5.1 / Suite 5a):
    For every `R ≥ 1.24` and `0 ≤ Δ ≤ (3 / 100) / (26 * R ^ 2 + 115 * R + 620)`:
      1. `Δ < 2 / 1000` and `(1 + 2 * R * Δ) / (1 - 3 / 100) < 1035 / 1000`;
      2. `-Real.log (1 - (1 + Δ) / ((1538 / 1000) * R)) ≤ 1 / R`. -/
theorem lock1_wave10_coupling_and_h1_margins {R Δ : ℝ}
    (hR : 124 / 100 ≤ R) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ (3 / 100 : ℝ) / (26 * R ^ 2 + 115 * R + 620)) :
    (Δ < 2 / 1000 ∧ (1 + 2 * R * Δ) / (1 - 3 / 100 : ℝ) < 1035 / 1000) ∧
    -Real.log (1 - (1 + Δ) / ((1538 / 1000 : ℝ) * R)) ≤ 1 / R := by
  have hR_pos : 0 < R := by linarith
  have hden_pos : 0 < 26 * R ^ 2 + 115 * R + 620 := by positivity
  have hRΔ_le : R * Δ ≤ (3 / 100 : ℝ) / 115 := by
    have h1 : R * Δ ≤ R * ((3 / 100 : ℝ) / (26 * R ^ 2 + 115 * R + 620)) :=
      mul_le_mul_of_nonneg_left hΔ (le_of_lt hR_pos)
    have h2 : R * ((3 / 100 : ℝ) / (26 * R ^ 2 + 115 * R + 620)) ≤ (3 / 100 : ℝ) / 115 := by
      have heq : R * ((3 / 100 : ℝ) / (26 * R ^ 2 + 115 * R + 620)) =
          (3 / 100 : ℝ) * R / (26 * R ^ 2 + 115 * R + 620) := by ring
      rw [heq, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 115)]
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      linarith
    linarith
  have hΔ_lt : Δ < 2 / 1000 := by
    have h1 : (3 / 100 : ℝ) / (26 * R ^ 2 + 115 * R + 620) < 2 / 1000 := by
      rw [div_lt_iff₀ hden_pos]
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      linarith
    linarith
  have hcoupl : (1 + 2 * R * Δ) / (1 - 3 / 100 : ℝ) < 1035 / 1000 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - 3 / 100)]
    linarith
  refine ⟨⟨hΔ_lt, hcoupl⟩, ?_⟩
  -- Prove `-log (1 - (1 + Δ) / (1.538 * R)) ≤ 1 / R`, i.e., `exp (-1 / R) ≤ 1 - (1 + Δ) / (1.538 * R)`.
  set x : ℝ := 1 / R
  have hx_pos : 0 < x := div_pos zero_lt_one hR_pos
  have hx_le : x ≤ 100 / 124 := by
    dsimp only [x]
    rw [div_le_iff₀ hR_pos]
    linarith
  have h1u_pos : 0 < 1 - (1 + Δ) / ((1538 / 1000 : ℝ) * R) := by
    have hmul : (1 + Δ) / ((1538 / 1000 : ℝ) * R) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have ht4 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 :=
    vb_exp_neg_le_taylor4 (le_of_lt hx_pos)
  -- Show `x / 2 - x ^ 2 / 6 + x ^ 3 / 24 ≤ c / 2 - c ^ 2 / 6 + c ^ 3 / 24 < 536 / 1538` with `c = 100 / 124`.
  set c : ℝ := 100 / 124
  have hc_pos : 0 < c := by dsimp only [c]; norm_num
  have hx_le_c : x ≤ c := hx_le
  have hf_le : x / 2 - x ^ 2 / 6 + x ^ 3 / 24 ≤ c / 2 - c ^ 2 / 6 + c ^ 3 / 24 := by
    have hfac_pos : 0 ≤ 1 / 2 - (x + c) / 6 + (x ^ 2 + x * c + c ^ 2) / 24 := by
      have h1 : 0 ≤ (x ^ 2 + x * c + c ^ 2) / 24 := by positivity
      have h2 : (x + c) / 6 ≤ (c + c) / 6 :=
        div_le_div_of_nonneg_right (add_le_add_right hx_le_c c) (by norm_num)
      have h3 : (c + c) / 6 ≤ 1 / 2 := by dsimp only [c]; norm_num
      linarith
    have hprod : 0 ≤ (c - x) * (1 / 2 - (x + c) / 6 + (x ^ 2 + x * c + c ^ 2) / 24) :=
      mul_nonneg (sub_nonneg.mpr hx_le_c) hfac_pos
    have hid :
        (c / 2 - c ^ 2 / 6 + c ^ 3 / 24) - (x / 2 - x ^ 2 / 6 + x ^ 3 / 24) =
          (c - x) * (1 / 2 - (x + c) / 6 + (x ^ 2 + x * c + c ^ 2) / 24) := by ring
    linarith
  have hfc_lt : c / 2 - c ^ 2 / 6 + c ^ 3 / 24 < 536 / 1538 := by
    dsimp only [c]
    norm_num
  have hpoly_le : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 ≤ 1 - (1002 / 1538 : ℝ) * x := by
    have h1 : x * (x / 2 - x ^ 2 / 6 + x ^ 3 / 24) ≤ x * (536 / 1538 : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt (lt_of_le_of_lt hf_le hfc_lt)) (le_of_lt hx_pos)
    have heq : x * (x / 2 - x ^ 2 / 6 + x ^ 3 / 24) = x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by ring
    linarith
  have hrhs_le : (1 + Δ) / ((1538 / 1000 : ℝ) * R) ≤ (1002 / 1538 : ℝ) * x := by
    have heq1 : (1002 / 1538 : ℝ) * x = (1002 / 1000 : ℝ) / ((1538 / 1000 : ℝ) * R) := by
      dsimp only [x]
      ring
    rw [heq1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hexp_le : Real.exp (-x) ≤ 1 - (1 + Δ) / ((1538 / 1000 : ℝ) * R) := by linarith
  have hlog := Real.log_le_log (Real.exp_pos (-x)) hexp_le
  rw [Real.log_exp] at hlog
  dsimp only [x] at hlog
  linarith

/-- **Zero-Hypothesis Wave-10 Radii, Lock 3, Lock 2, & Lock 1 Algebraic Certificate at `(0.5, 0.5)`**
    (Report 28, Table 1 & Theorem 6'''):
    For `R₀ = r0Wave9 (1 / 2) (1 / 2) = 32.032`:
      1. `R₁_t1 = min (max ((5 / 2) * R₀) (805 / 10)) R₁_l = 805 / 10`;
      2. `R₁_t2 = min ((9 / 2) * R₀ + 24) R₁_l = (9 / 2) * R₀ + 24 < 169`;
      3. `N_Lock3_quad < 7.8 × 10^7` and `N_Lock2_w10 = 140 * R₀ ^ 4 + 60001 < 1.5 × 10^8`;
      4. With `Δ_lo = 3268 / 10^13`, `N_Lock1_alg_w10 < 3.2 × 10^9` (both 1st-order and 2nd-order!). -/
theorem n0_wave10_half_half_radii_and_locks :
    let R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
    let R₁_l : ℝ := (100 / 89 : ℝ) * R₀ ^ 2 + R₀
    let R₁_t1 : ℝ := min (max ((5 / 2 : ℝ) * R₀) (805 / 10 : ℝ)) R₁_l
    let R₁_t2 : ℝ := min ((9 / 2 : ℝ) * R₀ + 24) R₁_l
    let Δ_lo : ℝ := (3268 : ℝ) / (10 : ℝ) ^ 13
    R₀ = 32032 / 1000 ∧
    R₁_t1 = 805 / 10 ∧
    (R₁_t2 = (9 / 2 : ℝ) * R₀ + 24 ∧ R₁_t2 < 169) ∧
    75000 * R₀ ^ 2 + 1001 < 78 * (10 : ℝ) ^ 6 ∧
    140 * R₀ ^ 4 + 60001 < 150 * (10 : ℝ) ^ 6 ∧
    1 / ((98 / 100 : ℝ) * Δ_lo) + 2 < 32 * (10 : ℝ) ^ 8 ∧
    ((308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3) / (32 * (10 : ℝ) ^ 8 - 1) ^ 2 ≤
      (8 / 1000 : ℝ) * Δ_lo := by
  dsimp only
  have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
  rw [hR₀]
  have hmax : max ((5 / 2 : ℝ) * (32032 / 1000 : ℝ)) (805 / 10 : ℝ) = 805 / 10 :=
    max_eq_right (by norm_num)
  have hmin1 :
      min (max ((5 / 2 : ℝ) * (32032 / 1000 : ℝ)) (805 / 10 : ℝ))
        ((100 / 89 : ℝ) * (32032 / 1000 : ℝ) ^ 2 + 32032 / 1000) = 805 / 10 := by
    rw [hmax]
    exact min_eq_left (by norm_num)
  have hmin2 :
      min ((9 / 2 : ℝ) * (32032 / 1000 : ℝ) + 24)
        ((100 / 89 : ℝ) * (32032 / 1000 : ℝ) ^ 2 + 32032 / 1000) =
        (9 / 2 : ℝ) * (32032 / 1000 : ℝ) + 24 :=
    min_eq_left (by norm_num)
  rw [hmin1, hmin2]
  refine ⟨rfl, rfl, ⟨rfl, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Zero-Hypothesis Wave-10 `N_Lock1_exp(0.5, 0.5) < 7.9 × 10^10` Arithmetic Assembly Certificate**
    (Report 28, Theorem 6''' & Table 1):
    With `R₀ = 32.032`, `R₁_min = 80.5`, `C₄_lo = 0.013566`, `mf_sc_lo = 0.05944`,
    the Wave-10 `O(R₀⁻⁴)` Maria-split level
      `c_star = (C₄_lo / R₀ ^ 4) * mf_sc_lo / (log 2 + 0.37 / R₁_min ^ 2 + 1 / R₀)`,
    `Δ_lo = 3.268 × 10⁻¹⁰`, and `N = 7.9 × 10¹⁰`:
      1. `N_Lock1_alg < 3.2 × 10^9`;
      2. `(1 / (0.999 * c_star)) * log (6.5 * R₀ * N ^ 2 / (0.004 * Δ_lo)) + 1 < 7.9 × 10^10`;
      3. `6.5 * R₀ * N ^ 2 * exp (-(0.999 * c_star * (N - 1))) < 0.004 * Δ_lo`. -/
theorem n0_wave10_half_half_lt_7_9e10 :
    let R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
    let R₁_min : ℝ := 805 / 10
    let C₄_lo : ℝ := 13566 / 1000000
    let mf_sc_lo : ℝ := 5944 / 100000
    let c_star : ℝ :=
      (C₄_lo / R₀ ^ 4) * mf_sc_lo / (Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀)
    let Δ_lo : ℝ := (3268 : ℝ) / (10 : ℝ) ^ 13
    let N : ℝ := 79 * (10 : ℝ) ^ 9
    1 / ((98 / 100 : ℝ) * Δ_lo) + 2 < 32 * (10 : ℝ) ^ 8 ∧
    (1 / ((999 / 1000 : ℝ) * c_star)) *
      Real.log ((65 / 10 : ℝ) * R₀ * N ^ 2 / ((4 / 1000 : ℝ) * Δ_lo)) + 1 < N ∧
    (65 / 10 : ℝ) * R₀ * N ^ 2 * Real.exp (-((999 / 1000 : ℝ) * c_star * (N - 1))) <
      (4 / 1000 : ℝ) * Δ_lo := by
  dsimp only
  have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
  rw [hR₀]
  set R₀ : ℝ := 32032 / 1000
  set R₁_min : ℝ := 805 / 10
  set C₄_lo : ℝ := 13566 / 1000000
  set mf_sc_lo : ℝ := 5944 / 100000
  set c_star : ℝ :=
    (C₄_lo / R₀ ^ 4) * mf_sc_lo / (Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀)
  set Δ_lo : ℝ := (3268 : ℝ) / (10 : ℝ) ^ 13
  set N : ℝ := 79 * (10 : ℝ) ^ 9
  have halg : 1 / ((98 / 100 : ℝ) * Δ_lo) + 2 < 32 * (10 : ℝ) ^ 8 := by
    dsimp only [Δ_lo]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 6932 / 10000 := log_two_lt_6932_div_10000
  have hden_pos : 0 < Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ := by
    have h1 : 0 < (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ := by
      dsimp only [R₁_min, R₀]; norm_num
    linarith
  have hden_lt :
      Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ <
        (6932 / 10000 : ℝ) + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ := by
    linarith
  set c_lo : ℝ :=
    (C₄_lo / R₀ ^ 4) * mf_sc_lo / ((6932 / 10000 : ℝ) + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀)
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo, C₄_lo, mf_sc_lo, R₁_min, R₀]; norm_num
  have hcstar_gt : c_lo < c_star := by
    dsimp only [c_lo, c_star]
    have hD_pos : 0 < (6932 / 10000 : ℝ) + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ := by
      dsimp only [R₁_min, R₀]; norm_num
    have hnum_pos : 0 < (C₄_lo / R₀ ^ 4) * mf_sc_lo := by
      dsimp only [C₄_lo, mf_sc_lo, R₀]; norm_num
    rw [div_lt_div_iff₀ hD_pos hden_pos]
    exact mul_lt_mul_of_pos_left hden_lt hnum_pos
  have hcstar_pos : 0 < c_star := lt_trans hclo_pos hcstar_gt
  set A : ℝ := (65 / 10 : ℝ) * R₀ * N ^ 2
  set B : ℝ := (4 / 1000 : ℝ) * Δ_lo
  have hA_pos : 0 < A := by dsimp only [A, R₀, N]; norm_num
  have hB_pos : 0 < B := by dsimp only [B, Δ_lo]; norm_num
  have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
  -- Bound `log (A / B) < 120 * 0.6932` via `A / B ≤ 2 ^ 120`.
  have hAB_le_pow : A / B ≤ (2 : ℝ) ^ (120 : ℕ) := by
    dsimp only [A, B, R₀, N, Δ_lo]
    norm_num
  have hlogAB_lt : Real.log (A / B) < 120 * (6932 / 10000 : ℝ) := by
    have h1 := Real.log_le_log hAB_pos hAB_le_pow
    rw [vb_log_pow_of_pos (by norm_num : (0 : ℝ) < 2) 120] at h1
    have hcast : ((120 : ℕ) : ℝ) = 120 := by norm_num
    rw [hcast] at h1
    linarith
  -- Show `log (A / B) < 0.999 * c_star * (N - 1)`.
  have hE_gt : Real.log (A / B) < (999 / 1000 : ℝ) * c_star * (N - 1) := by
    have hnum_lt : 120 * (6932 / 10000 : ℝ) < (999 / 1000 : ℝ) * c_lo * (N - 1) := by
      dsimp only [c_lo, C₄_lo, mf_sc_lo, R₁_min, R₀, N]
      norm_num
    have hmono : (999 / 1000 : ℝ) * c_lo * (N - 1) < (999 / 1000 : ℝ) * c_star * (N - 1) := by
      have hNm1_pos : 0 < N - 1 := by dsimp only [N]; norm_num
      have h1 := mul_lt_mul_of_pos_left hcstar_gt (by norm_num : (0 : ℝ) < 999 / 1000)
      exact mul_lt_mul_of_pos_right h1 hNm1_pos
    linarith
  have hN_thresh : (1 / ((999 / 1000 : ℝ) * c_star)) * Real.log (A / B) + 1 < N := by
    have hcs_pos : 0 < (999 / 1000 : ℝ) * c_star := by positivity
    have hdiv_lt : Real.log (A / B) / ((999 / 1000 : ℝ) * c_star) < N - 1 := by
      rw [div_lt_iff₀ hcs_pos, mul_comm]
      exact hE_gt
    have heq : (1 / ((999 / 1000 : ℝ) * c_star)) * Real.log (A / B) =
        Real.log (A / B) / ((999 / 1000 : ℝ) * c_star) := by ring
    linarith
  have hexp_bound : A * Real.exp (-((999 / 1000 : ℝ) * c_star * (N - 1))) < B := by
    have hAB_lt_exp : A / B < Real.exp ((999 / 1000 : ℝ) * c_star * (N - 1)) := by
      refine lt_of_not_ge (fun hge => ?_)
      have hlog := Real.log_le_log (Real.exp_pos _) hge
      rw [Real.log_exp] at hlog
      linarith
    have hA_lt : A < B * Real.exp ((999 / 1000 : ℝ) * c_star * (N - 1)) := by
      rw [div_lt_iff₀ hB_pos, mul_comm] at hAB_lt_exp
      exact hAB_lt_exp
    have hmul := mul_lt_mul_of_pos_right hA_lt
      (Real.exp_pos (-((999 / 1000 : ℝ) * c_star * (N - 1))))
    have hcancel :
        B * Real.exp ((999 / 1000 : ℝ) * c_star * (N - 1)) *
          Real.exp (-((999 / 1000 : ℝ) * c_star * (N - 1))) = B := by
      rw [mul_assoc, ← Real.exp_add]
      simp [Real.exp_zero]
    linarith
  exact ⟨halg, hN_thresh, hexp_bound⟩

end DualSmaleAsymptotic
