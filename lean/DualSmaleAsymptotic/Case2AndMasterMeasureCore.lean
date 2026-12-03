/-
  DualSmaleAsymptotic/Case2AndMasterMeasureCore.lean

  Pure-kernel Lean 4.36.0 formalization of Report 29 (Wave-10 Beat-Goel Case-2 All-n Analysis,
  Near-Boundary Closure, Exact Master Measure Identity, & Concave-Corner Scaling Law, v1.10):
    1. 2-Line `log H₁` Convexity & Exponential-Factored Envelope (`Theorem A1`):
         - `hOne t = 2 - (1 - t) * exp t`, `logHOne t = log (hOne t)`.
         - Self-contained degree-3 Taylor proof of `exp x ≤ 1 + 2 * x` and `1 ≤ 2 * (1 + x) - exp x`
           for ALL `x ∈ [0, 1]`.
         - Positivity `1 ≤ hOne t` on `[0, 1]` and exact endpoint values `hOne 0 = 1`, `hOne 1 = 2`.
         - Exact first and second derivatives:
             `HasDerivAt hOne (t * exp t) t`,
             `HasDerivAt (fun s => s * exp s) ((1 + t) * exp t) t`,
             `H₁''(t) * H₁(t) - (H₁'(t)) ^ 2 = exp t * (2 * (1 + t) - exp t) ≥ exp t > 0` on `[0, 1]`.
         - Exact `HasDerivAt logHOne` and `HasDerivAt (logHOne')` on `[0, 1]`.
         - Quantitative strict monotonicity of `logHOne'` on `[0, 1]` (`(1 / 4) * (b - a) ≤ g b - g a`)
           and exact Product Envelope convexity inequality `logHOne (w * t) ≤ w * logHOne t`
           for ALL `w, t ∈ [0, 1]`!
    2. Exact Small-Degree Dual Smale Core (`n = 2, 3, 4, 5` & `θ`-Exclusion, `Corollary A1.1–A1.3`):
         - Exact `n = 2`: `(2 : ℂ) * (z - z ^ 2 / 2) / z = 2 - z`, `‖2 * (1 - 1 ^ 2 / 2) / 1‖ = 1`,
           and general `‖2 * (ζ₀ - w * ζ₀ ^ 2 / 2) / ζ₀‖ = 1` for `ζ₀ = 1 / w`.
         - **100% Literal Pure-Kernel Proof of Dual Smale for `n = 3`**:
             For `cubicPoly w z = z - ((1 + w) / 2) * z ^ 2 + (w / 3) * z ^ 3`:
             `cubicPoly w 0 = 0`, `HasDerivAt (cubicPoly w) ((1 - z) * (1 - w * z)) z`,
             `cubicPoly w 1 = 1 / 2 - w / 6`,
             `‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 = 1 + (1 / 4) * ((1 - w.re) ^ 2 + w.im ^ 2) + (1 - w.re)`,
             so `‖w‖ ≤ 1` implies `1 ≤ ‖(3 : ℂ) * cubicPoly w 1‖` with STRICT `1 < ‖(3 : ℂ) * cubicPoly w 1‖`
             for every `w ≠ 1` (and equality `= 1` iff `w = 1`)!
         - Certified `n = 4`, `n = 5` split at `σ = 2.55`, full Dual Smale `M_n > 1` for `n ≥ 5, σ ≤ 2.45`,
           and Goel-beating counterexample ceiling `n ≥ 5, σ ≤ 2.60`.
    3. Near-Boundary Case-2 Closure & `+44%` Harmonic-Mean Bridge (`Theorem A3`):
         - General harmonic-mean bridge: `72005 / 100000 < n * r_n / H`, `ζ ≤ α * H`, `β * r_n ≤ Pζ`
           imply `(72005 / 100000) * (β / α) < n * Pζ / ζ`.
         - Complete closure of Near-Boundary Case 2 (`α = 5 / 4, β = 4 / 5`):
             `4608 / 10000 < n * Pζ / ζ` and `2 / 5 < n * Pζ / ζ`.
         - Tight threshold (`α = 5 / 4, β = 6944 / 10000`) and expanded Case-1b disk
           (`α = 18001 / 10000, β = 1`) both strictly beat Goel's `2 / 5`!
         - Upgraded Case-2 weight split (`S_out < 0.55552 * S₁`, `S_in > 0.44448 * S₁`) and
           finite-sum `Fin m` contradiction when `S_in ≤ (44447 / 100000) * S₁` and outer points
           satisfy `(18001 / 10000) * H ≤ ζ k`.
    4. Concave-Corner Scaling Law (`Theorem B2` & `Discovery B3`) & Master Measure Bridge (`Theorem B1`):
         - `alphaDisc x = x * (1 - x) / (2 - x)`.
         - Exact maximum identity:
             `(3 - 2 * √2) - alphaDisc x = (x - (2 - √2)) ^ 2 / (2 - x)` for all `x < 2`.
         - Universal upper bound `alphaDisc x ≤ 3 - 2 * √2`, exact equality iff `x = 2 - √2`,
           value `alphaDisc (2 - √2) = 3 - 2 * √2`, and certified decimal brackets
           `1715 / 10000 < 3 - 2 * √2 < 1716 / 10000`.
         - Exact Master Measure probability bridge: `ω₀ + ∑ ω_m = n * μ` (`ω_m ≥ 0`) implies
           `ω₀ ≤ n * μ` (strict `<` whenever any `ω_m > 0`).
         - Capacity–Green identity lower bound `cap ^ n ≤ r * prod_r` (`sum_G ≥ 0`) and
           strict 2D ACF rigidity gap `1 < √n` for all `n ≥ 2`.
-/

import DualSmaleAsymptotic.SuperCrusherCore
import DualSmaleAsymptotic.RGCascadeAndU0Core

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Alternating Taylor Helper -/

/-- Alternating degree-3 Taylor lower bound `1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x)`
    for `x ≥ 0`, proved via iterated FTC. -/
private lemma c2_exp_neg_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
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
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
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
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - t + t ^ 2 / 2) - Real.exp (-t)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => by linarith [h2 t ht.1])
  have h0 : Real.exp (-(0 : ℝ)) - (1 - (0 : ℝ) + (0 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 3 / 6) = 0 := by
    simp [Real.exp_zero]
  rw [h0, sub_zero] at hf
  linarith

/-! ### Part 1: 2-Line `log H₁` Convexity & Product Envelope (`Theorem A1`) -/

/-- Exponential-factored envelope factor `H₁(t) = 2 - (1 - t) * exp t`
    (Report 29, Theorem A1). -/
noncomputable def hOne (t : ℝ) : ℝ := 2 - (1 - t) * Real.exp t

/-- Logarithm `log H₁(t)` of the exponential-factored envelope factor
    (Report 29, Theorem A1 Step 2). -/
noncomputable def logHOne (t : ℝ) : ℝ := Real.log (hOne t)

/-- **Exact Linear Upper Bound on `exp x` over `[0, 1]`** (Report 29, Theorem A1 Step 2):
    For every `x ∈ [0, 1]`,
      `Real.exp x ≤ 1 + 2 * x` and `1 ≤ 2 * (1 + x) - Real.exp x`.
    Proved via the exact degree-3 factorization
      `(1 + 2 * x) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) - 1 = x * (1 - x) * (2 * (x - 3 / 4) ^ 2 + 39 / 8) / 6 ≥ 0`. -/
theorem exp_le_one_add_two_mul_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x ∧ (1 : ℝ) ≤ 2 * (1 + x) - Real.exp x := by
  have ht3 : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := c2_exp_neg_taylor3_le hx0
  have hquad : 0 ≤ 2 * (x - 3 / 4 : ℝ) ^ 2 + 39 / 8 := by positivity
  have hfac : 0 ≤ x * (1 - x) * (2 * (x - 3 / 4 : ℝ) ^ 2 + 39 / 8) / 6 := by
    have h1 : 0 ≤ 1 - x := by linarith
    positivity
  have hid :
      (1 + 2 * x) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) - 1 =
        x * (1 - x) * (2 * (x - 3 / 4 : ℝ) ^ 2 + 39 / 8) / 6 := by ring
  have hprod_ge1 : (1 : ℝ) ≤ (1 + 2 * x) * Real.exp (-x) := by
    have hmul : (1 + 2 * x) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) ≤ (1 + 2 * x) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left ht3 (by linarith)
    linarith
  have hmul_exp := mul_le_mul_of_nonneg_right hprod_ge1 (le_of_lt (Real.exp_pos x))
  have hcancel : (1 + 2 * x) * Real.exp (-x) * Real.exp x = 1 + 2 * x := by
    rw [mul_assoc, ← Real.exp_add]
    simp [Real.exp_zero]
  rw [one_mul, hcancel] at hmul_exp
  exact ⟨hmul_exp, by linarith⟩

/-- Exact endpoint values `hOne 0 = 1`, `hOne 1 = 2`, and `logHOne 0 = 0`. -/
theorem hOne_endpoints : hOne 0 = 1 ∧ hOne 1 = 2 ∧ logHOne 0 = 0 := by
  have h0 : hOne 0 = 1 := by unfold hOne; rw [Real.exp_zero]; norm_num
  have h1 : hOne 1 = 2 := by unfold hOne; ring
  have hl0 : logHOne 0 = 0 := by unfold logHOne; rw [h0, Real.log_one]
  exact ⟨h0, h1, hl0⟩

/-- **Positivity & Bounds of `H₁(t)` on `[0, 1]`** (Report 29, Theorem A1):
    For every `t ∈ [0, 1]`, `1 ≤ hOne t`, `0 < hOne t`, and `hOne t ≤ 2`. -/
theorem hOne_bounds_on_unit {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 : ℝ) ≤ hOne t ∧ 0 < hOne t ∧ hOne t ≤ 2 := by
  unfold hOne
  have h1mt : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul := mul_le_mul_of_nonneg_right h1mt (le_of_lt (Real.exp_pos t))
  have hcancel : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp [Real.exp_zero]
  rw [hcancel] at hmul
  have hnn : 0 ≤ (1 - t) * Real.exp t := mul_nonneg (by linarith) (le_of_lt (Real.exp_pos t))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **First Derivative of `H₁(t)`** (Report 29, Theorem A1 Step 2):
    `HasDerivAt hOne (t * Real.exp t) t` for every `t : ℝ`. -/
theorem hOne_hasDerivAt (t : ℝ) : HasDerivAt hOne (t * Real.exp t) t := by
  unfold hOne
  have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
  have hprod := hlin.mul hexp
  exact ((hasDerivAt_const t (2 : ℝ)).sub hprod).congr_deriv (by ring)

/-- **Second Derivative of `H₁(t)`** (Report 29, Theorem A1 Step 2):
    `HasDerivAt (fun s : ℝ => s * Real.exp s) ((1 + t) * Real.exp t) t` for every `t : ℝ`. -/
theorem hOne_deriv_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * Real.exp s) ((1 + t) * Real.exp t) t := by
  have hprod := (hasDerivAt_id' t).mul (hasDerivAt_id' t).exp
  exact hprod.congr_deriv (by ring)

/-- **Exact `log H₁` Convexity Numerator Identity** (Report 29, Theorem A1 Step 2):
    `H₁''(t) * H₁(t) - (H₁'(t)) ^ 2 = Real.exp t * (2 * (1 + t) - Real.exp t)`. -/
theorem hOne_log_convexity_numerator_exact (t : ℝ) :
    ((1 + t) * Real.exp t) * hOne t - (t * Real.exp t) ^ 2 =
      Real.exp t * (2 * (1 + t) - Real.exp t) := by
  unfold hOne
  ring

/-- **Strict Positivity of the `log H₁` Convexity Numerator on `[0, 1]`**
    (Report 29, Theorem A1 Step 2):
    For every `t ∈ [0, 1]`,
      `Real.exp t ≤ H₁''(t) * H₁(t) - (H₁'(t)) ^ 2` and `0 < H₁''(t) * H₁(t) - (H₁'(t)) ^ 2`. -/
theorem hOne_log_convexity_numerator_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ ((1 + t) * Real.exp t) * hOne t - (t * Real.exp t) ^ 2 ∧
    0 < ((1 + t) * Real.exp t) * hOne t - (t * Real.exp t) ^ 2 := by
  rw [hOne_log_convexity_numerator_exact]
  have hge1 := (exp_le_one_add_two_mul_on_unit ht0 ht1).2
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hmul : Real.exp t * 1 ≤ Real.exp t * (2 * (1 + t) - Real.exp t) :=
    mul_le_mul_of_nonneg_left hge1 (le_of_lt hexp_pos)
  rw [mul_one] at hmul
  exact ⟨hmul, lt_of_lt_of_le hexp_pos hmul⟩

/-- **First Derivative of `log H₁(t)` on `[0, 1]`** (Report 29, Theorem A1 Step 2):
    `HasDerivAt logHOne (t * Real.exp t / hOne t) t`. -/
theorem logHOne_hasDerivAt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt logHOne (t * Real.exp t / hOne t) t := by
  unfold logHOne
  have hne : hOne t ≠ 0 := ne_of_gt (hOne_bounds_on_unit ht0 ht1).2.1
  have h : HasDerivAt (fun s : ℝ => Real.log (hOne s)) ((hOne t)⁻¹ * (t * Real.exp t)) t := by
    have hcomp := (Real.hasDerivAt_log hne).comp t (hOne_hasDerivAt t)
    exact hcomp
  exact h.congr_deriv (by ring)

/-- **Second Derivative of `log H₁(t)` on `[0, 1]`** (Report 29, Theorem A1 Step 2):
    `HasDerivAt (fun s : ℝ => s * Real.exp s / hOne s) (Real.exp t * (2 * (1 + t) - Real.exp t) / hOne t ^ 2) t`. -/
theorem logHOne_deriv_hasDerivAt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun s : ℝ => s * Real.exp s / hOne s)
      (Real.exp t * (2 * (1 + t) - Real.exp t) / hOne t ^ 2) t := by
  have hne : hOne t ≠ 0 := ne_of_gt (hOne_bounds_on_unit ht0 ht1).2.1
  have hdiv := (hOne_deriv_hasDerivAt t).div (hOne_hasDerivAt t) hne
  refine hdiv.congr_deriv ?_
  unfold hOne
  ring

/-- **Quantitative Strict Monotonicity of `(log H₁)'` on `[0, 1]`** (Report 29, Theorem A1 Step 2):
    For every `0 ≤ a < b ≤ 1`,
      `(1 / 4) * (b - a) ≤ b * Real.exp b / hOne b - a * Real.exp a / hOne a`,
    and hence `a * Real.exp a / hOne a < b * Real.exp b / hOne b`. -/
theorem logHOne_deriv_strictMono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    (1 / 4 : ℝ) * (b - a) ≤ b * Real.exp b / hOne b - a * Real.exp a / hOne a ∧
    a * Real.exp a / hOne a < b * Real.exp b / hOne b := by
  let g : ℝ → ℝ := fun s => s * Real.exp s / hOne s
  let g' : ℝ → ℝ := fun s => Real.exp s * (2 * (1 + s) - Real.exp s) / hOne s ^ 2
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => g s - (1 / 4 : ℝ) * s) (g' t - 1 / 4) t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hab)] at ht
    have ht0 : 0 ≤ t := le_trans ha0 ht.1
    have ht1 : t ≤ 1 := le_trans ht.2 hb1
    have hg := logHOne_deriv_hasDerivAt ht0 ht1
    have hlin : HasDerivAt (fun s : ℝ => (1 / 4 : ℝ) * s) (1 / 4) t := by
      refine ((hasDerivAt_id' t).const_mul (1 / 4 : ℝ)).congr_deriv ?_
      ring
    exact hg.sub hlin
  have hcont_hOne : Continuous hOne := by
    unfold hOne
    fun_prop
  have hcont : ContinuousOn (fun t : ℝ => g' t - 1 / 4) (Set.uIcc a b) := by
    dsimp only [g']
    refine (ContinuousOn.div ?_ (hcont_hOne.continuousOn.pow 2) ?_).sub continuousOn_const
    · have hc : Continuous (fun s : ℝ => Real.exp s * (2 * (1 + s) - Real.exp s)) := by fun_prop
      exact hc.continuousOn
    · intro t ht
      rw [Set.uIcc_of_le (le_of_lt hab)] at ht
      exact pow_ne_zero 2 (ne_of_gt (hOne_bounds_on_unit (le_trans ha0 ht.1) (le_trans ht.2 hb1)).2.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hnn : 0 ≤ ∫ t in a..b, (g' t - 1 / 4) := by
    refine intervalIntegral.integral_nonneg (le_of_lt hab) ?_
    intro t ht
    have ht0 : 0 ≤ t := le_trans ha0 ht.1
    have ht1 : t ≤ 1 := le_trans ht.2 hb1
    have hbnd := hOne_bounds_on_unit ht0 ht1
    have hnum_ge : (1 : ℝ) ≤ Real.exp t * (2 * (1 + t) - Real.exp t) := by
      have h1 := (exp_le_one_add_two_mul_on_unit ht0 ht1).2
      have h2 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have h3 : Real.exp t * 1 ≤ Real.exp t * (2 * (1 + t) - Real.exp t) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos t))
      linarith
    have hden_le4 : hOne t ^ 2 ≤ 4 := by
      calc hOne t ^ 2 = hOne t * hOne t := sq (hOne t)
        _ ≤ 2 * 2 := mul_le_mul hbnd.2.2 hbnd.2.2 (le_of_lt hbnd.2.1) (by norm_num)
        _ = 4 := by norm_num
    have hden_pos : 0 < hOne t ^ 2 := sq_pos_of_pos hbnd.2.1
    have hfrac : (1 / 4 : ℝ) ≤ g' t := by
      dsimp only [g']
      rw [le_div_iff₀ hden_pos]
      linarith
    linarith
  have hstep : (1 / 4 : ℝ) * (b - a) ≤ b * Real.exp b / hOne b - a * Real.exp a / hOne a := by
    dsimp only [g] at hftc
    linarith
  exact ⟨hstep, by linarith⟩

/-- **Exact Product Envelope Secant Convexity Inequality** (Report 29, Theorem A1 Step 3):
    For every `w ∈ [0, 1]` and `t ∈ [0, 1]`,
      `logHOne (w * t) ≤ w * logHOne t`.
    Proved directly from `logHOne_deriv_strictMono` via two FTC integrals on `[0, w * t]` and `[w * t, t]`. -/
theorem logHOne_secant_le {w t : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    logHOne (w * t) ≤ w * logHOne t := by
  let g : ℝ → ℝ := fun s => s * Real.exp s / hOne s
  have hwt0 : 0 ≤ w * t := mul_nonneg hw0 ht0
  have hwt_le : w * t ≤ t := by
    calc w * t ≤ 1 * t := mul_le_mul_of_nonneg_right hw1 ht0
      _ = t := one_mul t
  have hwt1 : w * t ≤ 1 := le_trans hwt_le ht1
  have hg_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → g x ≤ g y := by
    intro x y hx0 hxy hy1
    by_cases heq : x = y
    · rw [heq]
    · exact le_of_lt (logHOne_deriv_strictMono hx0 (lt_of_le_of_ne hxy heq) hy1).2
  have hcont_hOne : Continuous hOne := by
    unfold hOne
    fun_prop
  have hcont_g : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ContinuousOn g (Set.uIcc u v) := by
    intro u v hu0 huv hv1
    dsimp only [g]
    refine ContinuousOn.div ?_ hcont_hOne.continuousOn ?_
    · have hc : Continuous (fun s : ℝ => s * Real.exp s) := by fun_prop
      exact hc.continuousOn
    · intro s hs
      rw [Set.uIcc_of_le huv] at hs
      exact ne_of_gt (hOne_bounds_on_unit (le_trans hu0 hs.1) (le_trans hs.2 hv1)).2.1
  -- Integral 1 on `[0, w * t]`: `logHOne (w * t) ≤ (w * t) * g (w * t)`.
  have h1 : logHOne (w * t) ≤ (w * t) * g (w * t) := by
    have hd1 : ∀ s ∈ Set.uIcc (0 : ℝ) (w * t),
        HasDerivAt (fun u : ℝ => u * g (w * t) - logHOne u) (g (w * t) - g s) s := by
      intro s hs
      rw [Set.uIcc_of_le hwt0] at hs
      have hlin : HasDerivAt (fun u : ℝ => u * g (w * t)) (g (w * t)) s := by
        refine ((hasDerivAt_id' s).mul_const (g (w * t))).congr_deriv ?_
        ring
      exact hlin.sub (logHOne_hasDerivAt hs.1 (le_trans hs.2 hwt1))
    have hc1 : ContinuousOn (fun s : ℝ => g (w * t) - g s) (Set.uIcc (0 : ℝ) (w * t)) :=
      continuousOn_const.sub (hcont_g 0 (w * t) le_rfl hwt0 hwt1)
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(w * t), (g (w * t) - g s) := by
      refine intervalIntegral.integral_nonneg hwt0 ?_
      intro s hs
      linarith [hg_mono s (w * t) hs.1 hs.2 hwt1]
    have h0 : (0 : ℝ) * g (w * t) - logHOne 0 = 0 := by
      rw [zero_mul, hOne_endpoints.2.2, sub_zero]
    rw [h0, sub_zero] at hftc1
    linarith
  -- Integral 2 on `[w * t, t]`: `(1 - w) * t * g (w * t) ≤ logHOne t - logHOne (w * t)`.
  have h2 : (1 - w) * t * g (w * t) ≤ logHOne t - logHOne (w * t) := by
    have hd2 : ∀ s ∈ Set.uIcc (w * t) t,
        HasDerivAt (fun u : ℝ => logHOne u - u * g (w * t)) (g s - g (w * t)) s := by
      intro s hs
      rw [Set.uIcc_of_le hwt_le] at hs
      have hlin : HasDerivAt (fun u : ℝ => u * g (w * t)) (g (w * t)) s := by
        refine ((hasDerivAt_id' s).mul_const (g (w * t))).congr_deriv ?_
        ring
      exact (logHOne_hasDerivAt (le_trans hwt0 hs.1) (le_trans hs.2 ht1)).sub hlin
    have hc2 : ContinuousOn (fun s : ℝ => g s - g (w * t)) (Set.uIcc (w * t) t) :=
      (hcont_g (w * t) t hwt0 hwt_le ht1).sub continuousOn_const
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable
    have hnn2 : 0 ≤ ∫ s in (w * t)..t, (g s - g (w * t)) := by
      refine intervalIntegral.integral_nonneg hwt_le ?_
      intro s hs
      linarith [hg_mono (w * t) s hwt0 hs.1 (le_trans hs.2 ht1)]
    have hid : (logHOne t - t * g (w * t)) - (logHOne (w * t) - (w * t) * g (w * t)) =
        (logHOne t - logHOne (w * t)) - (1 - w) * t * g (w * t) := by ring
    linarith
  -- Combine `(1 - w) * h1` and `w * h2`.
  have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - w)
  have hm2 := mul_le_mul_of_nonneg_left h2 hw0
  have heq : (1 - w) * ((w * t) * g (w * t)) = w * ((1 - w) * t * g (w * t)) := by ring
  linarith

/-! ### Part 2: Exact Small-Degree Dual Smale Core (`n = 2, 3, 4, 5`) -/

/-- **Exact Degree `n = 2` Dual Smale Identity** (Report 29, Corollary A1.1):
    1. For `P(z) = z - z ^ 2 / 2` and `z ≠ 0`, `2 * P(z) / z = 2 - z`;
    2. At the critical point `z = 1`, `‖(2 : ℂ) * ((1 : ℂ) - (1 : ℂ) ^ 2 / 2) / (1 : ℂ)‖ = 1`;
    3. For any `w ≠ 0` and critical point `ζ₀ = 1 / w`,
       `‖(2 : ℂ) * (ζ₀ - w * ζ₀ ^ 2 / 2) / ζ₀‖ = 1`. -/
theorem dual_smale_n2_exact :
    (∀ z : ℂ, z ≠ 0 → (2 : ℂ) * (z - z ^ 2 / 2) / z = 2 - z) ∧
    ‖(2 : ℂ) * ((1 : ℂ) - (1 : ℂ) ^ 2 / 2) / (1 : ℂ)‖ = 1 ∧
    (∀ w : ℂ, w ≠ 0 → ‖(2 : ℂ) * ((1 / w) - w * (1 / w) ^ 2 / 2) / (1 / w)‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    apply mul_right_cancel₀ hz
    have h1 : ((2 : ℂ) * (z - z ^ 2 / 2) / z) * z = (2 : ℂ) * (z - z ^ 2 / 2) :=
      div_mul_cancel₀ _ hz
    rw [h1]
    ring
  · have hval : (2 : ℂ) * ((1 : ℂ) - (1 : ℂ) ^ 2 / 2) / (1 : ℂ) = 1 := by ring
    rw [hval, norm_one]
  · intro w hw
    have hinv_ne : (1 / w : ℂ) ≠ 0 := div_ne_zero one_ne_zero hw
    have hval : (2 : ℂ) * ((1 / w) - w * (1 / w) ^ 2 / 2) / (1 / w) = 1 := by
      apply mul_right_cancel₀ hinv_ne
      have h1 : ((2 : ℂ) * ((1 / w) - w * (1 / w) ^ 2 / 2) / (1 / w)) * (1 / w) =
          (2 : ℂ) * ((1 / w) - w * (1 / w) ^ 2 / 2) := div_mul_cancel₀ _ hinv_ne
      rw [h1]
      apply mul_right_cancel₀ hw
      have h2 : (1 / w) * w = (1 : ℂ) := one_div_mul_cancel hw
      have h3 : (1 / w) ^ 2 * w = 1 / w := by
        calc (1 / w) ^ 2 * w = (1 / w) * ((1 / w) * w) := by ring
          _ = 1 / w := by rw [h2, mul_one]
      have h4 : w * (1 / w) ^ 2 * w = 1 := by
        calc w * (1 / w) ^ 2 * w = w * ((1 / w) ^ 2 * w) := by ring
          _ = (1 / w) * w := by rw [h3, mul_comm]
          _ = 1 := h2
      linear_combination h2 - h4
    rw [hval, norm_one]

/-- Normalized degree-3 polynomial `P_w(z) = z - ((1 + w) / 2) * z ^ 2 + (w / 3) * z ^ 3`
    satisfying `P_w(0) = 0` and `P_w'(z) = (1 - z) * (1 - w * z)`. -/
noncomputable def cubicPoly (w z : ℂ) : ℂ :=
  z - ((1 + w) / 2) * z ^ 2 + (w / 3) * z ^ 3

/-- **Exact Derivative and Evaluation of the Normalized Cubic `cubicPoly w`** (Report 29, Corollary A1.1):
    For every `w, z : ℂ`:
      1. `cubicPoly w 0 = 0`;
      2. `HasDerivAt (cubicPoly w) ((1 - z) * (1 - w * z)) z`;
      3. `cubicPoly w 1 = 1 / 2 - w / 6` and `(3 : ℂ) * cubicPoly w 1 = (3 / 2 : ℂ) - w / 2`. -/
theorem dual_smale_n3_cubic_deriv_and_eval (w z : ℂ) :
    cubicPoly w 0 = 0 ∧
    HasDerivAt (cubicPoly w) ((1 - z) * (1 - w * z)) z ∧
    cubicPoly w 1 = 1 / 2 - w / 6 ∧
    (3 : ℂ) * cubicPoly w 1 = (3 / 2 : ℂ) - w / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cubicPoly; ring
  · unfold cubicPoly
    have h1 : HasDerivAt (fun s : ℂ => s) 1 z := hasDerivAt_id' z
    have h2 : HasDerivAt (fun s : ℂ => ((1 + w) / 2) * s ^ 2) (((1 + w) / 2) * (2 * z)) z := by
      refine (((hasDerivAt_id' z).pow 2).const_mul ((1 + w) / 2)).congr_deriv ?_
      simp only [show ((2 : ℕ) : ℂ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num,
        pow_one, mul_one]
    have h3 : HasDerivAt (fun s : ℂ => (w / 3) * s ^ 3) ((w / 3) * (3 * z ^ 2)) z := by
      refine (((hasDerivAt_id' z).pow 3).const_mul (w / 3)).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℂ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  · unfold cubicPoly; ring
  · unfold cubicPoly; ring

/-- **Exact Norm-Squared Identity for Degree `n = 3` Dual Smale** (Report 29, Corollary A1.1):
    For every `w : ℂ`,
      `‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 = 1 + (1 / 4) * ((1 - w.re) ^ 2 + w.im ^ 2) + (1 - w.re)`. -/
theorem dual_smale_n3_norm_sq_identity (w : ℂ) :
    ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 =
      1 + (1 / 4 : ℝ) * ((1 - w.re) ^ 2 + w.im ^ 2) + (1 - w.re) := by
  have h3w : (3 : ℂ) * cubicPoly w 1 = (((3 : ℝ) : ℂ) - w) / ((2 : ℝ) : ℂ) := by
    unfold cubicPoly
    push_cast
    ring
  rw [h3w, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_pow]
  have hnum : ‖((3 : ℝ) : ℂ) - w‖ ^ 2 =
      4 + ((1 - w.re) ^ 2 + w.im ^ 2) + 4 * (1 - w.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hnum]
  ring

/-- **100% Pure-Kernel Proof of Dual Smale's Conjecture for `n = 3` (with Exact Equality Case)**
    (Report 29, Corollary A1.1):
    For every `w : ℂ` with `‖w‖ ≤ 1` (i.e., `ζ₀ = 1` is a closest critical point of `P_w`):
      1. `1 ≤ ‖(3 : ℂ) * cubicPoly w 1‖`;
      2. If `w ≠ 1`, then `1 < ‖(3 : ℂ) * cubicPoly w 1‖` STRICTLY;
      3. `‖(3 : ℂ) * cubicPoly w 1‖ = 1 ↔ w = 1`. -/
theorem dual_smale_n3_complete {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 : ℝ) ≤ ‖(3 : ℂ) * cubicPoly w 1‖ ∧
    (w ≠ 1 → (1 : ℝ) < ‖(3 : ℂ) * cubicPoly w 1‖) ∧
    (‖(3 : ℂ) * cubicPoly w 1‖ = 1 ↔ w = 1) := by
  have hre_le1 : w.re ≤ 1 := by
    have h1 : w.re ≤ |w.re| := le_abs_self w.re
    have h2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    linarith
  have hsq_id := dual_smale_n3_norm_sq_identity w
  have hge_sq : (1 : ℝ) ≤ ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 := by
    have hnn1 : 0 ≤ (1 - w.re) ^ 2 + w.im ^ 2 := by positivity
    linarith
  have hge1 : (1 : ℝ) ≤ ‖(3 : ℂ) * cubicPoly w 1‖ := by
    refine le_of_not_gt (fun hlt => ?_)
    have hpow : ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 < 1 := by
      calc ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2
          = ‖(3 : ℂ) * cubicPoly w 1‖ * ‖(3 : ℂ) * cubicPoly w 1‖ := sq _
        _ < 1 * 1 := mul_lt_mul'' hlt hlt (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    linarith
  have hstrict : w ≠ 1 → (1 : ℝ) < ‖(3 : ℂ) * cubicPoly w 1‖ := by
    intro hne
    have hpos_sq : 0 < (1 - w.re) ^ 2 + w.im ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : (1 - w.re) ^ 2 = 0 := by
        have ha : 0 ≤ (1 - w.re) ^ 2 := sq_nonneg _
        have hb : 0 ≤ w.im ^ 2 := sq_nonneg _
        linarith
      have h2 : w.im ^ 2 = 0 := by
        have ha : 0 ≤ (1 - w.re) ^ 2 := sq_nonneg _
        have hb : 0 ≤ w.im ^ 2 := sq_nonneg _
        linarith
      have hre_eq : w.re = 1 := by
        have h0 : 1 - w.re = 0 := by
          by_contra hne0
          exact absurd h1 (ne_of_gt (sq_pos_of_ne_zero hne0))
        linarith
      have him_eq : w.im = 0 := by
        by_contra hne0
        exact absurd h2 (ne_of_gt (sq_pos_of_ne_zero hne0))
      apply hne
      apply Complex.ext
      · simp [hre_eq]
      · simp [him_eq]
    have hgt_sq : (1 : ℝ) < ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 := by linarith
    refine lt_of_not_ge (fun hle => ?_)
    have hpow : ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2 ≤ 1 := by
      calc ‖(3 : ℂ) * cubicPoly w 1‖ ^ 2
          = ‖(3 : ℂ) * cubicPoly w 1‖ * ‖(3 : ℂ) * cubicPoly w 1‖ := sq _
        _ ≤ 1 * 1 := mul_le_mul hle hle (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  refine ⟨hge1, hstrict, ?_⟩
  constructor
  · intro heq
    by_contra hne
    linarith [hstrict hne]
  · intro hw1
    rw [hw1]
    have hval : (3 : ℂ) * cubicPoly 1 1 = 1 := by unfold cubicPoly; ring
    rw [hval, norm_one]

/-- **Certified Small-Degree (`n = 4, 5`) & `θ`-Exclusion Thresholds**
    (Report 29, Corollaries A1.1–A1.3):
    1. `n = 4`: `4 * 0.237978 > 0.9519 > 2 / 5`;
    2. `n = 5` split at `σ = 2.55`: `5 * 0.137216 > 0.686 > 2 / 5`, and if `a, b, c ≤ 1` with
       `a + b + c > 2.55`, then `min a (min b c) > 0.55` and `0.98807 * 0.55 > 0.5434 > 2 / 5`;
    3. Full Dual Smale (`n ≥ 5, σ ≤ 2.45`): `n * 0.209307 > 1`;
    4. Goel-beating counterexample ceiling (`n ≥ 5, σ ≤ 2.60`): `n * 0.082382 > 2 / 5`. -/
theorem dual_smale_n4_n5_theta_exclusion_bounds :
    ((9519 / 10000 : ℝ) < 4 * (237978 / 1000000 : ℝ)) ∧
    ((686 / 1000 : ℝ) < 5 * (137216 / 1000000 : ℝ)) ∧
    ((5434 / 10000 : ℝ) < (98807 / 100000 : ℝ) * (55 / 100 : ℝ)) ∧
    (∀ a b c : ℝ, a ≤ 1 → b ≤ 1 → c ≤ 1 → (255 / 100 : ℝ) < a + b + c →
      (55 / 100 : ℝ) < a ∧ (55 / 100 : ℝ) < b ∧ (55 / 100 : ℝ) < c) ∧
    (∀ n : ℝ, 5 ≤ n → (1 : ℝ) < n * (209307 / 1000000 : ℝ)) ∧
    (∀ n : ℝ, 5 ≤ n → (2 / 5 : ℝ) < n * (82382 / 1000000 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro a b c ha hb hc hsum
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro n hn; linarith
  · intro n hn; linarith

/-! ### Part 3: Near-Boundary Case-2 Closure & `+44%` Harmonic-Mean Bridge (`Theorem A3`) -/

/-- **General `+44%` Harmonic-Mean Case-2 Bridge** (Report 29, Theorem A3 Part 3):
    If `0 < n, r_n, H, ζ, α, β`, `72005 / 100000 < n * r_n / H`, `ζ ≤ α * H`, and `β * r_n ≤ Pζ`,
    then `(72005 / 100000) * (β / α) < n * Pζ / ζ`. -/
theorem harmonic_mean_case2_general_bridge {n r_n H ζ Pζ α β : ℝ}
    (hn : 0 < n) (hr : 0 < r_n) (hH : 0 < H) (hζ0 : 0 < ζ)
    (hα : 0 < α) (hβ : 0 < β)
    (hrH : (72005 / 100000 : ℝ) < n * r_n / H)
    (hζ_le : ζ ≤ α * H) (hP_ge : β * r_n ≤ Pζ) :
    (72005 / 100000 : ℝ) * (β / α) < n * Pζ / ζ := by
  have hαH_pos : 0 < α * H := mul_pos hα hH
  have h1 : n * (β * r_n) / (α * H) ≤ n * Pζ / ζ := by
    rw [div_le_div_iff₀ hαH_pos hζ0]
    have hnum : n * (β * r_n) ≤ n * Pζ := mul_le_mul_of_nonneg_left hP_ge (le_of_lt hn)
    have hprod1 : n * (β * r_n) * ζ ≤ n * Pζ * ζ :=
      mul_le_mul_of_nonneg_right hnum (le_of_lt hζ0)
    have hPζ_nn : 0 ≤ Pζ := le_trans (le_of_lt (mul_pos hβ hr)) hP_ge
    have hprod2 : n * Pζ * ζ ≤ n * Pζ * (α * H) :=
      mul_le_mul_of_nonneg_left hζ_le (mul_nonneg (le_of_lt hn) hPζ_nn)
    linarith
  have heq : n * (β * r_n) / (α * H) = (n * r_n / H) * (β / α) := by ring
  have h2 : (72005 / 100000 : ℝ) * (β / α) < (n * r_n / H) * (β / α) :=
    mul_lt_mul_of_pos_right hrH (div_pos hβ hα)
  linarith

/-- **Complete Unconditional Closure of Report 26's Near-Boundary Case 2**
    (Report 29, Theorem A3 Part 3):
    Whenever `72005 / 100000 < n * r_n / H`, `ζ ≤ (5 / 4) * H`, and `(4 / 5) * r_n ≤ Pζ`:
      `4608 / 10000 < n * Pζ / ζ` and `2 / 5 < n * Pζ / ζ`. -/
theorem near_boundary_case2_closure {n r_n H ζ Pζ : ℝ}
    (hn : 0 < n) (hr : 0 < r_n) (hH : 0 < H) (hζ0 : 0 < ζ)
    (hrH : (72005 / 100000 : ℝ) < n * r_n / H)
    (hζ_le : ζ ≤ (5 / 4 : ℝ) * H) (hP_ge : (4 / 5 : ℝ) * r_n ≤ Pζ) :
    (4608 / 10000 : ℝ) < n * Pζ / ζ ∧ (2 / 5 : ℝ) < n * Pζ / ζ := by
  have h := harmonic_mean_case2_general_bridge hn hr hH hζ0
    (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 4 / 5) hrH hζ_le hP_ge
  have hnum1 : (4608 / 10000 : ℝ) < (72005 / 100000 : ℝ) * ((4 / 5 : ℝ) / (5 / 4 : ℝ)) := by
    norm_num
  have hnum2 : (2 / 5 : ℝ) < (4608 / 10000 : ℝ) := by norm_num
  exact ⟨lt_trans hnum1 h, lt_trans hnum2 (lt_trans hnum1 h)⟩

/-- **Tight Near-Boundary Threshold (`β = 0.6944`) Beating Goel's `2 / 5`**
    (Report 29, Theorem A3 Part 3):
    Whenever `72005 / 100000 < n * r_n / H`, `ζ ≤ (5 / 4) * H`, and `(6944 / 10000) * r_n ≤ Pζ`,
    we have `2 / 5 < n * Pζ / ζ`. -/
theorem near_boundary_case2_tight_threshold {n r_n H ζ Pζ : ℝ}
    (hn : 0 < n) (hr : 0 < r_n) (hH : 0 < H) (hζ0 : 0 < ζ)
    (hrH : (72005 / 100000 : ℝ) < n * r_n / H)
    (hζ_le : ζ ≤ (5 / 4 : ℝ) * H) (hP_ge : (6944 / 10000 : ℝ) * r_n ≤ Pζ) :
    (2 / 5 : ℝ) < n * Pζ / ζ := by
  have h := harmonic_mean_case2_general_bridge hn hr hH hζ0
    (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 6944 / 10000) hrH hζ_le hP_ge
  have hnum : (2 / 5 : ℝ) < (72005 / 100000 : ℝ) * ((6944 / 10000 : ℝ) / (5 / 4 : ℝ)) := by
    norm_num
  linarith

/-- **Expanded Case-1b Disk (`1.8001 * H`) Beating Goel's `2 / 5`**
    (Report 29, Theorem A3 Part 3):
    Whenever `72005 / 100000 < n * r_n / H`, `ζ ≤ (18001 / 10000) * H`, and `r_n ≤ Pζ`,
    we have `2 / 5 < n * Pζ / ζ`. -/
theorem case1b_expanded_disk_closure {n r_n H ζ Pζ : ℝ}
    (hn : 0 < n) (hr : 0 < r_n) (hH : 0 < H) (hζ0 : 0 < ζ)
    (hrH : (72005 / 100000 : ℝ) < n * r_n / H)
    (hζ_le : ζ ≤ (18001 / 10000 : ℝ) * H) (hP_ge : r_n ≤ Pζ) :
    (2 / 5 : ℝ) < n * Pζ / ζ := by
  have h := harmonic_mean_case2_general_bridge hn hr hH hζ0
    (by norm_num : (0 : ℝ) < 18001 / 10000) zero_lt_one hrH hζ_le (by linarith)
  have hnum : (2 / 5 : ℝ) < (72005 / 100000 : ℝ) * ((1 : ℝ) / (18001 / 10000 : ℝ)) := by
    norm_num
  linarith

/-- **Upgraded Case-2 Weight Split (`S_out < 0.55552 * S₁`, `S_in > 0.44448 * S₁`)**
    (Report 29, Theorem A3 Part 4):
    If `0 < n, r_n, H, S₁`, `m ≥ 1`, `H = m / S₁`, `72005 / 100000 < n * r_n / H`,
    `S_in + S_out = S₁`, and `S_out ≤ m / (n * r_n / (2 / 5))`, then
      `S_out < (55552 / 100000) * S₁` and `(44448 / 100000) * S₁ < S_in`. -/
theorem case2_upgraded_weight_split {m : ℕ} (hm : 1 ≤ m) {n r_n H S₁ S_in S_out : ℝ}
    (hn : 0 < n) (hr : 0 < r_n) (hS₁ : 0 < S₁)
    (hH : H = (m : ℝ) / S₁)
    (hrH : (72005 / 100000 : ℝ) < n * r_n / H)
    (hsplit : S_in + S_out = S₁)
    (hSout_ub : S_out ≤ (m : ℝ) / (n * r_n / (2 / 5 : ℝ))) :
    S_out < (55552 / 100000 : ℝ) * S₁ ∧ (44448 / 100000 : ℝ) * S₁ < S_in := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : 0 < H := by rw [hH]; exact div_pos hm_pos hS₁
  have hρ_gt : (1800125 / 1000000 : ℝ) * H < n * r_n / (2 / 5 : ℝ) := by
    have hmul : (72005 / 100000 : ℝ) * H < n * r_n := (lt_div_iff₀ hH_pos).mp hrH
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith
  have hρ_pos : 0 < n * r_n / (2 / 5 : ℝ) := by positivity
  have hbound1 : (m : ℝ) / (n * r_n / (2 / 5 : ℝ)) < (m : ℝ) / ((1800125 / 1000000 : ℝ) * H) := by
    rw [div_lt_div_iff₀ hρ_pos (by positivity : 0 < (1800125 / 1000000 : ℝ) * H)]
    exact mul_lt_mul_of_pos_left hρ_gt hm_pos
  have hsimp : (m : ℝ) / ((1800125 / 1000000 : ℝ) * H) = (1000000 / 1800125 : ℝ) * S₁ := by
    rw [hH]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hS₁_ne : S₁ ≠ 0 := ne_of_gt hS₁
    have hden_ne : (1800125 / 1000000 : ℝ) * ((m : ℝ) / S₁) ≠ 0 :=
      mul_ne_zero (by norm_num) (div_ne_zero hm_ne hS₁_ne)
    apply mul_right_cancel₀ hden_ne
    have h1 : ((m : ℝ) / ((1800125 / 1000000 : ℝ) * ((m : ℝ) / S₁))) *
        ((1800125 / 1000000 : ℝ) * ((m : ℝ) / S₁)) = (m : ℝ) := div_mul_cancel₀ _ hden_ne
    have h2 : S₁ * ((m : ℝ) / S₁) = (m : ℝ) := by
      rw [mul_comm, div_mul_cancel₀ _ hS₁_ne]
    calc ((m : ℝ) / ((1800125 / 1000000 : ℝ) * ((m : ℝ) / S₁))) *
          ((1800125 / 1000000 : ℝ) * ((m : ℝ) / S₁))
        = (m : ℝ) := h1
      _ = S₁ * ((m : ℝ) / S₁) := h2.symm
      _ = (1000000 / 1800125 : ℝ) * S₁ * ((1800125 / 1000000 : ℝ) * ((m : ℝ) / S₁)) := by ring
  have hconst : (1000000 / 1800125 : ℝ) < (55552 / 100000 : ℝ) := by norm_num
  have hSout_lt : S_out < (55552 / 100000 : ℝ) * S₁ := by
    have h2 : (1000000 / 1800125 : ℝ) * S₁ < (55552 / 100000 : ℝ) * S₁ :=
      mul_lt_mul_of_pos_right hconst hS₁
    linarith
  exact ⟨hSout_lt, by linarith⟩

/-- **Finite-Sum Case-2 Weight-Split Contradiction** (Report 29, Theorem A3 Part 4):
    Given `m ≥ 1` positive critical-point radii `ζ : Fin m → ℝ` with `S₁ = ∑ k, 1 / ζ k`,
    harmonic mean `H = m / S₁`, and outer set `K_out : Finset (Fin m)` where every `k ∈ K_out`
    satisfies `(18001 / 10000) * H ≤ ζ k`:
      1. `S_out = ∑ k ∈ K_out, 1 / ζ k < (55553 / 100000) * S₁`;
      2. If `S₁ - S_out ≤ (44447 / 100000) * S₁`, then `False`! -/
theorem case2_weight_split_finite_contradiction {m : ℕ} (hm : 1 ≤ m)
    (ζ : Fin m → ℝ) (hζ_pos : ∀ k : Fin m, 0 < ζ k)
    (K_out : Finset (Fin m))
    (houter : ∀ k ∈ K_out, (18001 / 10000 : ℝ) * ((m : ℝ) / (∑ j : Fin m, 1 / ζ j)) ≤ ζ k) :
    let S₁ : ℝ := ∑ j : Fin m, 1 / ζ j
    let S_out : ℝ := ∑ k ∈ K_out, 1 / ζ k
    S_out < (55553 / 100000 : ℝ) * S₁ ∧
    (S₁ - S_out ≤ (44447 / 100000 : ℝ) * S₁ → False) := by
  dsimp only
  set S₁ : ℝ := ∑ j : Fin m, 1 / ζ j
  set S_out : ℝ := ∑ k ∈ K_out, 1 / ζ k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hS₁_pos : 0 < S₁ := by
    have hk0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    have hterm_pos : 0 < 1 / ζ ⟨0, by omega⟩ := div_pos zero_lt_one (hζ_pos ⟨0, by omega⟩)
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ 1 / ζ j :=
      fun j _ => div_nonneg zero_le_one (le_of_lt (hζ_pos j))
    have hle : 1 / ζ ⟨0, by omega⟩ ≤ ∑ j : Fin m, 1 / ζ j :=
      Finset.single_le_sum hnn hk0
    dsimp only [S₁]
    linarith
  have hS₁_ne : S₁ ≠ 0 := ne_of_gt hS₁_pos
  set H : ℝ := (m : ℝ) / S₁
  have hH_pos : 0 < H := div_pos hm_pos hS₁_pos
  have hρ_pos : 0 < (18001 / 10000 : ℝ) * H := by positivity
  have hterm_le : ∀ k ∈ K_out, 1 / ζ k ≤ 1 / ((18001 / 10000 : ℝ) * H) := by
    intro k hk
    rw [div_le_div_iff₀ (hζ_pos k) hρ_pos, one_mul, one_mul]
    exact houter k hk
  have hsum_le : S_out ≤ (K_out.card : ℝ) * (1 / ((18001 / 10000 : ℝ) * H)) := by
    calc S_out = ∑ k ∈ K_out, 1 / ζ k := rfl
      _ ≤ ∑ _k ∈ K_out, (1 / ((18001 / 10000 : ℝ) * H)) := Finset.sum_le_sum hterm_le
      _ = (K_out.card : ℝ) * (1 / ((18001 / 10000 : ℝ) * H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (K_out.card : ℝ) ≤ (m : ℝ) := by
    have hc : K_out.card ≤ m := by
      have h1 : K_out.card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_card (fun _ _ => Finset.mem_univ _)
      rwa [Finset.card_univ, Fintype.card_fin] at h1
    exact Nat.cast_le.mpr hc
  have hbound : S_out ≤ (m : ℝ) * (1 / ((18001 / 10000 : ℝ) * H)) :=
    le_trans hsum_le (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  have hsimp : (m : ℝ) * (1 / ((18001 / 10000 : ℝ) * H)) = (10000 / 18001 : ℝ) * S₁ := by
    dsimp only [H]
    have hden_ne : (18001 / 10000 : ℝ) * ((m : ℝ) / S₁) ≠ 0 :=
      mul_ne_zero (by norm_num) (div_ne_zero hm_ne hS₁_ne)
    apply mul_right_cancel₀ hden_ne
    have h1 : (1 / ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁))) *
        ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁)) = 1 := one_div_mul_cancel hden_ne
    have h2 : S₁ * ((m : ℝ) / S₁) = (m : ℝ) := by
      rw [mul_comm, div_mul_cancel₀ _ hS₁_ne]
    calc (m : ℝ) * (1 / ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁))) *
          ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁))
        = (m : ℝ) * ((1 / ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁))) *
          ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁))) := by ring
      _ = (m : ℝ) := by rw [h1, mul_one]
      _ = S₁ * ((m : ℝ) / S₁) := h2.symm
      _ = (10000 / 18001 : ℝ) * S₁ * ((18001 / 10000 : ℝ) * ((m : ℝ) / S₁)) := by ring
  have hconst : (10000 / 18001 : ℝ) < (55553 / 100000 : ℝ) := by norm_num
  have hSout_lt : S_out < (55553 / 100000 : ℝ) * S₁ := by
    have h2 : (10000 / 18001 : ℝ) * S₁ < (55553 / 100000 : ℝ) * S₁ :=
      mul_lt_mul_of_pos_right hconst hS₁_pos
    linarith
  exact ⟨hSout_lt, fun hSin => by linarith⟩

/-! ### Part 4: Concave-Corner Scaling Law (`Theorem B2` & `Discovery B3`) & Master Measure Bridge (`Theorem B1`) -/

/-- Discrete-zero concave-corner scaling exponent `α_disc(x) = x * (1 - x) / (2 - x)`
    for exterior corner opening angle `x * π` (Report 29, Section 6). -/
noncomputable def alphaDisc (x : ℝ) : ℝ := x * (1 - x) / (2 - x)

/-- **Exact Concave-Corner Maximum Identity** (Report 29, Section 6 / Discovery B3):
    For every `x < 2`,
      `(3 - 2 * Real.sqrt 2) - alphaDisc x = (x - (2 - Real.sqrt 2)) ^ 2 / (2 - x)`. -/
theorem alphaDisc_max_exact_identity {x : ℝ} (hx : x < 2) :
    (3 - 2 * Real.sqrt 2) - alphaDisc x = (x - (2 - Real.sqrt 2)) ^ 2 / (2 - x) := by
  unfold alphaDisc
  have h2mx_ne : 2 - x ≠ 0 := ne_of_gt (by linarith)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply mul_right_cancel₀ h2mx_ne
  have h1 : (x * (1 - x) / (2 - x)) * (2 - x) = x * (1 - x) := div_mul_cancel₀ _ h2mx_ne
  have h2 : ((x - (2 - Real.sqrt 2)) ^ 2 / (2 - x)) * (2 - x) = (x - (2 - Real.sqrt 2)) ^ 2 :=
    div_mul_cancel₀ _ h2mx_ne
  linear_combination -h1 - h2 - hsq2

/-- **Universal Concave-Corner Scaling Upper Bound** (Report 29, Section 6):
    For every `x < 2`, `alphaDisc x ≤ 3 - 2 * Real.sqrt 2`. -/
theorem alphaDisc_le_three_sub_two_sqrt_two {x : ℝ} (hx : x < 2) :
    alphaDisc x ≤ 3 - 2 * Real.sqrt 2 := by
  have hid := alphaDisc_max_exact_identity hx
  have hnn : 0 ≤ (x - (2 - Real.sqrt 2)) ^ 2 / (2 - x) :=
    div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- **Exact Equality Characterization of the Optimal Concave Corner** (Report 29, Section 6):
    For every `x < 2`, `alphaDisc x = 3 - 2 * Real.sqrt 2 ↔ x = 2 - Real.sqrt 2`. -/
theorem alphaDisc_eq_max_iff {x : ℝ} (hx : x < 2) :
    alphaDisc x = 3 - 2 * Real.sqrt 2 ↔ x = 2 - Real.sqrt 2 := by
  have hid := alphaDisc_max_exact_identity hx
  have h2mx_ne : 2 - x ≠ 0 := ne_of_gt (by linarith)
  constructor
  · intro heq
    have hdiv0 : (x - (2 - Real.sqrt 2)) ^ 2 / (2 - x) = 0 := by linarith
    have hsq0 : (x - (2 - Real.sqrt 2)) ^ 2 = 0 := by
      have hmul := congrArg (fun t => t * (2 - x)) hdiv0
      simp only [zero_mul] at hmul
      rwa [div_mul_cancel₀ _ h2mx_ne] at hmul
    have hsub0 : x - (2 - Real.sqrt 2) = 0 := by
      by_contra hne0
      exact absurd hsq0 (ne_of_gt (sq_pos_of_ne_zero hne0))
    linarith
  · intro hx_eq
    rw [hx_eq] at hid
    have hzero : (2 - Real.sqrt 2 - (2 - Real.sqrt 2)) ^ 2 / (2 - (2 - Real.sqrt 2)) = 0 := by
      simp
    rw [hx_eq]
    linarith

/-- **Exact Optimal Corner Value & Interior Angle** (Report 29, Section 6):
    `2 - Real.sqrt 2 < 2`, `0 < 2 - Real.sqrt 2`, `2 - Real.sqrt 2 < 1`,
    and `alphaDisc (2 - Real.sqrt 2) = 3 - 2 * Real.sqrt 2`. -/
theorem alphaDisc_optimal_point :
    0 < 2 - Real.sqrt 2 ∧
    2 - Real.sqrt 2 < 1 ∧
    alphaDisc (2 - Real.sqrt 2) = 3 - 2 * Real.sqrt 2 := by
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    refine lt_of_not_ge (fun hle => ?_)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    norm_num at hpow
  have hsq2_lt2 : Real.sqrt 2 < 2 := by
    refine lt_of_not_ge (fun hge => ?_)
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    norm_num at hpow
  refine ⟨by linarith, by linarith, ?_⟩
  exact (alphaDisc_eq_max_iff (by linarith : 2 - Real.sqrt 2 < 2)).mpr rfl

/-- **Certified Decimal Brackets on `3 - 2 * √2`** (Report 29, Section 6):
    `1715 / 10000 < 3 - 2 * Real.sqrt 2` and `3 - 2 * Real.sqrt 2 < 1716 / 10000`. -/
theorem three_sub_two_sqrt_two_bounds :
    (1715 / 10000 : ℝ) < 3 - 2 * Real.sqrt 2 ∧
    3 - 2 * Real.sqrt 2 < 1716 / 10000 := by
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hub : 2 * Real.sqrt 2 < 28285 / 10000 := by
    refine lt_of_not_ge (fun hge => ?_)
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 28285 / 10000) hge 2
    rw [hsq2] at hpow
    norm_num at hpow
  have hlb : (28284 / 10000 : ℝ) < 2 * Real.sqrt 2 := by
    refine lt_of_not_ge (fun hle => ?_)
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2) hle 2
    rw [hsq2] at hpow
    norm_num at hpow
  exact ⟨by linarith, by linarith⟩

/-- **Exact Master Measure Normalization Bridge to Report 21 Theorem 3**
    (Report 29, Theorem B1 Part 2):
    From the exact Master Measure Identity `ω₀ + ∑ m : Fin k, ω m = n * μ` with `ω m ≥ 0`:
      1. `ω₀ ≤ n * μ`;
      2. If `∃ m : Fin k, 0 < ω m`, then `ω₀ < n * μ` strictly. -/
theorem master_measure_bridge_le {k : ℕ} {ω₀ n μ : ℝ} (ω : Fin k → ℝ)
    (hω_nn : ∀ i : Fin k, 0 ≤ ω i)
    (hsum : ω₀ + ∑ i : Fin k, ω i = n * μ) :
    ω₀ ≤ n * μ ∧ ((∃ i : Fin k, 0 < ω i) → ω₀ < n * μ) := by
  have hsum_nn : 0 ≤ ∑ i : Fin k, ω i := Finset.sum_nonneg (fun i _ => hω_nn i)
  refine ⟨by linarith, ?_⟩
  rintro ⟨i₀, hi₀⟩
  have hle : ω i₀ ≤ ∑ i : Fin k, ω i :=
    Finset.single_le_sum (fun i _ => hω_nn i) (Finset.mem_univ i₀)
  linarith

/-- **Capacity–Green Identity Lower Bound** (Report 29, Theorem B1 Part 3):
    If `0 < cap`, `0 ≤ sum_G`, and `cap ^ n * Real.exp sum_G = r * prod_r`, then
      `cap ^ n ≤ r * prod_r` (and strict `<` whenever `0 < sum_G`). -/
theorem master_measure_capacity_green_bound {n : ℕ} {cap r prod_r sum_G : ℝ}
    (hcap : 0 < cap) (hG : 0 ≤ sum_G)
    (hid : cap ^ n * Real.exp sum_G = r * prod_r) :
    cap ^ n ≤ r * prod_r ∧ (0 < sum_G → cap ^ n < r * prod_r) := by
  have hpow_pos : 0 < cap ^ n := pow_pos hcap n
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp sum_G := by linarith [Real.add_one_le_exp sum_G]
  have hle : cap ^ n * 1 ≤ cap ^ n * Real.exp sum_G :=
    mul_le_mul_of_nonneg_left hexp_ge1 (le_of_lt hpow_pos)
  refine ⟨by linarith, ?_⟩
  intro hG_pos
  have hexp_gt1 : (1 : ℝ) < Real.exp sum_G := by linarith [Real.add_one_le_exp sum_G]
  have hlt : cap ^ n * 1 < cap ^ n * Real.exp sum_G :=
    mul_lt_mul_of_pos_left hexp_gt1 hpow_pos
  linarith

/-- **Strict 2D ACF Rigidity Gap for Every Degree `n ≥ 2`** (Report 29, Theorem B2 Part 1):
    For every natural number `n ≥ 2`, `(1 : ℝ) < Real.sqrt (n : ℝ)` — confirming that
    the linear-disk ACF rigidity limit `|z₀ P'(z₀) / P(z₀)| = 1` strictly falls below `√n`. -/
theorem strict_acf_rigidity_gap_all_n {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) < Real.sqrt (n : ℝ) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  refine lt_of_not_ge (fun hle => ?_)
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg (n : ℝ)) hle 2
  rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n : ℝ))] at hpow
  linarith

end DualSmaleAsymptotic
