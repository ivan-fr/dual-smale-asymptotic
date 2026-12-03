/-
  DualSmaleAsymptotic/SuperCrusherCore.lean

  Pure-kernel Lean 4.36.0 formalization of the Wave-9 N₀-Super-Crusher
  (Report 25, Theorems 1'', 2'', Lemma 3A, Lemma 3B, Theorems 4'', 5'', and 6''):
    1. Exact-Exponential Rouché Lock 3 (`Theorem 1''`):
         - Tightened 3-squaring FTC bound `Real.log 2 < 6932 / 10000`.
         - Parameters `roucheS = 9995 / 10000`, `roucheEps1 = 4 / 10000`, `roucheC0 = 1001 / 1000`,
           exact product `(roucheS - roucheEps1) * roucheC0 = 10000991 / 10000000 > 1`.
         - Sharpened Lock-3 radius `r0Wave9 (1/2) (1/2) = 32032 / 1000 = 32.032`.
         - Exact exponential-path cancellation identity (both `ℝ` and `ℂ`):
             `exp (-μ * (-log (1 - μ * w) / μ)) * (1 / (1 - μ * w)) = 1`.
         - Self-contained `Real.log 2000 < 7602 / 1000`, near-origin `Ψ`-error bound `< 0.000390`,
           Rouché perturbation bound `s * (exp 0.000390 - 1) < ε₁`, and `N_Lock3(0.5, 0.5) < 7.8e7`.
    2. Scale-Invariant ZERO-LOG 2D ACF & 2-Line Exact AM–GM `ℓ₂`-Elimination (`Theorem 2''`):
         - Exact algebraic rewrite:
             `(2 * θ - 1) ^ 2 / (θ * (1 - θ)) + x / θ = (1 + x) * ((1 - θ) / θ) + θ / (1 - θ) + x - 2`.
         - AM–GM lower bound `2 * √(1 + x) + x - 2 ≤ (2 * θ - 1) ^ 2 / (θ * (1 - θ)) + x / θ`.
         - Strict monotonicity of `x ↦ 2 * √(1 + x) + x - 2` on `[0, ∞)`.
         - Exact quadratic lower bound `2 * x - x ^ 2 / 4 ≤ 2 * √(1 + x) + x - 2` on `[0, 8]`
           via the exact quartic identity `4 * (1 + x) - (2 + x - x ^ 2 / 4) ^ 2 = x ^ 3 * (8 - x) / 16`.
         - Minimum-Principle `τ`-derivative positivity `227 / 1000 < 1 + τ * (1 + 2 * log (s / τ))`.
         - Exact closed-form ZERO-LOG subinterval integral
             `∫ s in a..b, 4 / (s * (s ^ 2 + C)) = (2 / C) * log (b ^ 2 * (a ^ 2 + C) / (a ^ 2 * (b ^ 2 + C)))`.
    3. Harmonic-`m₂` Coupling (`Lemma 3A`) & Cross-Term-Free Case-II Ridge (`Lemma 3B`):
         - 3-piece pointwise inequality `x ^ 2 - 1 ≤ (R + 1) * max (x - 1) 0 + (R - 1) * max (1 - x) 0`
           and complex form `x ^ 2 - y ^ 2 - 1 ≤ (R + 1) * max (x - 1) 0 + (R - 1) * max (1 - x) 0`.
         - Finite empirical-measure average bound `(1 / m) * ∑ ((w k) ^ 2).re ≤ 1 + 2 * R * Γ₀`.
         - Exact cross-term-free Case-II algebraic identity (both real and complex norm-squared forms).
         - Exact negative-ridge `y ^ 2` coefficient bound `≤ -(1 / 20) * S₂` (`S₂ ≥ 4 * R + 6, R ≥ 1`)
           and horizontal unimodality dominance for all `R ≥ 1.07`.
    4. 2nd-Order Step-1 `M₂₊` Cancellation (`Theorem 4''`):
         - Exact `M₂₊` cancellation: `M₂ * Δ_tilde ≤ Δ` and `1 / (n - 1) ≤ 0.90 * Δ_tilde`
           imply `M₂ / (n - 1) ≤ 0.90 * Δ`.
         - 2nd-order main-term lower bound `1 - M₂ / (n - 1) ≤ ‖1 - m₂ * (R ^ 2 / (n - 1))‖`.
         - Wave-9 `Δ`-margin: `1 < (1 + Δ) * (1 - 0.96 * Δ) - 0.02 * Δ` for `0 < Δ < 1 / 50`,
           plus the general 3-error-term version.
    5. Upgraded `O(R^4)` Lock 2 (`Theorem 5''`):
         - Self-contained `(1 / 2) * exp (2 / 3) < 974 / 1000` via 3-term alternating Taylor FTC.
         - Branch 1b exact constants `β R ^ 2 > 0.560` and `C_weier < 3`.
         - Branch 1b modulus decay `‖1 - t * u‖ ^ 2 ≤ 1 - 1.25 * t / R ^ 2` (`t ∈ [0, 1/4]`).
         - Branch 1b Weierstrass bound `3 * R ^ 4 * n / (n - 1) ^ 2 ≤ 0.02` and `N_Lock2(32.032) < 2.12e8`.
    6. Zero-Hypothesis Wave-9 Arithmetic Assembly Certificate (`Theorem 6''`):
         - `R₀ = 32.032`, `R₁_s = 6 * R₀ + 9 < 202`, `1184 < R₁_l < 1185`,
           `N_Lock3 < 7.8e7`, `N_Lock2 < 2.12e8`, `N_Lock1_alg < 1.1e12`,
           and `N_Lock1_exp(0.5, 0.5) < 4.7e12`.
-/

import DualSmaleAsymptotic.N0CrusherCore
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Auxiliary Self-Contained Exponential & Logarithm Helpers -/

/-- Degree-3 Taylor lower bound `1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x`
    for `x ≥ 0`, proved via iterated FTC. -/
private lemma sc_exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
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

/-- Alternating degree-3 Taylor lower bound `1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x)`
    for `x ≥ 0`, proved via iterated FTC. -/
private lemma sc_exp_neg_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h2 : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s))
          (Real.exp (-t) - (1 - t)) t := by
      intro t _
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := hneg.exp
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
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := hneg.exp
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

/-- Self-contained power rule `Real.log (x ^ k) = (k : ℝ) * Real.log x` for `x > 0`. -/
private lemma sc_log_pow_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log (x ^ k) = (k : ℝ) * Real.log x := by
  induction k with
  | zero => simp [Real.log_one]
  | succ k ih =>
    rw [pow_succ, Real.log_mul (ne_of_gt (pow_pos hx k)) (ne_of_gt hx), ih]
    push_cast
    ring

/-! ### Part 1: Exact-Exponential Rouché Lock 3 (`Theorem 1''`) -/

/-- Rouché disk radius `s = 0.9995` in Wave-9 Theorem 1''. -/
noncomputable def roucheS : ℝ := 9995 / 10000

/-- Rouché perturbation budget `ε₁ = 0.0004` in Wave-9 Theorem 1''. -/
noncomputable def roucheEps1 : ℝ := 4 / 10000

/-- Near-optimal Lock-3 constant `c₀ = 1.001` in Wave-9 Theorem 1''. -/
noncomputable def roucheC0 : ℝ := 1001 / 1000

/-- Sharpened Wave-9 Lock-3 radius `R₀(δ, η) = 1.001 * 4 ^ (1 / η) / δ`. -/
noncomputable def r0Wave9 (δ η : ℝ) : ℝ := roucheC0 * (4 : ℝ) ^ (1 / η) / δ

/-- Self-contained rational upper bound `Real.log 2 < 6932 / 10000`, proved via
    `sc_exp_taylor3_le` at `6932 / 80000` and 3 squarings (`2 < exp (6932 / 10000)`). -/
theorem log_two_lt_6932_div_10000 : Real.log 2 < 6932 / 10000 := by
  have hexp1 : (109051 / 100000 : ℝ) < Real.exp (6932 / 80000 : ℝ) := by
    have ht := sc_exp_taylor3_le (by norm_num : (0 : ℝ) ≤ 6932 / 80000)
    have hnum : (109051 / 100000 : ℝ) <
        1 + (6932 / 80000 : ℝ) + (6932 / 80000 : ℝ) ^ 2 / 2 + (6932 / 80000 : ℝ) ^ 3 / 6 := by
      norm_num
    linarith
  have hexp2 : (118921 / 100000 : ℝ) < Real.exp (2 * (6932 / 80000 : ℝ)) := by
    have hsq : (109051 / 100000 : ℝ) ^ 2 < (Real.exp (6932 / 80000 : ℝ)) ^ 2 := by
      calc (109051 / 100000 : ℝ) ^ 2 = (109051 / 100000 : ℝ) * (109051 / 100000 : ℝ) := sq _
        _ < Real.exp (6932 / 80000 : ℝ) * Real.exp (6932 / 80000 : ℝ) :=
            mul_lt_mul'' hexp1 hexp1 (by norm_num) (by norm_num)
        _ = (Real.exp (6932 / 80000 : ℝ)) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (118921 / 100000 : ℝ) < (109051 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : (6932 / 80000 : ℝ) + 6932 / 80000 = 2 * (6932 / 80000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp4 : (141422 / 100000 : ℝ) < Real.exp (4 * (6932 / 80000 : ℝ)) := by
    have hsq : (118921 / 100000 : ℝ) ^ 2 < (Real.exp (2 * (6932 / 80000 : ℝ))) ^ 2 := by
      calc (118921 / 100000 : ℝ) ^ 2 = (118921 / 100000 : ℝ) * (118921 / 100000 : ℝ) := sq _
        _ < Real.exp (2 * (6932 / 80000 : ℝ)) * Real.exp (2 * (6932 / 80000 : ℝ)) :=
            mul_lt_mul'' hexp2 hexp2 (by norm_num) (by norm_num)
        _ = (Real.exp (2 * (6932 / 80000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (141422 / 100000 : ℝ) < (118921 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : 2 * (6932 / 80000 : ℝ) + 2 * (6932 / 80000 : ℝ) = 4 * (6932 / 80000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp8 : (2 : ℝ) < Real.exp (6932 / 10000 : ℝ) := by
    have hsq : (141422 / 100000 : ℝ) ^ 2 < (Real.exp (4 * (6932 / 80000 : ℝ))) ^ 2 := by
      calc (141422 / 100000 : ℝ) ^ 2 = (141422 / 100000 : ℝ) * (141422 / 100000 : ℝ) := sq _
        _ < Real.exp (4 * (6932 / 80000 : ℝ)) * Real.exp (4 * (6932 / 80000 : ℝ)) :=
            mul_lt_mul'' hexp4 hexp4 (by norm_num) (by norm_num)
        _ = (Real.exp (4 * (6932 / 80000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (2 : ℝ) < (141422 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : 4 * (6932 / 80000 : ℝ) + 4 * (6932 / 80000 : ℝ) = 6932 / 10000 := by norm_num
    rw [harg] at hsq
    linarith
  refine lt_of_not_ge (fun hge => ?_)
  have hexp_le : Real.exp (6932 / 10000 : ℝ) ≤ 2 := by
    have h := Real.exp_le_exp.mpr hge
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- Exact Rouché Lock-3 product margin (Report 25, Theorem 1''):
    `roucheS - roucheEps1 = 0.9991` and `(roucheS - roucheEps1) * roucheC0 = 1.0000991 > 1`. -/
theorem rouche_lock3_margin_gt_one :
    roucheS - roucheEps1 = 9991 / 10000 ∧
    (roucheS - roucheEps1) * roucheC0 = 10000991 / 10000000 ∧
    (1 : ℝ) < (roucheS - roucheEps1) * roucheC0 := by
  unfold roucheS roucheEps1 roucheC0
  norm_num

/-- Exact evaluation of the Wave-9 Lock-3 radius `R₀(δ, η) = 1.001 * 4 ^ (1 / η) / δ`
    at `(δ, η) = (0.5, 0.5)`: `R₀(0.5, 0.5) = 32.032 = 4004 / 125`. -/
theorem r0_wave9_eval_half_half :
    r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 ∧
    r0Wave9 (1 / 2) (1 / 2) = 4004 / 125 := by
  unfold r0Wave9 roucheC0
  have hexp : (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_two]
  norm_num

/-- **Exact Exponential-Path Cancellation Identity on `ℝ`** (Report 25, Theorem 1'' line 58):
    For `μ ≠ 0` and `1 - μ * w > 0`,
      `Real.exp (-μ * (-Real.log (1 - μ * w) / μ)) * (1 / (1 - μ * w)) = 1`. -/
theorem rouche_lock3_path_identity_real {μ w : ℝ} (hμ : μ ≠ 0) (h1w : 0 < 1 - μ * w) :
    Real.exp (-μ * (-Real.log (1 - μ * w) / μ)) * (1 / (1 - μ * w)) = 1 := by
  have harg : -μ * (-Real.log (1 - μ * w) / μ) = Real.log (1 - μ * w) := by
    have h1 : (-Real.log (1 - μ * w) / μ) * μ = -Real.log (1 - μ * w) := div_mul_cancel₀ _ hμ
    linear_combination -h1
  rw [harg, Real.exp_log h1w, mul_comm, one_div_mul_cancel (ne_of_gt h1w)]

/-- **Exact Exponential-Path Cancellation Identity on `ℂ`** (Report 25, Theorem 1'' line 58):
    Along the conformal pullback ray `γ_φ(t) = -(1 / μ) * Complex.log (1 - μ * w)`,
    for `μ ≠ 0` and `1 - μ * w ≠ 0`:
      `Complex.exp (-μ * (-Complex.log (1 - μ * w) / μ)) * (1 / (1 - μ * w)) = 1`. -/
theorem rouche_lock3_path_identity_complex {μ w : ℂ} (hμ : μ ≠ 0) (h1w : (1 : ℂ) - μ * w ≠ 0) :
    Complex.exp (-μ * (-Complex.log (1 - μ * w) / μ)) * (1 / (1 - μ * w)) = 1 := by
  have harg : -μ * (-Complex.log (1 - μ * w) / μ) = Complex.log (1 - μ * w) := by
    have h1 : (-Complex.log (1 - μ * w) / μ) * μ = -Complex.log (1 - μ * w) := div_mul_cancel₀ _ hμ
    linear_combination -h1
  rw [harg, Complex.exp_log h1w, mul_comm, one_div_mul_cancel h1w]

/-- Self-contained upper bound on the Rouché domain radius `M_s = Real.log (1 / (1 - s)) = Real.log 2000`:
    `Real.log (2000 : ℝ) < 7602 / 1000`, proved via `sc_exp_taylor3_le` and 6 squarings. -/
theorem rouche_lock3_log_2000_bound : Real.log (2000 : ℝ) < 7602 / 1000 := by
  have hexp1 : (112611 / 100000 : ℝ) < Real.exp (7602 / 64000 : ℝ) := by
    have ht := sc_exp_taylor3_le (by norm_num : (0 : ℝ) ≤ 7602 / 64000)
    have hnum : (112611 / 100000 : ℝ) <
        1 + (7602 / 64000 : ℝ) + (7602 / 64000 : ℝ) ^ 2 / 2 + (7602 / 64000 : ℝ) ^ 3 / 6 := by
      norm_num
    linarith
  have hexp2 : (126812 / 100000 : ℝ) < Real.exp (2 * (7602 / 64000 : ℝ)) := by
    have hsq : (112611 / 100000 : ℝ) ^ 2 < (Real.exp (7602 / 64000 : ℝ)) ^ 2 := by
      calc (112611 / 100000 : ℝ) ^ 2 = (112611 / 100000 : ℝ) * (112611 / 100000 : ℝ) := sq _
        _ < Real.exp (7602 / 64000 : ℝ) * Real.exp (7602 / 64000 : ℝ) :=
            mul_lt_mul'' hexp1 hexp1 (by norm_num) (by norm_num)
        _ = (Real.exp (7602 / 64000 : ℝ)) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (126812 / 100000 : ℝ) < (112611 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : (7602 / 64000 : ℝ) + 7602 / 64000 = 2 * (7602 / 64000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp4 : (160812 / 100000 : ℝ) < Real.exp (4 * (7602 / 64000 : ℝ)) := by
    have hsq : (126812 / 100000 : ℝ) ^ 2 < (Real.exp (2 * (7602 / 64000 : ℝ))) ^ 2 := by
      calc (126812 / 100000 : ℝ) ^ 2 = (126812 / 100000 : ℝ) * (126812 / 100000 : ℝ) := sq _
        _ < Real.exp (2 * (7602 / 64000 : ℝ)) * Real.exp (2 * (7602 / 64000 : ℝ)) :=
            mul_lt_mul'' hexp2 hexp2 (by norm_num) (by norm_num)
        _ = (Real.exp (2 * (7602 / 64000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (160812 / 100000 : ℝ) < (126812 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : 2 * (7602 / 64000 : ℝ) + 2 * (7602 / 64000 : ℝ) = 4 * (7602 / 64000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp8 : (258604 / 100000 : ℝ) < Real.exp (8 * (7602 / 64000 : ℝ)) := by
    have hsq : (160812 / 100000 : ℝ) ^ 2 < (Real.exp (4 * (7602 / 64000 : ℝ))) ^ 2 := by
      calc (160812 / 100000 : ℝ) ^ 2 = (160812 / 100000 : ℝ) * (160812 / 100000 : ℝ) := sq _
        _ < Real.exp (4 * (7602 / 64000 : ℝ)) * Real.exp (4 * (7602 / 64000 : ℝ)) :=
            mul_lt_mul'' hexp4 hexp4 (by norm_num) (by norm_num)
        _ = (Real.exp (4 * (7602 / 64000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (258604 / 100000 : ℝ) < (160812 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : 4 * (7602 / 64000 : ℝ) + 4 * (7602 / 64000 : ℝ) = 8 * (7602 / 64000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp16 : (668760 / 100000 : ℝ) < Real.exp (16 * (7602 / 64000 : ℝ)) := by
    have hsq : (258604 / 100000 : ℝ) ^ 2 < (Real.exp (8 * (7602 / 64000 : ℝ))) ^ 2 := by
      calc (258604 / 100000 : ℝ) ^ 2 = (258604 / 100000 : ℝ) * (258604 / 100000 : ℝ) := sq _
        _ < Real.exp (8 * (7602 / 64000 : ℝ)) * Real.exp (8 * (7602 / 64000 : ℝ)) :=
            mul_lt_mul'' hexp8 hexp8 (by norm_num) (by norm_num)
        _ = (Real.exp (8 * (7602 / 64000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (668760 / 100000 : ℝ) < (258604 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : 8 * (7602 / 64000 : ℝ) + 8 * (7602 / 64000 : ℝ) = 16 * (7602 / 64000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp32 : (447239 / 10000 : ℝ) < Real.exp (32 * (7602 / 64000 : ℝ)) := by
    have hsq : (668760 / 100000 : ℝ) ^ 2 < (Real.exp (16 * (7602 / 64000 : ℝ))) ^ 2 := by
      calc (668760 / 100000 : ℝ) ^ 2 = (668760 / 100000 : ℝ) * (668760 / 100000 : ℝ) := sq _
        _ < Real.exp (16 * (7602 / 64000 : ℝ)) * Real.exp (16 * (7602 / 64000 : ℝ)) :=
            mul_lt_mul'' hexp16 hexp16 (by norm_num) (by norm_num)
        _ = (Real.exp (16 * (7602 / 64000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (447239 / 10000 : ℝ) < (668760 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : 16 * (7602 / 64000 : ℝ) + 16 * (7602 / 64000 : ℝ) = 32 * (7602 / 64000 : ℝ) := by ring
    rw [harg] at hsq
    linarith
  have hexp64 : (2000 : ℝ) < Real.exp (7602 / 1000 : ℝ) := by
    have hsq : (447239 / 10000 : ℝ) ^ 2 < (Real.exp (32 * (7602 / 64000 : ℝ))) ^ 2 := by
      calc (447239 / 10000 : ℝ) ^ 2 = (447239 / 10000 : ℝ) * (447239 / 10000 : ℝ) := sq _
        _ < Real.exp (32 * (7602 / 64000 : ℝ)) * Real.exp (32 * (7602 / 64000 : ℝ)) :=
            mul_lt_mul'' hexp32 hexp32 (by norm_num) (by norm_num)
        _ = (Real.exp (32 * (7602 / 64000 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (2000 : ℝ) < (447239 / 10000 : ℝ) ^ 2 := by norm_num
    have harg : 32 * (7602 / 64000 : ℝ) + 32 * (7602 / 64000 : ℝ) = 7602 / 1000 := by norm_num
    rw [harg] at hsq
    linarith
  refine lt_of_not_ge (fun hge => ?_)
  have hexp_le : Real.exp (7602 / 1000 : ℝ) ≤ 2000 := by
    have h := Real.exp_le_exp.mpr hge
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2000)] at h
  linarith

/-- **Rouché Lock-3 `Ψ`-Error & Boundary Perturbation Bound** (Report 25, Theorem 1'' lines 55–60):
    For `1 ≤ R₀`, `0 < M_s ≤ 7602 / 1000`, and `75000 * R₀ ^ 2 + 1000 ≤ n`:
      1. `R₀ * M_s / (n - 1) < 1 / 100`;
      2. `R₀ ^ 2 * M_s ^ 2 / (2 * (n - 1) * (1 - R₀ * M_s / (n - 1))) < 390 / 1000000`;
      3. `roucheS * (Real.exp (390 / 1000000 : ℝ) - 1) < roucheEps1`. -/
theorem rouche_lock3_psi_and_exp_perturbation {R₀ M_s n : ℝ}
    (hR₀ : 1 ≤ R₀) (hMs0 : 0 < M_s) (hMs_le : M_s ≤ 7602 / 1000)
    (hn : 75000 * R₀ ^ 2 + 1000 ≤ n) :
    R₀ * M_s / (n - 1) < 1 / 100 ∧
    R₀ ^ 2 * M_s ^ 2 / (2 * (n - 1) * (1 - R₀ * M_s / (n - 1))) < 390 / 1000000 ∧
    roucheS * (Real.exp (390 / 1000000 : ℝ) - 1) < roucheEps1 := by
  have hR₀2 : R₀ ≤ R₀ ^ 2 := by
    calc R₀ = R₀ * 1 := (mul_one R₀).symm
      _ ≤ R₀ * R₀ := mul_le_mul_of_nonneg_left hR₀ (by linarith)
      _ = R₀ ^ 2 := (sq R₀).symm
  have hR₀2_ge1 : (1 : ℝ) ≤ R₀ ^ 2 := le_trans hR₀ hR₀2
  have hnm1_ge : 75000 * R₀ ^ 2 + 999 ≤ n - 1 := by linarith
  have hnm1_pos : 0 < n - 1 := by linarith
  have hstep1 : R₀ * M_s / (n - 1) < 1 / 100 := by
    rw [div_lt_iff₀ hnm1_pos]
    have hmul : R₀ * M_s ≤ R₀ * (7602 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hMs_le (by linarith)
    linarith
  have h1m_gt : (99 / 100 : ℝ) < 1 - R₀ * M_s / (n - 1) := by linarith
  have hden_pos : 0 < 2 * (n - 1) * (1 - R₀ * M_s / (n - 1)) := by positivity
  have hstep2 : R₀ ^ 2 * M_s ^ 2 / (2 * (n - 1) * (1 - R₀ * M_s / (n - 1))) < 390 / 1000000 := by
    rw [div_lt_iff₀ hden_pos]
    have hMs2 : M_s ^ 2 ≤ (7602 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hMs0) hMs_le 2
    have hnum_le : R₀ ^ 2 * M_s ^ 2 ≤ R₀ ^ 2 * (7602 / 1000 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hMs2 (sq_nonneg R₀)
    have hden_ge : 2 * (75000 * R₀ ^ 2) * (99 / 100 : ℝ) < 2 * (n - 1) * (1 - R₀ * M_s / (n - 1)) := by
      have h1 : 2 * (75000 * R₀ ^ 2) < 2 * (n - 1) := by linarith
      exact mul_lt_mul'' h1 h1m_gt (by positivity) (by norm_num)
    have hmul_rhs : (390 / 1000000 : ℝ) * (2 * (75000 * R₀ ^ 2) * (99 / 100 : ℝ)) <
        (390 / 1000000 : ℝ) * (2 * (n - 1) * (1 - R₀ * M_s / (n - 1))) :=
      mul_lt_mul_of_pos_left hden_ge (by norm_num)
    have hconst : R₀ ^ 2 * (7602 / 1000 : ℝ) ^ 2 <
        (390 / 1000000 : ℝ) * (2 * (75000 * R₀ ^ 2) * (99 / 100 : ℝ)) := by
      have hc : (7602 / 1000 : ℝ) ^ 2 < (390 / 1000000 : ℝ) * (2 * 75000 * (99 / 100 : ℝ)) := by
        norm_num
      have hm := mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < R₀ ^ 2)
      have heq : R₀ ^ 2 * ((390 / 1000000 : ℝ) * (2 * 75000 * (99 / 100 : ℝ))) =
          (390 / 1000000 : ℝ) * (2 * (75000 * R₀ ^ 2) * (99 / 100 : ℝ)) := by ring
      linarith
    linarith
  have hstep3 : roucheS * (Real.exp (390 / 1000000 : ℝ) - 1) < roucheEps1 := by
    unfold roucheS roucheEps1
    have hneg := Real.add_one_le_exp (-(390 / 1000000 : ℝ))
    have hexp_le : Real.exp (390 / 1000000 : ℝ) ≤ 1 / (1 - (390 / 1000000 : ℝ)) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 390 / 1000000)]
      have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos (390 / 1000000 : ℝ)))
      have hid : Real.exp (390 / 1000000 : ℝ) * Real.exp (-(390 / 1000000 : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp [Real.exp_zero]
      rw [hid] at hmul
      linarith
    linarith
  exact ⟨hstep1, hstep2, hstep3⟩

/-- **Wave-9 Lock-3 Threshold at `(δ, η) = (0.5, 0.5)`** (Report 25, Theorem 1'' & Table 1):
    Both components of `N_Lock3(0.5, 0.5)` strictly lie below `7.8 × 10^7`:
      `75000 * R₀ ^ 2 + 1001 < 7.8 × 10^7` and
      `Real.log 4 / ((1 / 2) * Real.log ((roucheS - roucheEps1) * roucheC0)) + 3 < 7.8 × 10^7`. -/
theorem rouche_lock3_n_threshold_half_half :
    let R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
    75000 * R₀ ^ 2 + 1001 < 78 * (10 : ℝ) ^ 6 ∧
    Real.log 4 / ((1 / 2 : ℝ) * Real.log ((roucheS - roucheEps1) * roucheC0)) + 3 <
      78 * (10 : ℝ) ^ 6 := by
  dsimp only
  have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
  refine ⟨?_, ?_⟩
  · rw [hR₀]
    norm_num
  · rw [rouche_lock3_margin_gt_one.2.1]
    have hlog4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hlog4_lt : Real.log (4 : ℝ) < 13864 / 10000 := by
      linarith [log_two_lt_6932_div_10000]
    -- Lower bound `Real.log (10000991 / 10000000)` via `1 - 1/y ≤ log y` (`Real.add_one_le_exp (-log y)`).
    have hy_pos : (0 : ℝ) < 10000991 / 10000000 := by norm_num
    have hlog_ge : (99 / 1000000 : ℝ) < Real.log (10000991 / 10000000 : ℝ) := by
      have h := Real.add_one_le_exp (-Real.log (10000991 / 10000000 : ℝ))
      have hinv : Real.exp (-Real.log (10000991 / 10000000 : ℝ)) = 10000000 / 10000991 := by
        apply mul_right_cancel₀ (ne_of_gt hy_pos)
        have h1 : Real.exp (-Real.log (10000991 / 10000000 : ℝ)) * (10000991 / 10000000 : ℝ) = 1 := by
          calc Real.exp (-Real.log (10000991 / 10000000 : ℝ)) * (10000991 / 10000000 : ℝ)
              = Real.exp (-Real.log (10000991 / 10000000 : ℝ)) *
                  Real.exp (Real.log (10000991 / 10000000 : ℝ)) := by
                  rw [Real.exp_log hy_pos]
            _ = Real.exp (-Real.log (10000991 / 10000000 : ℝ) +
                  Real.log (10000991 / 10000000 : ℝ)) := (Real.exp_add _ _).symm
            _ = 1 := by simp [Real.exp_zero]
        have h2 : (10000000 / 10000991 : ℝ) * (10000991 / 10000000 : ℝ) = 1 := by norm_num
        linarith
      linarith
    have hden_pos : 0 < (1 / 2 : ℝ) * Real.log (10000991 / 10000000 : ℝ) := by linarith
    have hdiv_lt :
        Real.log 4 / ((1 / 2 : ℝ) * Real.log (10000991 / 10000000 : ℝ)) <
          (13864 / 10000 : ℝ) / ((1 / 2 : ℝ) * (99 / 1000000 : ℝ)) := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) * (99 / 1000000 : ℝ))]
      have h1 : Real.log 4 * ((1 / 2 : ℝ) * (99 / 1000000 : ℝ)) <
          (13864 / 10000 : ℝ) * ((1 / 2 : ℝ) * (99 / 1000000 : ℝ)) :=
        mul_lt_mul_of_pos_right hlog4_lt (by norm_num)
      have h2 : (13864 / 10000 : ℝ) * ((1 / 2 : ℝ) * (99 / 1000000 : ℝ)) <
          (13864 / 10000 : ℝ) * ((1 / 2 : ℝ) * Real.log (10000991 / 10000000 : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      linarith
    have hnum : (13864 / 10000 : ℝ) / ((1 / 2 : ℝ) * (99 / 1000000 : ℝ)) + 3 < 78 * (10 : ℝ) ^ 6 := by
      norm_num
    linarith

/-! ### Part 2: 2-Line Exact AM–GM `ℓ₂`-Elimination & ZERO-LOG 2D ACF (`Theorem 2''`) -/

/-- The exact AM–GM `ℓ₂`-elimination lower bound function `x ↦ 2 * √(1 + x) + x - 2`
    from Report 25, Theorem 2'' Eq. (3). -/
noncomputable def amgmL2Fun (x : ℝ) : ℝ := 2 * Real.sqrt (1 + x) + x - 2

/-- **2-Line Exact AM–GM `ℓ₂`-Elimination Algebraic Identity** (Report 25, Theorem 2'' Eq. (3)):
    For every `θ ∈ (0, 1)` and `x : ℝ`,
      `(2 * θ - 1) ^ 2 / (θ * (1 - θ)) + x / θ = (1 + x) * ((1 - θ) / θ) + θ / (1 - θ) + x - 2`. -/
theorem amgm_l2_elimination_identity {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    (2 * θ - 1) ^ 2 / (θ * (1 - θ)) + x / θ =
      (1 + x) * ((1 - θ) / θ) + θ / (1 - θ) + x - 2 := by
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
  have h1mθ_ne : 1 - θ ≠ 0 := ne_of_gt (by linarith)
  have hden_ne : θ * (1 - θ) ≠ 0 := mul_ne_zero hθ_ne h1mθ_ne
  apply mul_right_cancel₀ hden_ne
  have h1 : ((2 * θ - 1) ^ 2 / (θ * (1 - θ))) * (θ * (1 - θ)) = (2 * θ - 1) ^ 2 :=
    div_mul_cancel₀ _ hden_ne
  have h2 : (x / θ) * (θ * (1 - θ)) = x * (1 - θ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hθ_ne]
  have h3 : ((1 - θ) / θ) * (θ * (1 - θ)) = (1 - θ) ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ hθ_ne]
    ring
  have h4 : (θ / (1 - θ)) * (θ * (1 - θ)) = θ ^ 2 := by
    rw [mul_comm θ (1 - θ), ← mul_assoc, div_mul_cancel₀ _ h1mθ_ne]
    ring
  linear_combination h1 + h2 - (1 + x) * h3 - h4

/-- **2-Line Exact AM–GM `ℓ₂`-Elimination Lower Bound** (Report 25, Theorem 2'' Eq. (3)):
    For every `θ ∈ (0, 1)` and `x > 0`, eliminating the unknown arc fraction `θ = ℓ₂ / (2π)` yields
      `2 * Real.sqrt (1 + x) + x - 2 ≤ (2 * θ - 1) ^ 2 / (θ * (1 - θ)) + x / θ`. -/
theorem amgm_l2_elimination_lower_bound {θ x : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x) :
    2 * Real.sqrt (1 + x) + x - 2 ≤ (2 * θ - 1) ^ 2 / (θ * (1 - θ)) + x / θ := by
  rw [amgm_l2_elimination_identity hθ0 hθ1 x]
  set u : ℝ := (1 - θ) / θ
  have hu_pos : 0 < u := div_pos (by linarith) hθ0
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hinv_u : θ / (1 - θ) = 1 / u := by
    apply mul_right_cancel₀ hu_ne
    have h1 : (θ / (1 - θ)) * u = 1 := by
      dsimp only [u]
      have h1mθ_ne : 1 - θ ≠ 0 := ne_of_gt (by linarith)
      have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
      apply mul_right_cancel₀ (mul_ne_zero hθ_ne h1mθ_ne)
      have ha : (θ / (1 - θ)) * (1 - θ) = θ := div_mul_cancel₀ _ h1mθ_ne
      have hb : ((1 - θ) / θ) * θ = 1 - θ := div_mul_cancel₀ _ hθ_ne
      calc (θ / (1 - θ)) * ((1 - θ) / θ) * (θ * (1 - θ))
          = ((θ / (1 - θ)) * (1 - θ)) * (((1 - θ) / θ) * θ) := by ring
        _ = θ * (1 - θ) := by rw [ha, hb]
        _ = 1 * (θ * (1 - θ)) := by ring
    have h2 : (1 / u) * u = 1 := one_div_mul_cancel hu_ne
    linarith
  rw [hinv_u]
  have hsq_nn : 0 ≤ (Real.sqrt (1 + x) * u - 1) ^ 2 := sq_nonneg _
  have hsqrt_sq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hamgm : 2 * Real.sqrt (1 + x) ≤ (1 + x) * u + 1 / u := by
    apply le_of_mul_le_mul_right _ hu_pos
    have h1 : (1 / u) * u = 1 := one_div_mul_cancel hu_ne
    have hexp : (Real.sqrt (1 + x) * u - 1) ^ 2 =
        Real.sqrt (1 + x) ^ 2 * u ^ 2 - 2 * Real.sqrt (1 + x) * u + 1 := by ring
    rw [hsqrt_sq] at hexp
    have hrhs : ((1 + x) * u + 1 / u) * u = (1 + x) * u ^ 2 + 1 := by
      linear_combination h1
    linarith
  linarith

/-- Strict monotonicity of `amgmL2Fun x = 2 * √(1 + x) + x - 2` on `[0, ∞)`
    (Report 25, Theorem 2'' line 95). -/
theorem amgm_l2_lower_fun_strictMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    amgmL2Fun x < amgmL2Fun y := by
  unfold amgmL2Fun
  have hsqrt_lt : Real.sqrt (1 + x) < Real.sqrt (1 + y) := by
    refine lt_of_not_ge (fun hge => ?_)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at hpow
    linarith
  linarith

/-- **Exact Quadratic Lower Bound on `[0, 8]`** (Report 25, Theorem 2'' line 95):
    For every `x ∈ [0, 8]`,
      `2 * x - x ^ 2 / 4 ≤ 2 * Real.sqrt (1 + x) + x - 2`. -/
theorem amgm_l2_quadratic_lower_bound {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    2 * x - x ^ 2 / 4 ≤ 2 * Real.sqrt (1 + x) + x - 2 := by
  by_cases hneg : 2 + x - x ^ 2 / 4 ≤ 0
  · have hsqrt_nn : 0 ≤ Real.sqrt (1 + x) := Real.sqrt_nonneg _
    linarith
  · have hpos : 0 < 2 + x - x ^ 2 / 4 := lt_of_not_ge hneg
    have hdiff_nn : 0 ≤ x ^ 3 * (8 - x) / 16 := by
      have h1 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
      have h2 : 0 ≤ 8 - x := by linarith
      positivity
    have hsq_id :
        (2 * Real.sqrt (1 + x)) ^ 2 - (2 + x - x ^ 2 / 4) ^ 2 = x ^ 3 * (8 - x) / 16 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    have hle : 2 + x - x ^ 2 / 4 ≤ 2 * Real.sqrt (1 + x) := by
      refine le_of_not_gt (fun hgt => ?_)
      have hpow : (2 * Real.sqrt (1 + x)) ^ 2 < (2 + x - x ^ 2 / 4) ^ 2 := by
        calc (2 * Real.sqrt (1 + x)) ^ 2
            = (2 * Real.sqrt (1 + x)) * (2 * Real.sqrt (1 + x)) := sq _
          _ < (2 + x - x ^ 2 / 4) * (2 + x - x ^ 2 / 4) :=
              mul_lt_mul'' hgt hgt (by positivity) (by positivity)
          _ = (2 + x - x ^ 2 / 4) ^ 2 := (sq _).symm
      linarith
    linarith

/-- **Minimum-Principle `τ`-Derivative Positivity** (Report 25, Theorem 2'' line 91):
    For every `s ≥ 1` and `τ ∈ (0, 2]`,
      `227 / 1000 < 1 + τ * (1 + 2 * Real.log (s / τ))`,
    proving that the ZERO-LOG upper bound `S_bar(s, τ)` is strictly increasing in `τ`. -/
theorem min_principle_tau_deriv_pos {s τ : ℝ} (hs : 1 ≤ s) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2) :
    (227 / 1000 : ℝ) < 1 + τ * (1 + 2 * Real.log (s / τ)) := by
  have hratio : (1 / 2 : ℝ) ≤ s / τ := by
    rw [le_div_iff₀ hτ0]
    linarith
  have hlog_ge : -Real.log 2 ≤ Real.log (s / τ) := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hratio
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at hle
    exact hle
  have hbrack : -(3864 / 10000 : ℝ) < 1 + 2 * Real.log (s / τ) := by
    linarith [log_two_lt_6932_div_10000]
  have hmul1 : τ * (-(3864 / 10000 : ℝ)) < τ * (1 + 2 * Real.log (s / τ)) :=
    mul_lt_mul_of_pos_left hbrack hτ0
  have hmul2 : 2 * (-(3864 / 10000 : ℝ)) ≤ τ * (-(3864 / 10000 : ℝ)) := by linarith
  linarith

/-- **Exact Closed-Form ZERO-LOG Subinterval Integral** (Report 25, Theorem 2'' line 98):
    For `0 < a ≤ b` and `0 < C`:
      `∫ s in a..b, 4 / (s * (s ^ 2 + C)) = (2 / C) * Real.log (b ^ 2 * (a ^ 2 + C) / (a ^ 2 * (b ^ 2 + C)))`. -/
theorem zero_log_univ_interval_integral {a b C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) :
    ∫ s in a..b, (4 : ℝ) / (s * (s ^ 2 + C)) =
      (2 / C) * Real.log (b ^ 2 * (a ^ 2 + C) / (a ^ 2 * (b ^ 2 + C))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let F : ℝ → ℝ := fun s => (2 / C) * (Real.log (s ^ 2) - Real.log (s ^ 2 + C))
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F ((4 : ℝ) / (s * (s ^ 2 + C))) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    have hden_pos : 0 < s ^ 2 + C := by positivity
    have hden_ne : s ^ 2 + C ≠ 0 := ne_of_gt hden_pos
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      refine ((hasDerivAt_id' s).pow 2).congr_deriv ?_
      simp
    have hsqC : HasDerivAt (fun x : ℝ => x ^ 2 + C) (2 * s) s :=
      (hsq.add (hasDerivAt_const s C)).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2)) ((s ^ 2)⁻¹ * (2 * s)) s := by
      have h := (Real.hasDerivAt_log hs2_ne).comp s hsq
      exact h
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + C)) ((s ^ 2 + C)⁻¹ * (2 * s)) s := by
      have h := (Real.hasDerivAt_log hden_ne).comp s hsqC
      exact h
    refine ((hlog1.sub hlog2).const_mul (2 / C)).congr_deriv ?_
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hprod_ne : C * s ^ 2 * (s ^ 2 + C) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hC_ne hs2_ne) hden_ne
    apply mul_right_cancel₀ hprod_ne
    have h1 : (2 / C) * C = 2 := div_mul_cancel₀ _ hC_ne
    have h2 : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ hs2_ne
    have h3 : (s ^ 2 + C)⁻¹ * (s ^ 2 + C) = 1 := inv_mul_cancel₀ hden_ne
    have h4 : ((4 : ℝ) / (s * (s ^ 2 + C))) * (s * (s ^ 2 + C)) = 4 :=
      div_mul_cancel₀ _ (mul_ne_zero hs_ne hden_ne)
    have ht1 : (2 / C) * ((s ^ 2)⁻¹ * (2 * s)) * (C * s ^ 2 * (s ^ 2 + C)) =
        4 * s * (s ^ 2 + C) := by
      calc (2 / C) * ((s ^ 2)⁻¹ * (2 * s)) * (C * s ^ 2 * (s ^ 2 + C))
          = ((2 / C) * C) * ((s ^ 2)⁻¹ * s ^ 2) * (2 * s * (s ^ 2 + C)) := by ring
        _ = 2 * 1 * (2 * s * (s ^ 2 + C)) := by rw [h1, h2]
        _ = 4 * s * (s ^ 2 + C) := by ring
    have ht2 : (2 / C) * ((s ^ 2 + C)⁻¹ * (2 * s)) * (C * s ^ 2 * (s ^ 2 + C)) =
        4 * s ^ 3 := by
      calc (2 / C) * ((s ^ 2 + C)⁻¹ * (2 * s)) * (C * s ^ 2 * (s ^ 2 + C))
          = ((2 / C) * C) * ((s ^ 2 + C)⁻¹ * (s ^ 2 + C)) * (2 * s ^ 3) := by ring
        _ = 2 * 1 * (2 * s ^ 3) := by rw [h1, h3]
        _ = 4 * s ^ 3 := by ring
    have hrhs : ((4 : ℝ) / (s * (s ^ 2 + C))) * (C * s ^ 2 * (s ^ 2 + C)) = 4 * C * s := by
      calc ((4 : ℝ) / (s * (s ^ 2 + C))) * (C * s ^ 2 * (s ^ 2 + C))
          = (((4 : ℝ) / (s * (s ^ 2 + C))) * (s * (s ^ 2 + C))) * (C * s) := by ring
        _ = 4 * (C * s) := by rw [h4]
        _ = 4 * C * s := by ring
    linear_combination ht1 - ht2 - hrhs
  have hcont : ContinuousOn (fun s : ℝ => (4 : ℝ) / (s * (s ^ 2 + C))) (Set.uIcc a b) := by
    refine continuousOn_const.div
      (continuousOn_id.mul ((continuousOn_id.pow 2).add continuousOn_const)) ?_
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    exact ne_of_gt (mul_pos hs_pos (by positivity : 0 < s ^ 2 + C))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
  have hb2_ne : b ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hb)
  have haC_ne : a ^ 2 + C ≠ 0 := ne_of_gt (by positivity : 0 < a ^ 2 + C)
  have hbC_ne : b ^ 2 + C ≠ 0 := ne_of_gt (by positivity : 0 < b ^ 2 + C)
  rw [Real.log_div (mul_ne_zero hb2_ne haC_ne) (mul_ne_zero ha2_ne hbC_ne),
    Real.log_mul hb2_ne haC_ne, Real.log_mul ha2_ne hbC_ne]
  dsimp only [F]
  ring

/-! ### Part 3: Harmonic-`m₂` Coupling (`Lemma 3A`) & Cross-Term-Free Case-II Ridge (`Lemma 3B`) -/

/-- **Harmonic-`m₂` Pointwise Real Inequality** (Report 25, Lemma 3A):
    For `R ≥ 1` and `x ∈ [-R, R]`,
      `x ^ 2 - 1 ≤ (R + 1) * max (x - 1) 0 + (R - 1) * max (1 - x) 0`. -/
theorem harmonic_m2_pointwise_real {R x : ℝ} (hR : 1 ≤ R) (hx_lo : -R ≤ x) (hx_hi : x ≤ R) :
    x ^ 2 - 1 ≤ (R + 1) * max (x - 1) 0 + (R - 1) * max (1 - x) 0 := by
  by_cases h1 : 1 ≤ x
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ x - 1), max_eq_right (by linarith : 1 - x ≤ 0)]
    have hprod : 0 ≤ (x - 1) * (R - x) := mul_nonneg (by linarith) (by linarith)
    have hid : (R + 1) * (x - 1) + (R - 1) * 0 - (x ^ 2 - 1) = (x - 1) * (R - x) := by ring
    linarith
  · rw [max_eq_right (by linarith : x - 1 ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ 1 - x)]
    by_cases h2 : -1 ≤ x
    · have hx2_le : x ^ 2 - 1 ≤ 0 := by
        have h := mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) (by linarith : (0 : ℝ) ≤ 1 - x)
        linarith [show (x + 1) * (1 - x) = 1 - x ^ 2 by ring]
      have hrhs_nn : 0 ≤ (R - 1) * (1 - x) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have hprod : 0 ≤ (1 - x) * (R + x) := mul_nonneg (by linarith) (by linarith)
      have hid : (R + 1) * 0 + (R - 1) * (1 - x) - (x ^ 2 - 1) = (1 - x) * (R + x) := by ring
      linarith

/-- **Harmonic-`m₂` Pointwise Complex Inequality** (Report 25, Lemma 3A):
    Dropping `-y ^ 2 ≤ 0` gives, for `R ≥ 1`, `x ∈ [-R, R]`, and any `y : ℝ`:
      `x ^ 2 - y ^ 2 - 1 ≤ (R + 1) * max (x - 1) 0 + (R - 1) * max (1 - x) 0`. -/
theorem harmonic_m2_pointwise_complex {R x : ℝ} (y : ℝ)
    (hR : 1 ≤ R) (hx_lo : -R ≤ x) (hx_hi : x ≤ R) :
    x ^ 2 - y ^ 2 - 1 ≤ (R + 1) * max (x - 1) 0 + (R - 1) * max (1 - x) 0 := by
  have h := harmonic_m2_pointwise_real hR hx_lo hx_hi
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  linarith

/-- **Harmonic-`m₂` Coupling for Finite Empirical Measures** (Report 25, Lemma 3A):
    If `m ≥ 1`, `R ≥ 1`, `∀ k : Fin m, -R ≤ (w k).re ∧ (w k).re ≤ R`, and the positive/negative
    one-sided real excesses both equal `Γ₀`, then
      `(1 / m) * ∑ k : Fin m, ((w k) ^ 2).re ≤ 1 + 2 * R * Γ₀`. -/
theorem harmonic_m2_finite_avg_bound {m : ℕ} (hm : 1 ≤ m) {R Γ₀ : ℝ} (hR : 1 ≤ R)
    (w : Fin m → ℂ)
    (hre : ∀ k : Fin m, -R ≤ (w k).re ∧ (w k).re ≤ R)
    (hΓ_pos : (1 / (m : ℝ)) * (∑ k : Fin m, max ((w k).re - 1) 0) = Γ₀)
    (hΓ_neg : (1 / (m : ℝ)) * (∑ k : Fin m, max (1 - (w k).re) 0) = Γ₀) :
    (1 / (m : ℝ)) * (∑ k : Fin m, ((w k) ^ 2).re) ≤ 1 + 2 * R * Γ₀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hpt : ∀ k : Fin m,
      ((w k) ^ 2).re - 1 ≤
        (R + 1) * max ((w k).re - 1) 0 + (R - 1) * max (1 - (w k).re) 0 := by
    intro k
    have hsq_re : ((w k) ^ 2).re = (w k).re ^ 2 - (w k).im ^ 2 := by
      rw [sq (w k), Complex.mul_re]
      ring
    rw [hsq_re]
    exact harmonic_m2_pointwise_complex (w k).im hR (hre k).1 (hre k).2
  have hsum :
      ∑ k : Fin m, (((w k) ^ 2).re - 1) ≤
        ∑ k : Fin m, ((R + 1) * max ((w k).re - 1) 0 + (R - 1) * max (1 - (w k).re) 0) :=
    Finset.sum_le_sum (fun k _ => hpt k)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have havg := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hm_pos))
  have hm_cancel : (1 / (m : ℝ)) * (m : ℝ) = 1 := one_div_mul_cancel hm_ne
  have hlhs : (1 / (m : ℝ)) * ((∑ k : Fin m, ((w k) ^ 2).re) - (m : ℝ)) =
      (1 / (m : ℝ)) * (∑ k : Fin m, ((w k) ^ 2).re) - 1 := by
    linear_combination -hm_cancel
  have hrhs :
      (1 / (m : ℝ)) * ((R + 1) * ∑ k : Fin m, max ((w k).re - 1) 0 +
        (R - 1) * ∑ k : Fin m, max (1 - (w k).re) 0) = 2 * R * Γ₀ := by
    linear_combination (R + 1) * hΓ_pos + (R - 1) * hΓ_neg
  linarith

/-- **Exact Cross-Term-Free Case-II Algebraic Identity** (Report 25, Lemma 3B line 134):
    Zero `xw * yw * x0 * y` cross term:
      `(1 - xw * x0 + yw * y) ^ 2 + (xw * y + yw * x0) ^ 2 =
        (1 + yw * y) ^ 2 - 2 * xw * x0 + (xw ^ 2 + yw ^ 2) * x0 ^ 2 + xw ^ 2 * y ^ 2`. -/
theorem case2_cross_term_free_identity (xw yw x0 y : ℝ) :
    (1 - xw * x0 + yw * y) ^ 2 + (xw * y + yw * x0) ^ 2 =
      (1 + yw * y) ^ 2 - 2 * xw * x0 + (xw ^ 2 + yw ^ 2) * x0 ^ 2 + xw ^ 2 * y ^ 2 := by
  ring

/-- Complex norm-squared form of the cross-term-free Case-II identity (Report 25, Lemma 3B):
    `‖1 - (xw + i yw) * (x0 + i y)‖ ^ 2 = (1 + yw * y) ^ 2 - 2 * xw * x0 + (xw ^ 2 + yw ^ 2) * x0 ^ 2 + xw ^ 2 * y ^ 2`. -/
theorem case2_cross_term_free_complex (xw yw x0 y : ℝ) :
    ‖(1 : ℂ) - (⟨xw, yw⟩ : ℂ) * (⟨x0, y⟩ : ℂ)‖ ^ 2 =
      (1 + yw * y) ^ 2 - 2 * xw * x0 + (xw ^ 2 + yw ^ 2) * x0 ^ 2 + xw ^ 2 * y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im]
  ring

/-- **Exact Negative-Ridge `y ^ 2` Coefficient Inequality** (Report 25, Lemma 3B line 136–137):
    Whenever `R ≥ 1` and `S₂ ≥ 4 * R + 6` (from `S₂ > (2 / 3) * (6 * R + 9)`):
      `-(18 / 49) * (S₂ - (1 + 0.2 * R)) + (18 / 25) * (1 + 0.2 * R) ≤ -(1 / 20) * S₂`. -/
theorem case2_negative_ridge_y2_coeff {R S₂ : ℝ} (hR : 1 ≤ R) (hS₂ : 4 * R + 6 ≤ S₂) :
    -(18 / 49 : ℝ) * (S₂ - (1 + (2 / 10 : ℝ) * R)) + (18 / 25 : ℝ) * (1 + (2 / 10 : ℝ) * R) ≤
      -(1 / 20 : ℝ) * S₂ := by
  linarith

/-- **Case-II Horizontal Unimodality Dominance** (Report 25, Lemma 3B line 132):
    For all `R ≥ 1.07` (with `Γ₀ ≤ 0.10`, `inv_+ = 36/49`, `inv_- = 36/25`),
      `(10 / 3) * (36 / 25) * (1 + 0.2 * R) < (6 * R + 9) * (36 / 49 - (36 / 25) * 0.10)`. -/
theorem case2_unimodality_dominance {R : ℝ} (hR : 107 / 100 ≤ R) :
    (10 / 3 : ℝ) * (36 / 25 : ℝ) * (1 + (2 / 10 : ℝ) * R) <
      (6 * R + 9) * ((36 / 49 : ℝ) - (36 / 25 : ℝ) * (1 / 10 : ℝ)) := by
  linarith

/-! ### Part 4: 2nd-Order Step-1 `M₂₊` Cancellation (`Theorem 4''`) -/

/-- **Exact `M₂₊` Cancellation** (Report 25, Theorem 4'' line 167):
    If `0 ≤ M₂`, `M₂ * Δ_tilde ≤ Δ`, and `1 / (n - 1) ≤ 0.90 * Δ_tilde`, then
      `M₂ / (n - 1) ≤ 0.90 * Δ` (`R ^ 2` / `M₂₊` cancels identically!). -/
theorem step1_m2_cancellation_bound {M₂ Δ Δ_tilde n : ℝ}
    (hM₂ : 0 ≤ M₂) (hΔ : M₂ * Δ_tilde ≤ Δ)
    (hn : 1 / (n - 1) ≤ (90 / 100 : ℝ) * Δ_tilde) :
    M₂ / (n - 1) ≤ (90 / 100 : ℝ) * Δ := by
  have hmul := mul_le_mul_of_nonneg_left hn hM₂
  have hlhs : M₂ * (1 / (n - 1)) = M₂ / (n - 1) := by ring
  have hrhs : M₂ * ((90 / 100 : ℝ) * Δ_tilde) = (90 / 100 : ℝ) * (M₂ * Δ_tilde) := by ring
  linarith

/-- **2nd-Order Step-1 Main Term Lower Bound** (Report 25, Theorem 4'' line 164):
    For `1 < n` and `R ^ 2 * m₂.re ≤ M₂`,
      `1 - M₂ / (n - 1) ≤ ‖(1 : ℂ) - m₂ * ((R ^ 2 / (n - 1) : ℝ) : ℂ)‖`. -/
theorem step1_second_order_main_term_ge {n R M₂ : ℝ} {m₂ : ℂ}
    (hn : 1 < n) (hm₂ : R ^ 2 * m₂.re ≤ M₂) :
    1 - M₂ / (n - 1) ≤ ‖(1 : ℂ) - m₂ * ((R ^ 2 / (n - 1) : ℝ) : ℂ)‖ := by
  have hnm1_pos : 0 < n - 1 := by linarith
  have hre_le : ((1 : ℂ) - m₂ * ((R ^ 2 / (n - 1) : ℝ) : ℂ)).re ≤
      ‖(1 : ℂ) - m₂ * ((R ^ 2 / (n - 1) : ℝ) : ℂ)‖ :=
    (abs_le.mp (Complex.abs_re_le_norm _)).2
  have hre_eq : ((1 : ℂ) - m₂ * ((R ^ 2 / (n - 1) : ℝ) : ℂ)).re =
      1 - (R ^ 2 * m₂.re) / (n - 1) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdiv : (R ^ 2 * m₂.re) / (n - 1) ≤ M₂ / (n - 1) :=
    div_le_div_of_nonneg_right hm₂ (le_of_lt hnm1_pos)
  linarith

/-- **Wave-9 Step-1 `Δ`-Margin** (Report 25, Theorem 4'' line 167):
    For `0 < Δ < 1 / 50`, `(1 + Δ) * (1 - 0.96 * Δ) - 0.02 * Δ > 1`. -/
theorem step1_wave9_delta_margin {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1 / 50) :
    (1 : ℝ) < (1 + Δ) * (1 - (96 / 100 : ℝ) * Δ) - (2 / 100 : ℝ) * Δ := by
  have hquad : 0 < Δ * ((2 / 100 : ℝ) - (96 / 100 : ℝ) * Δ) := mul_pos hΔ0 (by linarith)
  have hid : (1 + Δ) * (1 - (96 / 100 : ℝ) * Δ) - (2 / 100 : ℝ) * Δ =
      1 + Δ * ((2 / 100 : ℝ) - (96 / 100 : ℝ) * Δ) := by ring
  linarith

/-- **Wave-9 General 3-Error-Term Step-1 Margin** (Report 25, Theorem 4''):
    For `0 < Δ < 1 / 50`, `e₁ ≤ 0.90 * Δ`, `e₂ ≤ 0.06 * Δ`, and `e₃ ≤ 0.02 * Δ`,
      `1 < (1 + Δ) * (1 - e₁ - e₂) - e₃`. -/
theorem step1_wave9_general_margin {Δ e₁ e₂ e₃ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1 / 50)
    (he₁ : e₁ ≤ (90 / 100 : ℝ) * Δ)
    (he₂ : e₂ ≤ (6 / 100 : ℝ) * Δ)
    (he₃ : e₃ ≤ (2 / 100 : ℝ) * Δ) :
    (1 : ℝ) < (1 + Δ) * (1 - e₁ - e₂) - e₃ := by
  have hsub : 1 - (96 / 100 : ℝ) * Δ ≤ 1 - e₁ - e₂ := by linarith
  have hmul : (1 + Δ) * (1 - (96 / 100 : ℝ) * Δ) ≤ (1 + Δ) * (1 - e₁ - e₂) :=
    mul_le_mul_of_nonneg_left hsub (by linarith)
  have hbase := step1_wave9_delta_margin hΔ0 hΔ1
  linarith

/-! ### Part 5: Upgraded `O(R^4)` Lock 2 (`Theorem 5''`) -/

/-- Self-contained rational bound `(1 / 2) * Real.exp (2 / 3) < 974 / 1000` for
    Lock 2 Branch 1b (Report 25, Theorem 5'' line 174), proved via
    `sc_exp_neg_taylor3_le` at `1 / 12` and 3 squarings (`0.51338 < exp (-2 / 3)`). -/
theorem lock2_branch1b_c0_bound : (1 / 2 : ℝ) * Real.exp (2 / 3 : ℝ) < 974 / 1000 := by
  have hexp1 : (92004 / 100000 : ℝ) < Real.exp (-(1 / 12 : ℝ)) := by
    have ht := sc_exp_neg_taylor3_le (by norm_num : (0 : ℝ) ≤ 1 / 12)
    have hnum : (92004 / 100000 : ℝ) <
        1 - (1 / 12 : ℝ) + (1 / 12 : ℝ) ^ 2 / 2 - (1 / 12 : ℝ) ^ 3 / 6 := by
      norm_num
    linarith
  have hexp2 : (84647 / 100000 : ℝ) < Real.exp (-(2 / 12 : ℝ)) := by
    have hsq : (92004 / 100000 : ℝ) ^ 2 < (Real.exp (-(1 / 12 : ℝ))) ^ 2 := by
      calc (92004 / 100000 : ℝ) ^ 2 = (92004 / 100000 : ℝ) * (92004 / 100000 : ℝ) := sq _
        _ < Real.exp (-(1 / 12 : ℝ)) * Real.exp (-(1 / 12 : ℝ)) :=
            mul_lt_mul'' hexp1 hexp1 (by norm_num) (by norm_num)
        _ = (Real.exp (-(1 / 12 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (84647 / 100000 : ℝ) < (92004 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : -(1 / 12 : ℝ) + -(1 / 12 : ℝ) = -(2 / 12 : ℝ) := by norm_num
    rw [harg] at hsq
    linarith
  have hexp4 : (71651 / 100000 : ℝ) < Real.exp (-(4 / 12 : ℝ)) := by
    have hsq : (84647 / 100000 : ℝ) ^ 2 < (Real.exp (-(2 / 12 : ℝ))) ^ 2 := by
      calc (84647 / 100000 : ℝ) ^ 2 = (84647 / 100000 : ℝ) * (84647 / 100000 : ℝ) := sq _
        _ < Real.exp (-(2 / 12 : ℝ)) * Real.exp (-(2 / 12 : ℝ)) :=
            mul_lt_mul'' hexp2 hexp2 (by norm_num) (by norm_num)
        _ = (Real.exp (-(2 / 12 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (71651 / 100000 : ℝ) < (84647 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : -(2 / 12 : ℝ) + -(2 / 12 : ℝ) = -(4 / 12 : ℝ) := by norm_num
    rw [harg] at hsq
    linarith
  have hexp8 : (51338 / 100000 : ℝ) < Real.exp (-(2 / 3 : ℝ)) := by
    have hsq : (71651 / 100000 : ℝ) ^ 2 < (Real.exp (-(4 / 12 : ℝ))) ^ 2 := by
      calc (71651 / 100000 : ℝ) ^ 2 = (71651 / 100000 : ℝ) * (71651 / 100000 : ℝ) := sq _
        _ < Real.exp (-(4 / 12 : ℝ)) * Real.exp (-(4 / 12 : ℝ)) :=
            mul_lt_mul'' hexp4 hexp4 (by norm_num) (by norm_num)
        _ = (Real.exp (-(4 / 12 : ℝ))) ^ 2 := (sq _).symm
    rw [sq (Real.exp _), ← Real.exp_add] at hsq
    have hnum : (51338 / 100000 : ℝ) < (71651 / 100000 : ℝ) ^ 2 := by norm_num
    have harg : -(4 / 12 : ℝ) + -(4 / 12 : ℝ) = -(2 / 3 : ℝ) := by norm_num
    rw [harg] at hsq
    linarith
  have hprod : Real.exp (2 / 3 : ℝ) * Real.exp (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp [Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hexp8 (Real.exp_pos (2 / 3 : ℝ))
  rw [hprod] at hmul
  linarith

/-- **Lock 2 Branch 1b Constants** (Report 25, Theorem 5'' line 174):
    With `C₀ = (1 / 2) * exp (2 / 3)` and `βR2 = 0.625 - C₀ * 0.15 * 0.25 / (9 / 16)`:
      `560 / 1000 < βR2` and `C_weier = 2 * C₀ * 0.15 / ((9 / 16) * βR2 ^ 3) < 3`. -/
theorem lock2_branch1b_beta_and_cweier :
    let C₀ : ℝ := (1 / 2 : ℝ) * Real.exp (2 / 3 : ℝ)
    let βR2 : ℝ := (625 / 1000 : ℝ) - C₀ * (15 / 100 : ℝ) * (1 / 4 : ℝ) / (9 / 16 : ℝ)
    (560 / 1000 : ℝ) < βR2 ∧
    2 * C₀ * (15 / 100 : ℝ) / ((9 / 16 : ℝ) * βR2 ^ 3) < 3 := by
  dsimp only
  set C₀ : ℝ := (1 / 2 : ℝ) * Real.exp (2 / 3 : ℝ)
  set βR2 : ℝ := (625 / 1000 : ℝ) - C₀ * (15 / 100 : ℝ) * (1 / 4 : ℝ) / (9 / 16 : ℝ)
  have hC₀_lt : C₀ < 974 / 1000 := lock2_branch1b_c0_bound
  have hβ_gt : (560 / 1000 : ℝ) < βR2 := by
    dsimp only [βR2]
    linarith
  have hβ_pos : 0 < βR2 := by linarith
  refine ⟨hβ_gt, ?_⟩
  have hden_pos : 0 < (9 / 16 : ℝ) * βR2 ^ 3 := by positivity
  rw [div_lt_iff₀ hden_pos]
  have hβ3 : (560 / 1000 : ℝ) ^ 3 < βR2 ^ 3 := by
    have h2 : (560 / 1000 : ℝ) ^ 2 < βR2 ^ 2 := by
      calc (560 / 1000 : ℝ) ^ 2 = (560 / 1000 : ℝ) * (560 / 1000 : ℝ) := sq _
        _ < βR2 * βR2 := mul_lt_mul'' hβ_gt hβ_gt (by norm_num) (by norm_num)
        _ = βR2 ^ 2 := (sq _).symm
    calc (560 / 1000 : ℝ) ^ 3 = (560 / 1000 : ℝ) ^ 2 * (560 / 1000 : ℝ) := by ring
      _ < βR2 ^ 2 * βR2 := mul_lt_mul'' h2 hβ_gt (by norm_num) (by norm_num)
      _ = βR2 ^ 3 := by ring
  have hnum_lt : 2 * C₀ * (15 / 100 : ℝ) < 2 * (974 / 1000 : ℝ) * (15 / 100 : ℝ) := by linarith
  have hrhs_gt : 3 * ((9 / 16 : ℝ) * (560 / 1000 : ℝ) ^ 3) < 3 * ((9 / 16 : ℝ) * βR2 ^ 3) := by
    linarith
  have hconst : 2 * (974 / 1000 : ℝ) * (15 / 100 : ℝ) <
      3 * ((9 / 16 : ℝ) * (560 / 1000 : ℝ) ^ 3) := by norm_num
  linarith

/-- **Lock 2 Branch 1b Modulus Decay** (Report 25, Theorem 5'' line 174):
    For `t ∈ [0, 1 / 4]`, `R > 0`, `Re(u) ≥ (3 / 4) / R ^ 2`, and `‖u‖ = 1 / R`:
      `‖(1 : ℂ) - (t : ℂ) * u‖ ^ 2 ≤ 1 - (125 / 100) * t / R ^ 2`. -/
theorem lock2_branch1b_modulus_decay {t R : ℝ} {u : ℂ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hR : 0 < R)
    (hu_re : (3 / 4 : ℝ) / R ^ 2 ≤ u.re) (hu_norm : ‖u‖ = 1 / R) :
    ‖(1 : ℂ) - (t : ℂ) * u‖ ^ 2 ≤ 1 - (125 / 100 : ℝ) * t / R ^ 2 := by
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  have hR2_ne : R ^ 2 ≠ 0 := ne_of_gt hR2_pos
  have hnorm_exp : ‖(1 : ℂ) - (t : ℂ) * u‖ ^ 2 = 1 - 2 * t * u.re + t ^ 2 * ‖u‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hu_sq : ‖u‖ ^ 2 = 1 / R ^ 2 := by rw [hu_norm, div_pow, one_pow]
  rw [hnorm_exp, hu_sq]
  apply le_of_mul_le_mul_right _ hR2_pos
  have h1 : (1 / R ^ 2) * R ^ 2 = 1 := one_div_mul_cancel hR2_ne
  have h2 : ((125 / 100 : ℝ) * t / R ^ 2) * R ^ 2 = (125 / 100 : ℝ) * t := div_mul_cancel₀ _ hR2_ne
  have hlhs : (1 - 2 * t * u.re + t ^ 2 * (1 / R ^ 2)) * R ^ 2 =
      R ^ 2 - 2 * t * (u.re * R ^ 2) + t ^ 2 := by
    linear_combination t ^ 2 * h1
  have hrhs : (1 - (125 / 100 : ℝ) * t / R ^ 2) * R ^ 2 = R ^ 2 - (125 / 100 : ℝ) * t := by
    linear_combination -h2
  have hu_re_mul : (3 / 4 : ℝ) ≤ u.re * R ^ 2 := (div_le_iff₀ hR2_pos).mp hu_re
  have h2t_re : (3 / 2 : ℝ) * t ≤ 2 * t * (u.re * R ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hu_re_mul (by linarith : (0 : ℝ) ≤ 2 * t)
    have heq : 2 * t * (3 / 4 : ℝ) = (3 / 2 : ℝ) * t := by ring
    linarith
  have ht2_le : t ^ 2 ≤ (1 / 4 : ℝ) * t := by
    calc t ^ 2 = t * t := sq t
      _ ≤ t * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left ht1 ht0
      _ = (1 / 4 : ℝ) * t := by ring
  linarith

/-- **Lock 2 Branch 1b Weierstrass Error & Wave-9 `N_Lock2(32.032) < 2.12 × 10^8` Bound**
    (Report 25, Theorem 5''):
      1. For all `R > 1.05` and `n ≥ 200 * R ^ 4 + 35000`, `3 * R ^ 4 * n / (n - 1) ^ 2 ≤ 2 / 100`;
      2. At `R₀ = r0Wave9 (1/2) (1/2) = 32.032`, `200 * R₀ ^ 4 + 35001 < 2.12 × 10^8`. -/
theorem lock2_branch1b_weierstrass_and_n_threshold :
    (∀ R n : ℝ, (105 / 100 : ℝ) < R → 200 * R ^ 4 + 35000 ≤ n →
      3 * R ^ 4 * n / (n - 1) ^ 2 ≤ 2 / 100) ∧
    200 * (r0Wave9 (1 / 2) (1 / 2)) ^ 4 + 35001 < 212 * (10 : ℝ) ^ 6 := by
  refine ⟨?_, ?_⟩
  · intro R n hR hn
    have hR4_pos : 0 < R ^ 4 := pow_pos (by linarith) 4
    have hnm1_pos : 0 < n - 1 := by linarith
    have hden_pos : 0 < (n - 1) ^ 2 := sq_pos_of_pos hnm1_pos
    rw [div_le_iff₀ hden_pos]
    -- Show `3 * R ^ 4 * n ≤ (2 / 100) * (n - 1) ^ 2`, i.e., `150 * R ^ 4 * n ≤ (n - 1) ^ 2`.
    -- Since `n ≥ 200 * R ^ 4 + 35000`, `n - 1 ≥ 150 * R ^ 4 + 34999` and `n - 1 ≥ (34999 / 35000) * n`.
    have h1 : 150 * R ^ 4 ≤ (150 / 200 : ℝ) * (n - 1) := by linarith
    have h2 : n ≤ (35000 / 34999 : ℝ) * (n - 1) := by linarith
    have hprod : (150 * R ^ 4) * n ≤ ((150 / 200 : ℝ) * (n - 1)) * ((35000 / 34999 : ℝ) * (n - 1)) :=
      mul_le_mul h1 h2 (by linarith) (by positivity)
    have hcoef : ((150 / 200 : ℝ) * (35000 / 34999 : ℝ)) * (n - 1) ^ 2 ≤ (n - 1) ^ 2 := by
      have hc : (150 / 200 : ℝ) * (35000 / 34999 : ℝ) ≤ 1 := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (n - 1))
      linarith
    have heq : ((150 / 200 : ℝ) * (n - 1)) * ((35000 / 34999 : ℝ) * (n - 1)) =
        ((150 / 200 : ℝ) * (35000 / 34999 : ℝ)) * (n - 1) ^ 2 := by ring
    linarith
  · rw [r0_wave9_eval_half_half.1]
    norm_num

/-! ### Part 6: Zero-Hypothesis Wave-9 Arithmetic Assembly Certificate (`Theorem 6''`) -/

/-- **Zero-Hypothesis Wave-9 Radii & Lock 2/3 Certificate at `(0.5, 0.5)`** (Report 25, Table 1):
    For `R₀ = r0Wave9 (1/2) (1/2) = 32.032`:
      1. `R₁_s = min (6 * R₀ + 9) ((100 / 89) * R₀ ^ 2 + R₀) = 6 * R₀ + 9` and `R₁_s < 202`;
      2. `1184 < R₁_l` and `R₁_l < 1185`;
      3. `N_Lock3_quad < 7.8 × 10^7` and `N_Lock2 < 2.12 × 10^8`. -/
theorem n0_wave9_half_half_radii_and_locks :
    let R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
    let R₁_l : ℝ := (100 / 89 : ℝ) * R₀ ^ 2 + R₀
    let R₁_s : ℝ := min (6 * R₀ + 9) R₁_l
    R₀ = 32032 / 1000 ∧
    (R₁_s = 6 * R₀ + 9 ∧ R₁_s < 202) ∧
    (1184 < R₁_l ∧ R₁_l < 1185) ∧
    75000 * R₀ ^ 2 + 1001 < 78 * (10 : ℝ) ^ 6 ∧
    200 * R₀ ^ 4 + 35001 < 212 * (10 : ℝ) ^ 6 := by
  dsimp only
  have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
  rw [hR₀]
  have hmin : min (6 * (32032 / 1000 : ℝ) + 9) ((100 / 89 : ℝ) * (32032 / 1000 : ℝ) ^ 2 + 32032 / 1000) =
      6 * (32032 / 1000 : ℝ) + 9 :=
    min_eq_left (by norm_num)
  rw [hmin]
  refine ⟨rfl, ⟨rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- **Zero-Hypothesis Wave-9 `N_Lock1_exp(0.5, 0.5) < 4.7 × 10^12` Arithmetic Assembly Certificate**
    (Report 25, Theorem 6'' & Table 1):
    With `R₀ = 32.032`, `R₁_l = (100 / 89) * R₀ ^ 2 + R₀ < 1185`, `mf_eff = 0.97 * (0.04232 / R₁_l ^ 2)`,
    the exact Maria-split level `c_star = (0.5 / R₀ ^ 2) * mf_eff / (log 2 + mf_eff + 2.38 / R₀ ^ 2)`,
    `Δ_lo = 1.04 × 10^-12`, and `N = 4.7 × 10^12`:
      1. `1 / (0.90 * Δ_lo) + 2 < 1.1 × 10^12` (`N_Lock1_alg < 1.1 × 10^12`);
      2. `(1 / (0.999 * c_star)) * log (6.5 * R₀ * N ^ 2 / (0.02 * Δ_lo)) + 1 < 4.7 × 10^12`;
      3. `6.5 * R₀ * N ^ 2 * exp (-(0.999 * c_star * (N - 1))) < 0.02 * Δ_lo`. -/
theorem n0_wave9_half_half_lt_4_7e12 :
    let R₀ : ℝ := r0Wave9 (1 / 2) (1 / 2)
    let R₁_l : ℝ := (100 / 89 : ℝ) * R₀ ^ 2 + R₀
    let mf_eff : ℝ := (97 / 100 : ℝ) * ((4232 / 100000 : ℝ) / R₁_l ^ 2)
    let c_star : ℝ := ((1 / 2 : ℝ) / R₀ ^ 2) * mf_eff / (Real.log 2 + mf_eff + (238 / 100 : ℝ) / R₀ ^ 2)
    let Δ_lo : ℝ := (104 : ℝ) / (10 : ℝ) ^ 14
    let N : ℝ := 47 * (10 : ℝ) ^ 11
    1 / ((90 / 100 : ℝ) * Δ_lo) + 2 < 11 * (10 : ℝ) ^ 11 ∧
    (1 / ((999 / 1000 : ℝ) * c_star)) *
      Real.log ((65 / 10 : ℝ) * R₀ * N ^ 2 / ((2 / 100 : ℝ) * Δ_lo)) + 1 < N ∧
    (65 / 10 : ℝ) * R₀ * N ^ 2 * Real.exp (-((999 / 1000 : ℝ) * c_star * (N - 1))) <
      (2 / 100 : ℝ) * Δ_lo := by
  dsimp only
  have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
  rw [hR₀]
  set R₀ : ℝ := 32032 / 1000
  set R₁_l : ℝ := (100 / 89 : ℝ) * R₀ ^ 2 + R₀
  set mf_eff : ℝ := (97 / 100 : ℝ) * ((4232 / 100000 : ℝ) / R₁_l ^ 2)
  set c_star : ℝ := ((1 / 2 : ℝ) / R₀ ^ 2) * mf_eff / (Real.log 2 + mf_eff + (238 / 100 : ℝ) / R₀ ^ 2)
  set Δ_lo : ℝ := (104 : ℝ) / (10 : ℝ) ^ 14
  set N : ℝ := 47 * (10 : ℝ) ^ 11
  have halg : 1 / ((90 / 100 : ℝ) * Δ_lo) + 2 < 11 * (10 : ℝ) ^ 11 := by
    dsimp only [Δ_lo]
    norm_num
  have hmf_pos : 0 < mf_eff := by dsimp only [mf_eff, R₁_l, R₀]; norm_num
  have hmf_gt : (2923 / 100000000000 : ℝ) < mf_eff := by
    dsimp only [mf_eff, R₁_l, R₀]
    norm_num
  have hmf_lt : mf_eff < 1 / (10 : ℝ) ^ 6 := by
    dsimp only [mf_eff, R₁_l, R₀]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 6932 / 10000 := log_two_lt_6932_div_10000
  have hden_pos : 0 < Real.log 2 + mf_eff + (238 / 100 : ℝ) / R₀ ^ 2 := by
    have h1 : 0 < (238 / 100 : ℝ) / R₀ ^ 2 := by dsimp only [R₀]; norm_num
    linarith
  have hden_lt : Real.log 2 + mf_eff + (238 / 100 : ℝ) / R₀ ^ 2 <
      (6932 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 6 + (238 / 100 : ℝ) / R₀ ^ 2 := by
    linarith
  set c_lo : ℝ := ((1 / 2 : ℝ) / R₀ ^ 2) * (2923 / 100000000000 : ℝ) /
      ((6932 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 6 + (238 / 100 : ℝ) / R₀ ^ 2)
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo, R₀]; norm_num
  have hcstar_gt : c_lo < c_star := by
    dsimp only [c_lo, c_star]
    have hD_pos : 0 < (6932 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 6 + (238 / 100 : ℝ) / R₀ ^ 2 := by
      dsimp only [R₀]; norm_num
    rw [div_lt_div_iff₀ hD_pos hden_pos]
    have hnum_lt : ((1 / 2 : ℝ) / R₀ ^ 2) * (2923 / 100000000000 : ℝ) <
        ((1 / 2 : ℝ) / R₀ ^ 2) * mf_eff := by
      have hfac : 0 < (1 / 2 : ℝ) / R₀ ^ 2 := by dsimp only [R₀]; norm_num
      exact mul_lt_mul_of_pos_left hmf_gt hfac
    have h1 : ((1 / 2 : ℝ) / R₀ ^ 2) * (2923 / 100000000000 : ℝ) *
          (Real.log 2 + mf_eff + (238 / 100 : ℝ) / R₀ ^ 2) <
        ((1 / 2 : ℝ) / R₀ ^ 2) * (2923 / 100000000000 : ℝ) *
          ((6932 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 6 + (238 / 100 : ℝ) / R₀ ^ 2) := by
      have hpos_l : 0 < ((1 / 2 : ℝ) / R₀ ^ 2) * (2923 / 100000000000 : ℝ) := by
        dsimp only [R₀]; norm_num
      exact mul_lt_mul_of_pos_left hden_lt hpos_l
    have h2 : ((1 / 2 : ℝ) / R₀ ^ 2) * (2923 / 100000000000 : ℝ) *
          ((6932 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 6 + (238 / 100 : ℝ) / R₀ ^ 2) <
        ((1 / 2 : ℝ) / R₀ ^ 2) * mf_eff *
          ((6932 / 10000 : ℝ) + 1 / (10 : ℝ) ^ 6 + (238 / 100 : ℝ) / R₀ ^ 2) :=
      mul_lt_mul_of_pos_right hnum_lt hD_pos
    linarith
  have hcstar_pos : 0 < c_star := lt_trans hclo_pos hcstar_gt
  set A : ℝ := (65 / 10 : ℝ) * R₀ * N ^ 2
  set B : ℝ := (2 / 100 : ℝ) * Δ_lo
  have hA_pos : 0 < A := by dsimp only [A, R₀, N]; norm_num
  have hB_pos : 0 < B := by dsimp only [B, Δ_lo]; norm_num
  have hAB_pos : 0 < A / B := div_pos hA_pos hB_pos
  -- Bound `log (A / B) < 138 * 0.6932` via `A / B ≤ 2 ^ 138`.
  have hAB_le_pow : A / B ≤ (2 : ℝ) ^ (138 : ℕ) := by
    dsimp only [A, B, R₀, N, Δ_lo]
    norm_num
  have hlogAB_lt : Real.log (A / B) < 138 * (6932 / 10000 : ℝ) := by
    have h1 := Real.log_le_log hAB_pos hAB_le_pow
    rw [sc_log_pow_of_pos (by norm_num : (0 : ℝ) < 2) 138] at h1
    have hcast : ((138 : ℕ) : ℝ) = 138 := by norm_num
    rw [hcast] at h1
    linarith
  -- Show `log (A / B) < 0.999 * c_star * (N - 1)`.
  have hE_gt : Real.log (A / B) < (999 / 1000 : ℝ) * c_star * (N - 1) := by
    have hnum_lt : 138 * (6932 / 10000 : ℝ) < (999 / 1000 : ℝ) * c_lo * (N - 1) := by
      dsimp only [c_lo, R₀, N]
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
