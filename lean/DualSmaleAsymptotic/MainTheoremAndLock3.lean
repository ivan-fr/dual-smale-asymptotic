/-
  DualSmaleAsymptotic/MainTheoremAndLock3.lean

  Module 26 — Real `P : Polynomial ℂ` (`ℂ[X]`) Formulation of Main Theorem 1,
  Exact Polynomial-to-Integral Bridge, End-to-End Lock 3 (Main Theorem 4 & Wave-10
  Rouché Lock 3), and Single Unified `N₀(1/2, 1/2) ≤ 7.85 × 10^10` Theorem.

  Transparency Ledger (what is proved inside Lean 4 vs. named as an explicit analytic hypothesis):
    * **Proved unconditionally inside the Lean 4 kernel (this module + Modules 1–25):**
      1. Real `Polynomial ℂ` definition `IsNormalizedDualSmalePoly P n ζ` and
         `dualSmaleMaxPoly P n hn ζ = max_j ‖n * P.eval (ζ j) / ζ j‖`.
      2. Exact Fundamental Theorem of Calculus polynomial-to-integral bridge:
           `P.eval z = z * ∫ t in (0 : ℝ)..1, (Polynomial.derivative P).eval ((t : ℂ) * z)`
         and exact equivalence with `Basic.dualSmaleQuotient`:
           `P.eval (ζ j) / ζ j = dualSmaleQuotient n (invCrit ζ) j`,
           `dualSmaleMaxPoly P n hP.hn ζ = max_j ‖(n : ℂ) * dualSmaleQuotient n (invCrit ζ) j‖`.
      3. End-to-end Lock 3 (Main Theorem 4): from the named complex-analytic capacity &
         principal-univalence input `Lock3CapacityAnalyticInput`, Lean proves the exact
         non-asymptotic lower bound (`lock3_main_theorem4_poly`) and the strict exceedance
         `1 < dualSmaleMaxPoly P n hP.hn ζ` (`lock3_strict_gt_one_poly`) for all `δ, η ∈ (0, 1]`
         and `n ≥ nLock3Main4 δ η`.
      4. End-to-end Wave-10 Rouché Lock 3 (`lock3_rouche_strict_gt_one_poly`): from the named
         Rouché univalence & capacity input `Lock3RoucheAnalyticInput`, Lean proves
         `1 < dualSmaleMaxPoly P n hP.hn ζ` at `R₀ = r0Wave9 δ η = 1.001 * 4^(1/η) / δ`
         and `n ≥ nLock3Wave10 δ η`.
      5. Single unified effective threshold computation (`effective_N0_half_half_le_7_85e10`):
         defining `N0_wave10_half_half` as the explicit maximum over all three locks
         (`N_Lock3`, `N_Lock2`, `N_Lock1_alg`, `N_Lock1_exp`), Lean proves
           `N0_wave10_half_half ≤ 78500000000` (i.e. `≤ 7.85 × 10^10`)
         and verifies the exponential fixed-point inequality at `N = 7.85 × 10^10`.
      6. Real `Polynomial ℂ` assembly of Effective Main Theorem 1 (`main_theorem_1_effective_poly`,
         `main_theorem_1_from_lock3_main4_poly`, `main_theorem_1_half_half_effective_poly`):
         discharges Lock 3 directly via the proved Lock-3 theorems above and exhaustively
         dispatches Lock 1 and Lock 2 across the `R₀` / `V_cut = 0.55` partition to conclude
         `1 < dualSmaleMaxPoly P n hP.hn ζ`.
    * **Explicitly named as transparent complex-analytic hypotheses (`Prop` structures):**
      - `Lock3CapacityAnalyticInput` / `Lock3RoucheAnalyticInput`: Fekete–Szegő / Ransford
        lemniscate capacity inequality, maximum-modulus domination, and principal / Rouché
        univalence disk radius lower bound (Section 3 & Theorem 1''/1''' of the paper).
      - `Lock1EffectiveAnalyticHyp`: USGC + Quantitative Conjecture P1 + Valley Bridge contour
        descent on `1 / R₀ < ‖meanW‖` and `V > V_cut` (Sections 5, 7, & Theorem 6''' of the paper;
        its algebraic/integral/polynomial sub-theorems are formalized in Modules 5, 9, 10, 12,
        13, 15, 17).
      - `Lock2EffectiveAnalyticHyp`: `V_cut = 0.55` Upgraded `W₂` Lock 2 + Centered Local Ball
        on `1 / R₀ < ‖meanW‖` and `V ≤ V_cut` (Section 4 & Theorem 5''' of the paper; its
        algebraic/Weierstrass/stability sub-theorems are formalized in Modules 2, 8, 9, 13, 15, 17).
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.CapacityTruncation
import DualSmaleAsymptotic.GraceHeawoodUnivalence
import DualSmaleAsymptotic.EffectiveThresholdAssembly
import DualSmaleAsymptotic.ValleyBridgeCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Real `Polynomial ℂ` Definitions & Exact Polynomial-to-Integral Bridge -/

/-- Inverse critical-point vector `w_k = ζ_k⁻¹` associated to critical points `ζ`. -/
noncomputable def invCrit {m : ℕ} (ζ : Fin m → ℂ) (k : Fin m) : ℂ :=
  (ζ k)⁻¹

/-- A normalized degree-`n` Dual Smale polynomial `P : Polynomial ℂ` with critical points
    `ζ : Fin (n - 1) → ℂ`:
      - `2 ≤ n` and `P.natDegree = n`,
      - `P.eval 0 = 0` and `(Polynomial.derivative P).eval 0 = 1`,
      - `∀ k, ζ k ≠ 0`,
      - `Polynomial.derivative P = ∏ k, (1 - C ((ζ k)⁻¹) * X)`,
      - max-modulus normalization `∀ k, ‖(ζ k)⁻¹‖ ≤ 1` and `∃ k₀, ‖(ζ k₀)⁻¹‖ = 1`. -/
structure IsNormalizedDualSmalePoly (P : Polynomial ℂ) (n : ℕ) (ζ : Fin (n - 1) → ℂ) : Prop where
  hn : 2 ≤ n
  deg_eq : P.natDegree = n
  eval_zero : P.eval 0 = 0
  deriv_eval_zero : (Polynomial.derivative P).eval 0 = 1
  crit_ne_zero : ∀ k : Fin (n - 1), ζ k ≠ 0
  deriv_eq_prod :
    Polynomial.derivative P =
      ∏ k : Fin (n - 1), (1 - Polynomial.C ((ζ k)⁻¹) * Polynomial.X)
  invCrit_le_one : ∀ k : Fin (n - 1), ‖(ζ k)⁻¹‖ ≤ 1
  invCrit_attains_one : ∃ k₀ : Fin (n - 1), ‖(ζ k₀)⁻¹‖ = 1

/-- Exact maximum of a nonempty finite family `f : Fin (m + 1) → ℝ`. -/
noncomputable def finMax : {m : ℕ} → (Fin (m + 1) → ℝ) → ℝ
  | 0, f => f 0
  | _ + 1, f => max (finMax (fun i => f i.castSucc)) (f (Fin.last _))

private lemma le_finMax : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin (m + 1)), f k ≤ finMax f
  | 0, f, k => by
    have hk : k = 0 := Fin.eq_zero k
    rw [hk]
    exact le_rfl
  | _ + 1, f, k => by
    refine Fin.lastCases ?_ ?_ k
    · exact le_max_right _ _
    · intro i
      exact le_trans (le_finMax (fun j => f j.castSucc) i) (le_max_left _ _)

/-- Exact maximum of `f : Fin m → ℝ` for any `1 ≤ m`. -/
noncomputable def finMaxOfPos {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) : ℝ :=
  finMax (fun k : Fin (m - 1 + 1) => f ⟨k.1, by omega⟩)

private lemma le_finMaxOfPos {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (k : Fin m) :
    f k ≤ finMaxOfPos hm f := by
  unfold finMaxOfPos
  have h := le_finMax (fun j : Fin (m - 1 + 1) => f ⟨j.1, by omega⟩) ⟨k.1, by omega⟩
  simpa using h

private lemma finMaxOfPos_congr {m : ℕ} (hm : 1 ≤ m) {f g : Fin m → ℝ}
    (h : ∀ k : Fin m, f k = g k) :
    finMaxOfPos hm f = finMaxOfPos hm g := by
  unfold finMaxOfPos
  congr 1
  funext j
  exact h ⟨j.1, by omega⟩

/-- The Dual Smale maximum modulus `M_n(P) = max_{0 ≤ k ≤ n - 2} ‖n * P(ζ_k) / ζ_k‖`
    for a real `P : Polynomial ℂ` (`n ≥ 2`). -/
noncomputable def dualSmaleMaxPoly (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) : ℝ :=
  finMaxOfPos (by omega : 1 ≤ n - 1)
    (fun k : Fin (n - 1) => ‖(n : ℂ) * P.eval (ζ k) / ζ k‖)

/-- Every `ζ j` is genuinely a critical point of `P` (`(Polynomial.derivative P).eval (ζ j) = 0`). -/
theorem isNormalizedDualSmalePoly_deriv_eval_crit {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ) (j : Fin (n - 1)) :
    (Polynomial.derivative P).eval (ζ j) = 0 := by
  rw [hP.deriv_eq_prod]
  have hprod :
      (∏ k : Fin (n - 1), (1 - Polynomial.C ((ζ k)⁻¹) * Polynomial.X)).eval (ζ j) =
        ∏ k : Fin (n - 1), (1 - Polynomial.C ((ζ k)⁻¹) * Polynomial.X).eval (ζ j) := by
    change (Polynomial.evalRingHom (ζ j)) (∏ k : Fin (n - 1), _) =
      ∏ k : Fin (n - 1), (Polynomial.evalRingHom (ζ j)) _
    exact map_prod (Polynomial.evalRingHom (ζ j)) _ Finset.univ
  rw [hprod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, inv_mul_cancel₀ (hP.crit_ne_zero j), sub_self]

/-- Nonnegativity of `dualSmaleMaxPoly P n hn ζ`. -/
theorem dualSmaleMaxPoly_nonneg (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) :
    0 ≤ dualSmaleMaxPoly P n hn ζ := by
  unfold dualSmaleMaxPoly
  have hm : 1 ≤ n - 1 := by omega
  have h0 : 0 < n - 1 := by omega
  exact le_trans (norm_nonneg _)
    (le_finMaxOfPos hm (fun k : Fin (n - 1) => ‖(n : ℂ) * P.eval (ζ k) / ζ k‖) ⟨0, h0⟩)

private lemma continuous_poly_eval_line (Q : Polynomial ℂ) (z : ℂ) :
    Continuous (fun t : ℝ => Q.eval ((t : ℂ) * z)) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    have hfun : (fun t : ℝ => (p + q).eval ((t : ℂ) * z)) =
        (fun t : ℝ => p.eval ((t : ℂ) * z) + q.eval ((t : ℂ) * z)) := by
      ext t; simp [Polynomial.eval_add]
    rw [hfun]
    exact ihp.add ihq
  · intro k c
    have hfun : (fun t : ℝ => (Polynomial.monomial k c).eval ((t : ℂ) * z)) =
        (fun t : ℝ => c * ((t : ℂ) * z) ^ k) := by
      ext t; simp [Polynomial.eval_monomial]
    rw [hfun]
    exact continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow k)

private lemma hasDerivAt_poly_eval_div_line (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z⁻¹ * P.eval ((s : ℂ) * z))
      ((Polynomial.derivative P).eval ((t : ℂ) * z)) t := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q ihp ihq
    have hfun : (fun s : ℝ => z⁻¹ * (p + q).eval ((s : ℂ) * z)) =
        (fun s : ℝ => z⁻¹ * p.eval ((s : ℂ) * z) + z⁻¹ * q.eval ((s : ℂ) * z)) := by
      ext s; rw [Polynomial.eval_add, mul_add]
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact ihp.add ihq
  · intro k c
    cases k with
    | zero =>
      have hfun : (fun s : ℝ => z⁻¹ * (Polynomial.monomial 0 c).eval ((s : ℂ) * z)) =
          fun _ => z⁻¹ * c := by
        ext s; simp
      rw [hfun]
      refine (hasDerivAt_const t (z⁻¹ * c)).congr_deriv ?_
      simp
    | succ m =>
      have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        refine ((hasDerivAt_id' t).pow (m + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one]
      have hsmul := hpow.smul_const (c * z ^ m)
      have hz_cancel : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      have hfun : (fun s : ℝ => z⁻¹ * (Polynomial.monomial (m + 1) c).eval ((s : ℂ) * z)) =
          (fun s : ℝ => (s ^ (m + 1) : ℝ) • (c * z ^ m)) := by
        ext s
        simp only [Polynomial.eval_monomial, Complex.real_smul, Complex.ofReal_pow]
        rw [mul_pow, pow_succ' z m]
        calc z⁻¹ * (c * ((s : ℂ) ^ (m + 1) * (z * z ^ m)))
            = (z⁻¹ * z) * ((s : ℂ) ^ (m + 1) * (c * z ^ m)) := by ring
          _ = (s : ℂ) ^ (m + 1) * (c * z ^ m) := by rw [hz_cancel, one_mul]
      rw [hfun]
      refine hsmul.congr_deriv ?_
      simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, mul_pow]
      ring

private lemma hasDerivAt_finset_sum_c {ι : Type*} (s : Finset ι)
    (f f' : ι → ℝ → ℂ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun x : ℝ => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℂ)
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert a s, f i x) =
        (fun x : ℝ => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Exact FTC Polynomial-to-Integral Identity**:
    For every `P : Polynomial ℂ` with `P.eval 0 = 0` and every `z : ℂ`:
      `P.eval z = z * ∫ t in (0 : ℝ)..1, (Polynomial.derivative P).eval ((t : ℂ) * z)`. -/
theorem poly_eval_eq_mul_integral_deriv (P : Polynomial ℂ) (hP0 : P.eval 0 = 0) (z : ℂ) :
    P.eval z = z * ∫ t in (0 : ℝ)..1, (Polynomial.derivative P).eval ((t : ℂ) * z) := by
  by_cases hz : z = 0
  · rw [hz, hP0, zero_mul]
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_poly_eval_div_line P hz t)
      ((continuous_poly_eval_line (Polynomial.derivative P) z).intervalIntegrable 0 1)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hP0, mul_zero,
      sub_zero] at hftc
    rw [hftc, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- **Exact Polynomial-to-Integral Bridge (`eval_div_eq_dualSmaleQ`)**:
    For every `P : Polynomial ℂ` with `P.eval 0 = 0` and
    `Polynomial.derivative P = ∏ k, (1 - C (w k) * X)`, and every critical point
    `ζ_j ≠ 0` with `w j = ζ_j⁻¹`:
      `P.eval ζ_j / ζ_j = dualSmaleQuotient n w j`. -/
theorem eval_div_eq_dualSmaleQ {P : Polynomial ℂ} {n : ℕ} (hn : 2 ≤ n)
    (w : Fin (n - 1) → ℂ) (hP0 : P.eval 0 = 0)
    (hderiv :
      Polynomial.derivative P =
        ∏ k : Fin (n - 1), (1 - Polynomial.C (w k) * Polynomial.X))
    (j : Fin (n - 1)) {ζ_j : ℂ} (hζ_ne : ζ_j ≠ 0) (hwj : w j = ζ_j⁻¹) :
    P.eval ζ_j / ζ_j = dualSmaleQuotient n w j := by
  have hint :
      P.eval ζ_j / ζ_j =
        ∫ t in (0 : ℝ)..1, (Polynomial.derivative P).eval ((t : ℂ) * ζ_j) := by
    rw [poly_eval_eq_mul_integral_deriv P hP0 ζ_j, mul_div_cancel_left₀ _ hζ_ne]
  rw [hint]
  set c : ℕ → ℂ := fun m =>
    (-1 : ℂ) ^ m * elemSym (n - 1) (fun k => w k / w j) m
  have hnm : n - 1 + 1 = n := by omega
  have hfun_eq :
      (fun t : ℝ => (Polynomial.derivative P).eval ((t : ℂ) * ζ_j)) =
        (fun t : ℝ => ∑ m ∈ Finset.range n, c m * (t : ℂ) ^ m) := by
    ext t
    rw [hderiv]
    have hprod :
        (∏ k : Fin (n - 1), (1 - Polynomial.C (w k) * Polynomial.X)).eval ((t : ℂ) * ζ_j) =
          ∏ k : Fin (n - 1), (1 - Polynomial.C (w k) * Polynomial.X).eval ((t : ℂ) * ζ_j) := by
      change (Polynomial.evalRingHom ((t : ℂ) * ζ_j)) (∏ k : Fin (n - 1), _) =
        ∏ k : Fin (n - 1), (Polynomial.evalRingHom ((t : ℂ) * ζ_j)) _
      exact map_prod (Polynomial.evalRingHom ((t : ℂ) * ζ_j)) _ Finset.univ
    rw [hprod]
    have hfac :
        ∏ k : Fin (n - 1), (1 - Polynomial.C (w k) * Polynomial.X).eval ((t : ℂ) * ζ_j) =
          ∏ k : Fin (n - 1), (1 - (w k / w j) * (t : ℂ)) := by
      apply Finset.prod_congr rfl
      intro k _
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hwj, div_inv_eq_mul]
      ring
    rw [hfac, prod_one_sub_eq_sum_elemSym (n - 1) (fun k => w k / w j) (t : ℂ), hnm]
  rw [hfun_eq]
  let H : ℝ → ℂ := fun t =>
    ∑ m ∈ Finset.range n, (t ^ (m + 1) : ℝ) • (c m / ((m + 1 : ℕ) : ℂ))
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (∑ m ∈ Finset.range n, c m * (t : ℂ) ^ m) t := by
    intro t _
    refine hasDerivAt_finset_sum_c (Finset.range n)
      (fun m s => (s ^ (m + 1) : ℝ) • (c m / ((m + 1 : ℕ) : ℂ)))
      (fun m s => c m * (s : ℂ) ^ m) t ?_
    intro m _
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      refine ((hasDerivAt_id' t).pow (m + 1)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, mul_one]
    refine (hpow.smul_const (c m / ((m + 1 : ℕ) : ℂ))).congr_deriv ?_
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    calc ((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m * (c m / ((m + 1 : ℕ) : ℂ))
        = (c m / ((m + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) * (t : ℂ) ^ m := by ring
      _ = c m * (t : ℂ) ^ m := by rw [div_mul_cancel₀ _ hm1_ne]
  have hcont : Continuous (fun t : ℝ => ∑ m ∈ Finset.range n, c m * (t : ℂ) ^ m) := by
    rw [← hfun_eq]
    exact continuous_poly_eval_line (Polynomial.derivative P) ζ_j
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hcont.intervalIntegrable 0 1)]
  have hH1 : H 1 = dualSmaleQuotient n w j := by
    dsimp only [H, c]
    unfold dualSmaleQuotient
    apply Finset.sum_congr rfl
    intro m _
    simp only [one_pow, one_smul]
    ring
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    refine Finset.sum_eq_zero ?_
    intro m _
    simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hH1, hH0, sub_zero]

/-- Specialization of `eval_div_eq_dualSmaleQ` to any `IsNormalizedDualSmalePoly P n ζ`. -/
theorem eval_div_eq_dualSmaleQ_poly {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (j : Fin (n - 1)) :
    P.eval (ζ j) / ζ j = dualSmaleQuotient n (invCrit ζ) j :=
  eval_div_eq_dualSmaleQ hP.hn (invCrit ζ) hP.eval_zero hP.deriv_eq_prod j (hP.crit_ne_zero j) rfl

/-- Exact polynomial-to-quotient maximum identity:
    `dualSmaleMaxPoly P n hP.hn ζ = max_j ‖(n : ℂ) * dualSmaleQuotient n (invCrit ζ) j‖`. -/
theorem dualSmaleMaxPoly_eq_max_quotient {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    dualSmaleMaxPoly P n hP.hn ζ =
      finMaxOfPos (by have := hP.hn; omega)
        (fun j : Fin (n - 1) => ‖(n : ℂ) * dualSmaleQuotient n (invCrit ζ) j‖) := by
  unfold dualSmaleMaxPoly
  exact finMaxOfPos_congr _ (fun j => by rw [mul_div_assoc, eval_div_eq_dualSmaleQ_poly hP j])

/-! ### Part 2: End-to-End Lock 3 (Main Theorem 4 & Wave-10 Rouché Lock 3) for `P : Polynomial ℂ` -/

/-- Principal univalence scale factor `min (‖meanW‖⁻¹, √(6 (n - 1)))` with the standard
    mathematical convention `1 / 0 = +∞` (so the value is `√(6 (n - 1))` when `meanW = 0`). -/
noncomputable def principalUnivalenceScale (n : ℕ) (w : Fin (n - 1) → ℂ) : ℝ :=
  if meanW (n - 1) w = 0 then
    Real.sqrt (6 * ((n - 1 : ℕ) : ℝ))
  else
    min (‖meanW (n - 1) w‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)))

/-- Named complex-analytic input for Lock 3 (Main Theorem 4, Section 3 of the paper):
    packages the Fekete–Szegő / Ransford polynomial lemniscate capacity inequality,
    maximum-modulus domination of the principal univalence disk radius `r_n`, and
    the finite-`n` principal univalence radius lower bound
    `(n - 1) * r_n ≥ (1 / 10) * min (|m_1^{(n)}|⁻¹, √(6 (n - 1)))`. -/
structure Lock3CapacityAnalyticInput (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) (δ : ℝ) (K : ℕ) : Prop where
  hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K
  exists_capacity_univalence :
    ∃ L r_n : ℝ,
      0 < L ∧
      0 < r_n ∧
      (∀ k : Fin (n - 1), 1 ≤ ‖invCrit ζ k‖ * L) ∧
      ((L / ((n : ℝ) * r_n)) * ∏ k : Fin (n - 1), (‖invCrit ζ k‖ * L) ≤ (4 : ℝ) ^ n) ∧
      ((n : ℝ) * r_n ≤ dualSmaleMaxPoly P n hn ζ * L) ∧
      ((1 / 10 : ℝ) * principalUnivalenceScale n (invCrit ζ) ≤ ((n - 1 : ℕ) : ℝ) * r_n)

private lemma principalUnivalenceScale_nonneg (n : ℕ) (w : Fin (n - 1) → ℂ) :
    0 ≤ principalUnivalenceScale n w := by
  unfold principalUnivalenceScale
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_min (inv_nonneg.mpr (norm_nonneg _)) (Real.sqrt_nonneg _)

private lemma min_inv_meanW_le_principalUnivalenceScale (n : ℕ) (w : Fin (n - 1) → ℂ) :
    min (‖meanW (n - 1) w‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ))) ≤
      principalUnivalenceScale n w := by
  unfold principalUnivalenceScale
  split_ifs with h0
  · exact min_le_right _ _
  · exact le_rfl

private lemma dualSmaleMaxPoly_pos_of_dom {P : Polynomial ℂ} {n : ℕ} {hn : 2 ≤ n}
    {ζ : Fin (n - 1) → ℂ} {L r_n : ℝ} (hL : 0 < L) (hr : 0 < r_n)
    (hRmax : (n : ℝ) * r_n ≤ dualSmaleMaxPoly P n hn ζ * L) :
    0 < dualSmaleMaxPoly P n hn ζ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < dualSmaleMaxPoly P n hn ζ * L := lt_of_lt_of_le (mul_pos hn_pos hr) hRmax
  exact pos_of_mul_pos_left hprod_pos (le_of_lt hL)

/-- **Sharp End-to-End Lock 3 (Main Theorem 4) for `P : Polynomial ℂ`** (preserving `1 / 0 = +∞`
    at `meanW = 0` via `principalUnivalenceScale`). -/
theorem lock3_main_theorem4_poly_sharp {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ}
    {δ : ℝ} (hP : IsNormalizedDualSmalePoly P n ζ) (hδ_nn : 0 ≤ δ)
    (hL3 : Lock3CapacityAnalyticInput P n hP.hn ζ δ K) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      ((δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
        principalUnivalenceScale n (invCrit ζ)) ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
      dualSmaleMaxPoly P n hP.hn ζ := by
  obtain ⟨L, r_n, hL_pos, hr_pos, hL_ge, hcap, hRmax, huniv⟩ := hL3.exists_capacity_univalence
  have hM_pos : 0 < dualSmaleMaxPoly P n hP.hn ζ :=
    dualSmaleMaxPoly_pos_of_dom hL_pos hr_pos hRmax
  exact capacity_elimination_univalence_bound hP.hn (invCrit ζ) hL_pos hr_pos hM_pos hδ_nn
    (principalUnivalenceScale_nonneg n (invCrit ζ)) hL_ge hL3.hK hcap hRmax huniv

/-- **End-to-End Lock 3 (Main Theorem 4) for Real `P : Polynomial ℂ`**:
    For any normalized degree-`n` Dual Smale polynomial `P : Polynomial ℂ` satisfying
    `Lock3CapacityAnalyticInput P n hP.hn ζ δ K`:
      `4 ^ (-n / (K + 1)) * ((δ * n / (10 * (n - 1))) * min (‖meanW‖⁻¹) √(6 (n - 1))) ^ (K / (K + 1))
        ≤ dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_main_theorem4_poly {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ}
    {δ : ℝ} (hP : IsNormalizedDualSmalePoly P n ζ) (hδ_nn : 0 ≤ δ)
    (hL3 : Lock3CapacityAnalyticInput P n hP.hn ζ δ K) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      ((δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
        min (‖meanW (n - 1) (invCrit ζ)‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)))) ^
        ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
      dualSmaleMaxPoly P n hP.hn ζ := by
  have hsharp := lock3_main_theorem4_poly_sharp hP hδ_nn hL3
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hP.hn; omega)
  have hcoef_nn : 0 ≤ δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ)) := by positivity
  have hmin_nn :
      0 ≤ min (‖meanW (n - 1) (invCrit ζ)‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ))) :=
    le_min (inv_nonneg.mpr (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hbase_le :
      (δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
          min (‖meanW (n - 1) (invCrit ζ)‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ))) ≤
        (δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
          principalUnivalenceScale n (invCrit ζ) :=
    mul_le_mul_of_nonneg_left (min_inv_meanW_le_principalUnivalenceScale n (invCrit ζ)) hcoef_nn
  have hrpow_le := Real.rpow_le_rpow (mul_nonneg hcoef_nn hmin_nn) hbase_le
    (by positivity : 0 ≤ (K : ℝ) / ((K + 1 : ℕ) : ℝ))
  have h4_nn : 0 ≤ (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  exact le_trans (mul_le_mul_of_nonneg_left hrpow_le h4_nn) hsharp

/-- Explicit Main-Theorem-4 Lock-3 radius `R₀(δ, η) = 20 * 4^(1/η) / δ` (using the `1 / 10`
    principal univalence bound directly without Rouché sharpening). -/
noncomputable def r0Main4 (δ η : ℝ) : ℝ :=
  20 * (4 : ℝ) ^ (1 / η) / δ

/-- Explicit Main-Theorem-4 Lock-3 degree threshold `max (R₀^2 / 6 + 1, 2 / η + 2)`. -/
noncomputable def nLock3Main4 (δ η : ℝ) : ℝ :=
  max (r0Main4 δ η ^ 2 / 6 + 1) (2 / η + 2)

/-- **Strict Exceedance `1 < dualSmaleMaxPoly` from Main Theorem 4 (Lock 3)** for Real `P : Polynomial ℂ`:
    Under non-origin-collapsing `η * (n - 1) ≤ K`, small empirical mean
    `‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Main4 δ η` (including `meanW = 0`), and
    `nLock3Main4 δ η ≤ n`, `Lock3CapacityAnalyticInput` unconditionally implies
    `1 < dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_strict_gt_one_poly {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ}
    {δ η : ℝ} (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hL3 : Lock3CapacityAnalyticInput P n hP.hn ζ δ K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hmean : ‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Main4 δ η)
    (hn_ge : nLock3Main4 δ η ≤ (n : ℝ)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  obtain ⟨L, r_n, hL_pos, hr_pos, hL_ge, hcap, hRmax, huniv⟩ := hL3.exists_capacity_univalence
  have hM_pos : 0 < dualSmaleMaxPoly P n hP.hn ζ :=
    dualSmaleMaxPoly_pos_of_dom hL_pos hr_pos hRmax
  set R₀ : ℝ := r0Main4 δ η
  have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ (1 / η) := Real.rpow_pos_of_pos (by norm_num) _
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀, r0Main4]; positivity
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by have := hP.hn; omega
    exact Nat.cast_sub h1
  -- Step 1: `R₀ ≤ √(6 (n - 1))` and `R₀ ≤ principalUnivalenceScale n (invCrit ζ)`.
  have hR₀_le_sqrt : R₀ ≤ Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)) := by
    have h1 : R₀ ^ 2 / 6 + 1 ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
    have hsq : R₀ ^ 2 ≤ 6 * ((n - 1 : ℕ) : ℝ) := by rw [hnm1_cast]; linarith
    calc R₀ = Real.sqrt (R₀ ^ 2) := (Real.sqrt_sq (le_of_lt hR₀_pos)).symm
      _ ≤ Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq
  have hR₀_le_scale : R₀ ≤ principalUnivalenceScale n (invCrit ζ) := by
    unfold principalUnivalenceScale
    split_ifs with hm0
    · exact hR₀_le_sqrt
    · have hm_pos : 0 < ‖meanW (n - 1) (invCrit ζ)‖ := norm_pos_iff.mpr hm0
      have hmul : ‖meanW (n - 1) (invCrit ζ)‖ * R₀ ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hmean (le_of_lt hR₀_pos)
        rwa [one_div_mul_cancel (ne_of_gt hR₀_pos)] at h
      have hinv : R₀ ≤ ‖meanW (n - 1) (invCrit ζ)‖⁻¹ := by
        rw [← one_div, le_div_iff₀ hm_pos]
        linarith
      exact le_min hinv hR₀_le_sqrt
  -- Step 2: `2 * 4^(1/η) < δ * n * r_n`.
  have hnr_gt : (1 / 10 : ℝ) * R₀ < (n : ℝ) * r_n := by
    have h1 : (1 / 10 : ℝ) * R₀ ≤ ((n - 1 : ℕ) : ℝ) * r_n :=
      le_trans (mul_le_mul_of_nonneg_left hR₀_le_scale (by norm_num)) huniv
    have h2 : ((n - 1 : ℕ) : ℝ) * r_n < (n : ℝ) * r_n :=
      mul_lt_mul_of_pos_right (by rw [hnm1_cast]; linarith) hr_pos
    linarith
  have hbase_gt : 2 * (4 : ℝ) ^ (1 / η) < δ * (n : ℝ) * r_n := by
    have hmul := mul_lt_mul_of_pos_left hnr_gt hδ_pos
    have hlhs : δ * ((1 / 10 : ℝ) * R₀) = 2 * (4 : ℝ) ^ (1 / η) := by
      dsimp only [R₀, r0Main4]
      field_simp [ne_of_gt hδ_pos]
      ring
    have hrhs : δ * ((n : ℝ) * r_n) = δ * (n : ℝ) * r_n := by ring
    linarith
  -- Step 3: `(4 : ℝ) ^ n < (2 * 4^(1/η)) ^ K ≤ (δ * n * r_n) ^ K`.
  have hK_gt2 : (2 : ℝ) < (K : ℝ) := by
    have h2 : 2 / η + 2 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_ge
    have hnm1_ge : 2 / η + 1 ≤ ((n - 1 : ℕ) : ℝ) := by rw [hnm1_cast]; linarith
    have hmul := mul_le_mul_of_nonneg_left hnm1_ge (le_of_lt hη_pos)
    have hcalc : η * (2 / η + 1) = 2 + η := by field_simp [ne_of_gt hη_pos]
    linarith
  have h2_eq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hmul, Real.rpow_one]
  have hpow_eq : (2 * (4 : ℝ) ^ (1 / η)) ^ K = (4 : ℝ) ^ ((1 / 2 + 1 / η) * (K : ℝ)) := by
    calc (2 * (4 : ℝ) ^ (1 / η)) ^ K
        = ((4 : ℝ) ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (1 / η)) ^ K := by rw [← h2_eq]
      _ = ((4 : ℝ) ^ (1 / 2 + 1 / η)) ^ K := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      _ = (4 : ℝ) ^ ((1 / 2 + 1 / η) * (K : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hexp_lt : (n : ℝ) < (1 / 2 + 1 / η) * (K : ℝ) := by
    have hK_div_η : ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ) / η := by
      rw [le_div_iff₀ hη_pos, mul_comm]
      exact hη
    have hid : (1 / 2 + 1 / η) * (K : ℝ) = (K : ℝ) / 2 + (K : ℝ) / η := by ring
    rw [hid]
    rw [hnm1_cast] at hK_div_η
    linarith
  have h4n_lt : (4 : ℝ) ^ n < (2 * (4 : ℝ) ^ (1 / η)) ^ K := by
    rw [hpow_eq, ← Real.rpow_natCast (4 : ℝ) n]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hexp_lt (Real.log_pos (by norm_num : (1 : ℝ) < 4)))
  have hthr : (4 : ℝ) ^ n < (δ * (n : ℝ) * r_n) ^ K :=
    lt_of_lt_of_le h4n_lt (pow_le_pow_left₀ (by positivity) (le_of_lt hbase_gt) K)
  exact lock3_capacity_exceeds_one hP.hn (invCrit ζ) hL_pos hr_pos hM_pos (le_of_lt hδ_pos)
    hL_ge hL3.hK hcap hRmax hthr

/-- Wave-10 exact-exponential Rouché Lock-3 degree threshold `N_Lock3(δ, η)`
    (matching Report 25/28 Theorem 1''/1''' and `scripts/verify_wave10_n0.py`). -/
noncomputable def nLock3Wave10 (δ η : ℝ) : ℝ :=
  max (75000 * r0Wave9 δ η ^ 2 + 1001)
    (max (Real.log 4 / (η * Real.log ((roucheS - roucheEps1) * roucheC0)) + 3) 20)

/-- Named complex-analytic input for Wave-10 Rouché Lock 3 (Theorem 1''/1''' of the paper):
    combines the Fekete–Szegő / Ransford lemniscate capacity inequality with the exact-exponential
    Rouché univalence radius `(n - 1) * r_n ≥ (roucheS - roucheEps1) * R₀` whenever
    `‖meanW‖ ≤ 1 / R₀` and `n ≥ 75000 * R₀ ^ 2 + 1001`. -/
structure Lock3RoucheAnalyticInput (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) (δ η : ℝ) (K : ℕ) : Prop where
  hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K
  exists_rouche_capacity :
    ∃ L r_n : ℝ,
      0 < L ∧
      0 < r_n ∧
      (∀ k : Fin (n - 1), 1 ≤ ‖invCrit ζ k‖ * L) ∧
      ((L / ((n : ℝ) * r_n)) * ∏ k : Fin (n - 1), (‖invCrit ζ k‖ * L) ≤ (4 : ℝ) ^ n) ∧
      ((n : ℝ) * r_n ≤ dualSmaleMaxPoly P n hn ζ * L) ∧
      (‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Wave9 δ η →
        75000 * r0Wave9 δ η ^ 2 + 1001 ≤ (n : ℝ) →
        (roucheS - roucheEps1) * r0Wave9 δ η ≤ ((n - 1 : ℕ) : ℝ) * r_n)

/-- **End-to-End Wave-10 Rouché Lock 3 for Real `P : Polynomial ℂ`**:
    Discharges `1 < dualSmaleMaxPoly P n hP.hn ζ` at `R₀ = r0Wave9 δ η = 1.001 * 4^(1/η) / δ`
    and `n ≥ nLock3Wave10 δ η`. -/
theorem lock3_rouche_strict_gt_one_poly {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ}
    {δ η : ℝ} (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hL3 : Lock3RoucheAnalyticInput P n hP.hn ζ δ η K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hmean : ‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Wave9 δ η)
    (hn_ge : nLock3Wave10 δ η ≤ (n : ℝ)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  obtain ⟨L, r_n, hL_pos, hr_pos, hL_ge, hcap, hRmax, hrouche⟩ := hL3.exists_rouche_capacity
  have hM_pos : 0 < dualSmaleMaxPoly P n hP.hn ζ :=
    dualSmaleMaxPoly_pos_of_dom hL_pos hr_pos hRmax
  have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by have := hP.hn; omega
    exact Nat.cast_sub h1
  have hn_quad : 75000 * r0Wave9 δ η ^ 2 + 1001 ≤ (n : ℝ) :=
    le_trans (le_max_left _ _) hn_ge
  have hn_log :
      Real.log 4 / (η * Real.log ((roucheS - roucheEps1) * roucheC0)) + 3 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have huniv := hrouche hmean hn_quad
  set p : ℝ := (roucheS - roucheEps1) * roucheC0
  have hp_gt1 : 1 < p := rouche_lock3_margin_gt_one.2.2
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ (1 / η) := Real.rpow_pos_of_pos (by norm_num) _
  -- Step 1: `p * 4^(1/η) < δ * n * r_n`.
  have hnr_gt : (roucheS - roucheEps1) * r0Wave9 δ η < (n : ℝ) * r_n := by
    have h2 : ((n - 1 : ℕ) : ℝ) * r_n < (n : ℝ) * r_n :=
      mul_lt_mul_of_pos_right (by rw [hnm1_cast]; linarith) hr_pos
    linarith
  have hbase_gt : p * (4 : ℝ) ^ (1 / η) < δ * (n : ℝ) * r_n := by
    have hmul := mul_lt_mul_of_pos_left hnr_gt hδ_pos
    have hlhs : δ * ((roucheS - roucheEps1) * r0Wave9 δ η) = p * (4 : ℝ) ^ (1 / η) := by
      dsimp only [p, r0Wave9]
      field_simp [ne_of_gt hδ_pos]
    have hrhs : δ * ((n : ℝ) * r_n) = δ * (n : ℝ) * r_n := by ring
    linarith
  -- Step 2: `log (4^n) < log ((p * 4^(1/η))^K)`.
  have hlog_lt :
      (n : ℝ) * Real.log 4 < (K : ℝ) * (Real.log p + (1 / η) * Real.log 4) := by
    have hdiv_lt : Real.log 4 / (η * Real.log p) < ((n - 1 : ℕ) : ℝ) := by
      rw [hnm1_cast]; linarith
    have h1 : Real.log 4 < η * ((n - 1 : ℕ) : ℝ) * Real.log p := by
      have h := (div_lt_iff₀ (mul_pos hη_pos hlogp_pos)).mp hdiv_lt
      have heq : ((n - 1 : ℕ) : ℝ) * (η * Real.log p) = η * ((n - 1 : ℕ) : ℝ) * Real.log p := by
        ring
      linarith
    have h2 : η * ((n - 1 : ℕ) : ℝ) * Real.log p ≤ (K : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_right hη (le_of_lt hlogp_pos)
    have h3 : ((n - 1 : ℕ) : ℝ) * Real.log 4 ≤ (K : ℝ) * ((1 / η) * Real.log 4) := by
      have hK_div : ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ) / η := by
        rw [le_div_iff₀ hη_pos, mul_comm]
        exact hη
      have hm := mul_le_mul_of_nonneg_right hK_div (le_of_lt hlog4_pos)
      have hrhs : (K : ℝ) / η * Real.log 4 = (K : ℝ) * ((1 / η) * Real.log 4) := by ring
      linarith
    have hn_split : (n : ℝ) * Real.log 4 = Real.log 4 + ((n - 1 : ℕ) : ℝ) * Real.log 4 := by
      rw [hnm1_cast]; ring
    rw [mul_add]
    linarith
  have h4n_lt : (4 : ℝ) ^ n < (p * (4 : ℝ) ^ (1 / η)) ^ K := by
    have hlog_lhs : Real.log ((4 : ℝ) ^ n) = (n : ℝ) * Real.log 4 := Real.log_pow 4 n
    have hlog_rhs :
        Real.log ((p * (4 : ℝ) ^ (1 / η)) ^ K) =
          (K : ℝ) * (Real.log p + (1 / η) * Real.log 4) := by
      rw [Real.log_pow, Real.log_mul (ne_of_gt hp_pos) (ne_of_gt h4pow_pos),
        Real.log_rpow (by norm_num : (0 : ℝ) < 4)]
    have hlog_ineq : Real.log ((4 : ℝ) ^ n) < Real.log ((p * (4 : ℝ) ^ (1 / η)) ^ K) := by
      rw [hlog_lhs, hlog_rhs]
      exact hlog_lt
    have hexp := Real.exp_lt_exp.mpr hlog_ineq
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hthr : (4 : ℝ) ^ n < (δ * (n : ℝ) * r_n) ^ K :=
    lt_of_lt_of_le h4n_lt (pow_le_pow_left₀ (by positivity) (le_of_lt hbase_gt) K)
  exact lock3_capacity_exceeds_one hP.hn (invCrit ζ) hL_pos hr_pos hM_pos (le_of_lt hδ_pos)
    hL_ge hL3.hK hcap hRmax hthr

/-! ### Part 3: Unified Wave-10 Threshold `N₀(1/2, 1/2) ≤ 7.85 × 10^10` -/

/-- Wave-10 Chebyshev-free `V_cut = 0.55` Lock-2 threshold `140 * R₀ ^ 4 + 60001`. -/
noncomputable def nLock2Wave10 (R₀ : ℝ) : ℝ :=
  140 * R₀ ^ 4 + 60001

/-- Wave-10 `0.98`-allocated 2nd-order Lock-1 algebraic threshold. -/
noncomputable def nLock1AlgWave10 (R₀ Δ_lo : ℝ) : ℝ :=
  max (1 / ((98 / 100 : ℝ) * Δ_lo) + 2)
    (Real.sqrt (((308 / 100 : ℝ) * R₀ ^ 4 + (207 / 100 : ℝ) * R₀ ^ 3) /
      ((8 / 1000 : ℝ) * Δ_lo)) + 2)

/-- Wave-10 Valley-Bridge `O(R₀^4 log R₀)` Lock-1 exponential threshold evaluated at
    fixed-point reference `N_ref`. -/
noncomputable def nLock1ExpWave10 (R₀ c_star Δ_lo N_ref : ℝ) : ℝ :=
  max (200 * R₀ ^ 2 * Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_lo)) + 2)
    ((1 / ((999 / 1000 : ℝ) * c_star)) *
      Real.log ((65 / 10 : ℝ) * R₀ * N_ref ^ 2 / ((4 / 1000 : ℝ) * Δ_lo)) + 2)

/-- Unified Wave-10 effective threshold `N₀` taking the explicit maximum over all three locks:
    `max N_Lock3 (max N_Lock2 (max N_Lock1_alg N_Lock1_exp))`. -/
noncomputable def N0_wave10 (δ η c_star Δ_lo N_ref : ℝ) : ℝ :=
  max (nLock3Wave10 δ η)
    (max (nLock2Wave10 (r0Wave9 δ η))
      (max (nLock1AlgWave10 (r0Wave9 δ η) Δ_lo)
        (nLock1ExpWave10 (r0Wave9 δ η) c_star Δ_lo N_ref)))

/-- Exact Wave-10 Valley-Bridge escape depth `c_*(32.032)` at `(δ, η) = (1 / 2, 1 / 2)`. -/
noncomputable def cStarWave10HalfHalf : ℝ :=
  ((13566 / 1000000 : ℝ) / (r0Wave9 (1 / 2) (1 / 2)) ^ 4) * (5944 / 100000 : ℝ) /
    (Real.log 2 + (37 / 100 : ℝ) / (805 / 10 : ℝ) ^ 2 + 1 / r0Wave9 (1 / 2) (1 / 2))

/-- Exact Wave-10 quantitative P1 modulus margin `Δ_lo(32.032) = 3.268 × 10⁻¹⁰` at `(1 / 2, 1 / 2)`. -/
noncomputable def deltaLoWave10HalfHalf : ℝ :=
  (3268 : ℝ) / (10 : ℝ) ^ 13

/-- Unified Wave-10 effective threshold `N₀(1/2, 1/2)` across all three locks at
    fixed-point reference `7.85 × 10^10`. -/
noncomputable def N0_wave10_half_half : ℝ :=
  N0_wave10 (1 / 2) (1 / 2) cStarWave10HalfHalf deltaLoWave10HalfHalf 78500000000

/-- **Tightened Wave-10 Exponential Lock Bound `< 7.85 × 10^10`** (sharpening
    `ValleyBridgeCore.n0_wave10_half_half_lt_7_9e10` via `A / B ≤ (74 / 100) * 2 ^ 120` and
    `GraceHeawoodUnivalence.neg_log_one_sub_ge_add_sq_div_two` at `s = 26 / 100`):
      1. `nLock1ExpWave10 < 7.85 × 10^10`;
      2. Fixed-point verification at `N = 7.85 × 10^10`:
           `6.5 * R₀ * N^2 * exp (-0.999 * c_star * (N - 1)) < 0.004 * Δ_lo`. -/
theorem nLock1ExpWave10_half_half_lt_7_85e10 :
    nLock1ExpWave10 (r0Wave9 (1 / 2) (1 / 2)) cStarWave10HalfHalf
        deltaLoWave10HalfHalf 78500000000 < 78500000000 ∧
    (65 / 10 : ℝ) * r0Wave9 (1 / 2) (1 / 2) * (78500000000 : ℝ) ^ 2 *
      Real.exp (-((999 / 1000 : ℝ) * cStarWave10HalfHalf * (78500000000 - 1))) <
      (4 / 1000 : ℝ) * deltaLoWave10HalfHalf := by
  unfold nLock1ExpWave10 cStarWave10HalfHalf deltaLoWave10HalfHalf
  have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
  rw [hR₀]
  set R₀ : ℝ := 32032 / 1000
  set R₁_min : ℝ := 805 / 10
  set C₄_lo : ℝ := 13566 / 1000000
  set mf_sc_lo : ℝ := 5944 / 100000
  set c_star : ℝ :=
    (C₄_lo / R₀ ^ 4) * mf_sc_lo / (Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀)
  set Δ_lo : ℝ := (3268 : ℝ) / (10 : ℝ) ^ 13
  set N : ℝ := 78500000000
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 6932 / 10000 := log_two_lt_6932_div_10000
  -- Branch 1: `200 * R₀ ^ 2 * log (3.05 / (0.004 * Δ_lo)) + 2 < 78500000000`.
  have hexp1_lt :
      200 * R₀ ^ 2 * Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_lo)) + 2 < N := by
    have hr_pos : 0 < (305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_lo) := by
      dsimp only [Δ_lo]; norm_num
    have hr_le : (305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_lo) ≤ (2 : ℝ) ^ (42 : ℕ) := by
      dsimp only [Δ_lo]; norm_num
    have hlog_le : Real.log ((305 / 100 : ℝ) / ((4 / 1000 : ℝ) * Δ_lo)) < 42 * (6932 / 10000 : ℝ) := by
      have h1 := Real.log_le_log hr_pos hr_le
      rw [Real.log_pow] at h1
      have hcast : ((42 : ℕ) : ℝ) = 42 := by norm_num
      rw [hcast] at h1
      linarith
    have hmul := mul_lt_mul_of_pos_left hlog_le (by dsimp only [R₀]; norm_num : 0 < 200 * R₀ ^ 2)
    have hnum : 200 * R₀ ^ 2 * (42 * (6932 / 10000 : ℝ)) + 2 < N := by
      dsimp only [R₀, N]; norm_num
    linarith
  -- Branch 2: lower bound `c_lo < c_star` and sharper log bound via `74/100 * 2^120`.
  have hden_pos : 0 < Real.log 2 + (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ := by
    have h1 : 0 < (37 / 100 : ℝ) / R₁_min ^ 2 + 1 / R₀ := by dsimp only [R₁_min, R₀]; norm_num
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
  have hAB_le : A / B ≤ (74 / 100 : ℝ) * (2 : ℝ) ^ (120 : ℕ) := by
    dsimp only [A, B, R₀, N, Δ_lo]; norm_num
  have hlog74_le : Real.log (74 / 100 : ℝ) ≤ -((26 / 100 : ℝ) + (26 / 100 : ℝ) ^ 2 / 2) := by
    have h := neg_log_one_sub_ge_add_sq_div_two
      (by norm_num : (0 : ℝ) ≤ 26 / 100) (by norm_num : (26 / 100 : ℝ) < 1)
    have hsub : (1 : ℝ) - 26 / 100 = 74 / 100 := by norm_num
    rw [hsub] at h
    linarith
  have hlogAB_lt :
      Real.log (A / B) < 120 * (6932 / 10000 : ℝ) - ((26 / 100 : ℝ) + (26 / 100 : ℝ) ^ 2 / 2) := by
    have h1 := Real.log_le_log hAB_pos hAB_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hcast : ((120 : ℕ) : ℝ) = 120 := by norm_num
    rw [hcast] at h1
    linarith
  have hE_gt2 : Real.log (A / B) < (999 / 1000 : ℝ) * c_star * (N - 2) := by
    have hnum_lt :
        120 * (6932 / 10000 : ℝ) - ((26 / 100 : ℝ) + (26 / 100 : ℝ) ^ 2 / 2) <
          (999 / 1000 : ℝ) * c_lo * (N - 2) := by
      dsimp only [c_lo, C₄_lo, mf_sc_lo, R₁_min, R₀, N]; norm_num
    have hmono : (999 / 1000 : ℝ) * c_lo * (N - 2) < (999 / 1000 : ℝ) * c_star * (N - 2) := by
      have hNm2_pos : 0 < N - 2 := by dsimp only [N]; norm_num
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hcstar_gt (by norm_num : (0 : ℝ) < 999 / 1000)) hNm2_pos
    linarith
  have hE_gt1 : Real.log (A / B) < (999 / 1000 : ℝ) * c_star * (N - 1) := by
    have hcs_pos : 0 < (999 / 1000 : ℝ) * c_star := by positivity
    have hstep : (999 / 1000 : ℝ) * c_star * (N - 2) < (999 / 1000 : ℝ) * c_star * (N - 1) :=
      mul_lt_mul_of_pos_left (by linarith) hcs_pos
    linarith
  have hexp2_lt : (1 / ((999 / 1000 : ℝ) * c_star)) * Real.log (A / B) + 2 < N := by
    have hcs_pos : 0 < (999 / 1000 : ℝ) * c_star := by positivity
    have hdiv_lt : Real.log (A / B) / ((999 / 1000 : ℝ) * c_star) < N - 2 := by
      rw [div_lt_iff₀ hcs_pos, mul_comm]; exact hE_gt2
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
  exact ⟨max_lt hexp1_lt hexp2_lt, hexp_bound⟩

/-- **Single Unified Lean Theorem Computing `N₀(1/2, 1/2) ≤ 7.85 × 10^10`**:
    Combines all three locks (`N_Lock3`, `N_Lock2`, `N_Lock1_alg`, `N_Lock1_exp`) into one
    unified maximum `N0_wave10_half_half` and certifies `N0_wave10_half_half ≤ 78500000000`
    (in fact strictly `< 78500000000`). -/
theorem effective_N0_half_half_le_7_85e10 :
    N0_wave10_half_half ≤ 78500000000 ∧ N0_wave10_half_half < 78500000000 := by
  have hlt : N0_wave10_half_half < 78500000000 := by
    unfold N0_wave10_half_half N0_wave10
    have hR₀ : r0Wave9 (1 / 2) (1 / 2) = 32032 / 1000 := r0_wave9_eval_half_half.1
    -- Lock 3: `< 7.8 × 10^7 < 7.85 × 10^10`.
    have hL3 : nLock3Wave10 (1 / 2) (1 / 2) < 78500000000 := by
      unfold nLock3Wave10
      have h1 := rouche_lock3_n_threshold_half_half
      dsimp only at h1
      refine max_lt (lt_trans h1.1 (by norm_num))
        (max_lt (lt_trans h1.2 (by norm_num)) (by norm_num))
    -- Lock 2: `< 1.5 × 10^8 < 7.85 × 10^10`.
    have hL2 : nLock2Wave10 (r0Wave9 (1 / 2) (1 / 2)) < 78500000000 := by
      unfold nLock2Wave10
      rw [hR₀]; norm_num
    -- Lock 1 algebraic: `< 3.2 × 10^9 < 7.85 × 10^10`.
    have hL1_alg :
        nLock1AlgWave10 (r0Wave9 (1 / 2) (1 / 2)) deltaLoWave10HalfHalf < 78500000000 := by
      unfold nLock1AlgWave10 deltaLoWave10HalfHalf
      rw [hR₀]
      refine max_lt (by norm_num) ?_
      have hsq :
          ((308 / 100 : ℝ) * (32032 / 1000 : ℝ) ^ 4 + (207 / 100 : ℝ) * (32032 / 1000 : ℝ) ^ 3) /
            ((8 / 1000 : ℝ) * ((3268 : ℝ) / (10 : ℝ) ^ 13)) ≤ (3000000000 : ℝ) ^ 2 := by
        norm_num
      have hsqrt :
          Real.sqrt (((308 / 100 : ℝ) * (32032 / 1000 : ℝ) ^ 4 +
              (207 / 100 : ℝ) * (32032 / 1000 : ℝ) ^ 3) /
            ((8 / 1000 : ℝ) * ((3268 : ℝ) / (10 : ℝ) ^ 13))) ≤ 3000000000 := by
        calc Real.sqrt _ ≤ Real.sqrt ((3000000000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 3000000000 := Real.sqrt_sq (by norm_num)
      linarith
    -- Lock 1 exponential: `< 7.85 × 10^10`.
    have hL1_exp := nLock1ExpWave10_half_half_lt_7_85e10.1
    exact max_lt hL3 (max_lt hL2 (max_lt hL1_alg hL1_exp))
  exact ⟨le_of_lt hlt, hlt⟩

/-! ### Part 4: Real `Polynomial ℂ` Statement & Assembly of Effective Main Theorem 1 -/

/-- Named complex-analytic hypothesis for **Lock 1** (USGC + Quantitative Conjecture P1 +
    Valley Bridge contour descent, Sections 5 & 7 and Theorem 6''' of the paper) on a real
    `P : Polynomial ℂ`: in the high-variance, non-zero-mean regime
    `1 / R₀ < ‖meanW‖` and `V_cut < (1 / ‖meanW‖) ^ 2 * varAbs`, once
    `max N_L1_alg N_L1_exp ≤ n`, we have `1 < dualSmaleMaxPoly P n hn ζ`. -/
structure Lock1EffectiveAnalyticHyp (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) (R₀ V_cut N_L1_alg N_L1_exp : ℝ) : Prop where
  exceeds_one :
    1 / R₀ < ‖meanW (n - 1) (invCrit ζ)‖ →
    V_cut < (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 * varAbs (n - 1) (invCrit ζ) →
    max N_L1_alg N_L1_exp ≤ (n : ℝ) →
    1 < dualSmaleMaxPoly P n hn ζ

/-- Named complex-analytic hypothesis for **Lock 2** (Chebyshev-free `V_cut = 0.55` Upgraded
    `W₂` Lock 2 + Centered Local Ball, Section 4 and Theorem 5''' of the paper) on a real
    `P : Polynomial ℂ`: in the low-variance, non-zero-mean regime
    `1 / R₀ < ‖meanW‖` and `(1 / ‖meanW‖) ^ 2 * varAbs ≤ V_cut`, once
    `N_L2 ≤ n`, we have `1 < dualSmaleMaxPoly P n hn ζ`. -/
structure Lock2EffectiveAnalyticHyp (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) (R₀ V_cut N_L2 : ℝ) : Prop where
  exceeds_one :
    1 / R₀ < ‖meanW (n - 1) (invCrit ζ)‖ →
    (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 * varAbs (n - 1) (invCrit ζ) ≤ V_cut →
    N_L2 ≤ (n : ℝ) →
    1 < dualSmaleMaxPoly P n hn ζ

/-- **Effective Main Theorem 1 for Real `P : Polynomial ℂ` (Main-Theorem-4 Lock 3 Variant)**:
    Discharges Lock 3 directly inside Lean via `lock3_strict_gt_one_poly` (from Main Theorem 4's
    `1 / 10` principal univalence radius) and exhaustively dispatches Lock 1 and Lock 2 across
    the `R₀ = r0Main4 δ η`, `V_cut = 55 / 100` three-regime partition. -/
theorem main_theorem_1_from_lock3_main4_poly {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ η N_L2 N_L1_alg N_L1_exp : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : max (nLock3Main4 δ η) (max N_L2 (max N_L1_alg N_L1_exp)) ≤ (n : ℝ))
    (hL3 : Lock3CapacityAnalyticInput P n hP.hn ζ δ K)
    (hL2 : Lock2EffectiveAnalyticHyp P n hP.hn ζ (r0Main4 δ η) (55 / 100) N_L2)
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Main4 δ η) (55 / 100) N_L1_alg N_L1_exp) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  have hn_L3 : nLock3Main4 δ η ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn_L2 : N_L2 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hn_L1 : max N_L1_alg N_L1_exp ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  exact effective_main_theorem_assembly_n (invCrit ζ)
    (m₀ := 1 / r0Main4 δ η) (V₀ := 55 / 100)
    (fun hsmall => lock3_strict_gt_one_poly hP hδ_pos hη_pos hL3 hη hsmall hn_L3)
    (fun hmean hvar => hL2.exceeds_one hmean hvar hn_L2)
    (fun hmean hvar => hL1.exceeds_one hmean hvar hn_L1)

/-- **Effective Main Theorem 1 for Real `P : Polynomial ℂ` (Wave-10 Valley-Bridge Assembly)**:
    For every normalized degree-`n` Dual Smale polynomial `P : Polynomial ℂ` with critical
    points `ζ : Fin (n - 1) → ℂ`, non-origin-collapsing `η * (n - 1) ≤ #{k : δ ≤ ‖(ζ k)⁻¹‖}`,
    and degree `n ≥ N0_wave10 δ η c_star Δ_lo N_ref`, discharging Lock 3 directly via
    `lock3_rouche_strict_gt_one_poly` and dispatching the named Lock 1 (`V > 0.55`) and
    Lock 2 (`V ≤ 0.55`) analytic hypotheses yields:
      `1 < dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem main_theorem_1_effective_poly {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ} {δ η c_star Δ_lo N_ref : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : N0_wave10 δ η c_star Δ_lo N_ref ≤ (n : ℝ))
    (hL3 : Lock3RoucheAnalyticInput P n hP.hn ζ δ η K)
    (hL2 : Lock2EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 δ η) (55 / 100)
      (nLock2Wave10 (r0Wave9 δ η)))
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 δ η) (55 / 100)
      (nLock1AlgWave10 (r0Wave9 δ η) Δ_lo)
      (nLock1ExpWave10 (r0Wave9 δ η) c_star Δ_lo N_ref)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  unfold N0_wave10 at hn_ge
  have hn_L3 : nLock3Wave10 δ η ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn_L2 : nLock2Wave10 (r0Wave9 δ η) ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hn_L1 :
      max (nLock1AlgWave10 (r0Wave9 δ η) Δ_lo)
        (nLock1ExpWave10 (r0Wave9 δ η) c_star Δ_lo N_ref) ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  exact effective_main_theorem_assembly_n (invCrit ζ)
    (m₀ := 1 / r0Wave9 δ η) (V₀ := 55 / 100)
    (fun hsmall => lock3_rouche_strict_gt_one_poly hP hδ_pos hη_pos hL3 hη hsmall hn_L3)
    (fun hmean hvar => hL2.exceeds_one hmean hvar hn_L2)
    (fun hmean hvar => hL1.exceeds_one hmean hvar hn_L1)

/-- **Concrete `(δ, η) = (1/2, 1/2)` Effective Main Theorem 1 at `n ≥ 7.85 × 10^10`**:
    Directly combines `effective_N0_half_half_le_7_85e10` and `main_theorem_1_effective_poly`
    on a real `P : Polynomial ℂ`. -/
theorem main_theorem_1_half_half_effective_poly {P : Polynomial ℂ} {n K : ℕ}
    {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hη : (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : (78500000000 : ℝ) ≤ (n : ℝ))
    (hL3 : Lock3RoucheAnalyticInput P n hP.hn ζ (1 / 2) (1 / 2) K)
    (hL2 : Lock2EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 (1 / 2) (1 / 2)) (55 / 100)
      (nLock2Wave10 (r0Wave9 (1 / 2) (1 / 2))))
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 (1 / 2) (1 / 2)) (55 / 100)
      (nLock1AlgWave10 (r0Wave9 (1 / 2) (1 / 2)) deltaLoWave10HalfHalf)
      (nLock1ExpWave10 (r0Wave9 (1 / 2) (1 / 2)) cStarWave10HalfHalf
        deltaLoWave10HalfHalf 78500000000)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  main_theorem_1_effective_poly hP (by norm_num) (by norm_num) hη
    (le_trans effective_N0_half_half_le_7_85e10.1 hn_ge) hL3 hL2 hL1

end DualSmaleAsymptotic
