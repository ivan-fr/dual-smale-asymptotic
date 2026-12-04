/-
  DualSmaleAsymptotic/UnconditionalLock2.lean

  Module 28 — 100% Unconditional Lean 4 Kernel Proof of Wave-10 Lock 2
  (`V_cut = 55 / 100`, `N_L2 = 140 * R₀ ^ 4 + 60001`) for Any Actual Mathlib
  Polynomial `P : Polynomial ℂ`, Completely Eliminating `Lock2EffectiveAnalyticHyp`!

  Mathematical Architecture (100% unconditional inside the Lean 4 kernel):
    1. Exact Integral Representation & Elementary 1D FTC Bounds:
         - Scale equivariance `meanW_scale` and `varAbs_scale`.
         - Exact quotient integral identity `dualSmaleQuotient_eq_integral`:
             `dualSmaleQuotient n v j = ∫ t in (0 : ℝ)..1, ∏ k, (1 - t * v k)` when `v j = 1`.
         - Exact main-term FTC integral `integral_one_sub_pow_main`:
             `(n : ℂ) * ∫ t in (0 : ℝ)..t₀, (1 - t * u) ^ (n - 1) = (1 - (1 - t₀ * u) ^ n) / u`.
         - Elementary factorial & geometric exponential tail bounds:
             `pow_div_factorial_le_exp`, `exp_neg_le_factorial_div_pow`,
             `exp_neg_nat_le_three_eighths_pow`, `exp_two_elevenths_le_six_fifths`.
         - Master Split Integral Lower Bound `norm_nQ_ge_of_split`: combines the main term,
           boundary decay, centered Weierstrass perturbation error on `[0, t₀]` (via Module 2
           and explicit gamma FTC antiderivative), and AM–GM tail decay on `[t₀, 1]`
           (via Module 2's `amgm_tail_decay_avg`).
    2. Centered Local Ball Bridge (`centered_local_ball_strict_gt_one_w`):
         - Connects `dualSmaleQuotient` directly to Module 8's `centeredCoreFactor` (via the
           exact polynomial Beta-integral expansion) and bounds the segment remainder `Δ j`
           by `((n : ℝ) / 2) * (2 / 3) ^ (n - 2) * ‖d j‖ ^ 2` using Module 8's
           `segment_remainder_factor_bound`, then closes via `centered_local_ball_mean_sq_gt_one`.
    3. Branch 1 (`88 / 100 ≤ (1 / z_*).re`):
         - Subbranch 1a (`R ≤ 105 / 100`): inside the `1 / 4`-ball closed by
           `centered_local_ball_strict_gt_one_w`; outside the `1 / 4`-ball closed by
           `norm_nQ_ge_of_split` at `t₀ = 1 / 40`.
         - Subbranch 1b (`105 / 100 < R`): closed by `norm_nQ_ge_of_split` at `t₀ = 2 / 25`
           and Module 17's `lock2_wave10_vcut_margins`.
    4. Branch 2 (`(1 / z_*).re < 88 / 100`):
         - Chebyshev-free non-empty half-plane set `S = {k | 83 / 100 ≤ (u k / z_*).re}`
           (Module 17's `chebyshev_free_nonempty_set`), modulus maximizer `j_* ∈ S`, and
           Module 13's `variance_modulus_miracle` yielding `1 ≤ M` and
           `V ≤ ((R + 1) ^ 2 / (34 / 100)) * (M ^ 2 - 1)`.
         - Subbranch 2.1 (`M ≤ 105 / 100`): closed by `norm_nQ_ge_of_split` at `t₀ = 1 / (12 * R)`.
         - Subbranch 2.2 (`105 / 100 < M`): closed by `norm_nQ_ge_of_split` at `t₀ = M / (12 * R)`.
    5. Unconditional Lock 2 & Main Theorem 1 Assemblies:
         - `lock2_wave10_unconditional_poly` & `lock2EffectiveAnalyticHyp_unconditional`
           (completely discharging `Lock2EffectiveAnalyticHyp`).
         - `main_theorem_1_effective_unconditional_lock2_poly`,
           `main_theorem_1_half_half_unconditional_lock2_poly`, and
           `main_theorem_1_from_lemniscate_and_unconditional_lock2_poly` (with Lock 2
           100% unconditional inside Lean 4!).
-/

import DualSmaleAsymptotic.Basic
import DualSmaleAsymptotic.WeierstrassAndStability
import DualSmaleAsymptotic.CenteredLocalBallCore
import DualSmaleAsymptotic.EffectiveLockCore
import DualSmaleAsymptotic.EffectiveThresholdAssembly
import DualSmaleAsymptotic.N0CrusherCore
import DualSmaleAsymptotic.ValleyBridgeCore
import DualSmaleAsymptotic.MainTheoremAndLock3
import DualSmaleAsymptotic.PrincipalUnivalenceLock3
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex MeasureTheory

namespace DualSmaleAsymptotic

/-! ### Part 1: Scaling, Elementary Finset/Polynomial FTC, & Master Split Integral Bound -/

/-- Scale equivariance of `meanW`: `meanW m (fun k => c * w k) = c * meanW m w`. -/
theorem meanW_scale (m : ℕ) (w : Fin m → ℂ) (c : ℂ) :
    meanW m (fun k => c * w k) = c * meanW m w := by
  unfold meanW
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Scale equivariance of `varAbs`: `varAbs m (fun k => c * w k) = ‖c‖ ^ 2 * varAbs m w`. -/
theorem varAbs_scale (m : ℕ) (w : Fin m → ℂ) (c : ℂ) :
    varAbs m (fun k => c * w k) = ‖c‖ ^ 2 * varAbs m w := by
  unfold varAbs
  rw [meanW_scale]
  have hterm : ∀ k : Fin m, ‖c * w k - c * meanW m w‖ ^ 2 = ‖c‖ ^ 2 * ‖w k - meanW m w‖ ^ 2 := by
    intro k
    rw [← mul_sub, norm_mul, mul_pow]
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma l2_div_le_div {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : 0 < d) (hdc : d ≤ c) : a / c ≤ b / d := by
  have hc : 0 < c := lt_of_lt_of_le hd hdc
  rw [div_le_div_iff₀ hc hd]
  exact mul_le_mul hab hdc (le_of_lt hd) (le_trans ha hab)

private lemma l2_one_le_pow {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : (1 : ℝ) ≤ x ^ k := by
  simpa [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx k

private lemma l2_continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert a s, f i x) =
        fun x : ℝ => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma l2_continuous_finset_prod_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ)))
  | @insert a s ha ih =>
    have hfun : (fun x : ℝ => ∏ i ∈ insert a s, f i x) =
        fun x : ℝ => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma l2_hasDerivAt_finset_sum_c {ι : Type*} (s : Finset ι)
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

private lemma l2_poly_eval_prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℂ) (z : ℂ) :
    (∏ i ∈ s, p i).eval z = ∏ i ∈ s, (p i).eval z := by
  change (Polynomial.evalRingHom z) (∏ i ∈ s, p i) = ∏ i ∈ s, (Polynomial.evalRingHom z) (p i)
  exact map_prod (Polynomial.evalRingHom z) p s

private lemma l2_exists_poly_antideriv (Q : Polynomial ℂ) :
    ∃ F : Polynomial ℂ, F.eval 0 = 0 ∧ Polynomial.derivative F = Q := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ⟨Fp, hFp0, hFpd⟩ ⟨Fq, hFq0, hFqd⟩
    refine ⟨Fp + Fq, ?_, ?_⟩
    · simp [Polynomial.eval_add, hFp0, hFq0]
    · rw [Polynomial.derivative_add, hFpd, hFqd]
  · intro k c
    refine ⟨Polynomial.monomial (k + 1) (c / ((k + 1 : ℕ) : ℂ)), ?_, ?_⟩
    · simp [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero k)]
    · have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      apply Polynomial.funext
      intro z
      simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial]
      field_simp [hne]

private lemma l2_continuous_poly_eval_real (Q : Polynomial ℂ) :
    Continuous (fun t : ℝ => Q.eval (t : ℂ)) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    have h : (fun t : ℝ => (p + q).eval (t : ℂ)) =
        fun t : ℝ => p.eval (t : ℂ) + q.eval (t : ℂ) := by
      ext t; exact Polynomial.eval_add
    rw [h]
    exact ihp.add ihq
  · intro k c
    have h : (fun t : ℝ => (Polynomial.monomial k c).eval (t : ℂ)) =
        fun t : ℝ => c * (t : ℂ) ^ k := by
      ext t; exact Polynomial.eval_monomial
    rw [h]
    exact continuous_const.mul (Complex.continuous_ofReal.pow k)

private lemma l2_hasDerivAt_poly_eval_real (F : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.eval (s : ℂ)) ((Polynomial.derivative F).eval (t : ℂ)) t := by
  refine Polynomial.induction_on' F ?_ ?_
  · intro p q ihp ihq
    have h : (fun s : ℝ => (p + q).eval (s : ℂ)) =
        fun s : ℝ => p.eval (s : ℂ) + q.eval (s : ℂ) := by
      ext s; exact Polynomial.eval_add
    rw [h, Polynomial.derivative_add, Polynomial.eval_add]
    exact ihp.add ihq
  · intro k c
    cases k with
    | zero =>
      have h : (fun s : ℝ => (Polynomial.monomial 0 c).eval (s : ℂ)) = fun _ => c := by
        ext s; simp
      rw [h]
      refine (hasDerivAt_const t c).congr_deriv ?_
      simp
    | succ m =>
      have hpow : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        refine ((hasDerivAt_id' t).pow (m + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one]
      have hsmul := hpow.smul_const c
      have h : (fun s : ℝ => (Polynomial.monomial (m + 1) c).eval (s : ℂ)) =
          fun s : ℝ => (s ^ (m + 1) : ℝ) • c := by
        ext s
        simp only [Polynomial.eval_monomial, Complex.real_smul, Complex.ofReal_pow]
        ring
      rw [h]
      refine hsmul.congr_deriv ?_
      simp only [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.eval_monomial,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
      ring

private lemma l2_continuous_seg_pow_re_im (z₁ d : ℂ) :
    ∀ k : ℕ,
      Continuous (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re) ∧
      Continuous (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).im)
  | 0 => by
    constructor
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ 0).re) = fun _ => (1 : ℝ) := by ext s; simp
      rw [h]; exact continuous_const
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ 0).im) = fun _ => (0 : ℝ) := by ext s; simp
      rw [h]; exact continuous_const
  | k + 1 => by
    have ih := l2_continuous_seg_pow_re_im z₁ d k
    have hγ_re : Continuous (fun s : ℝ => (z₁ + (s : ℂ) * d).re) := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).re) = fun s : ℝ => z₁.re + s * d.re := by
        ext s; simp [Complex.add_re, Complex.mul_re]
      rw [h]; fun_prop
    have hγ_im : Continuous (fun s : ℝ => (z₁ + (s : ℂ) * d).im) := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).im) = fun s : ℝ => z₁.im + s * d.im := by
        ext s; simp [Complex.add_im, Complex.mul_im]
      rw [h]; fun_prop
    constructor
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).re) =
          fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).re -
            ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).im := by
        ext s; rw [pow_succ, Complex.mul_re ((z₁ + (s : ℂ) * d) ^ k) (z₁ + (s : ℂ) * d)]
      rw [h]
      exact (ih.1.mul hγ_re).sub (ih.2.mul hγ_im)
    · have h : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).im) =
          fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).im +
            ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).re := by
        ext s; rw [pow_succ, Complex.mul_im ((z₁ + (s : ℂ) * d) ^ k) (z₁ + (s : ℂ) * d)]
      rw [h]
      exact (ih.1.mul hγ_im).add (ih.2.mul hγ_re)

private lemma l2_continuous_poly_eval_seg_re_im (Q : Polynomial ℂ) (z₁ d : ℂ) :
    Continuous (fun s : ℝ => (Q.eval (z₁ + (s : ℂ) * d)).re) ∧
    Continuous (fun s : ℝ => (Q.eval (z₁ + (s : ℂ) * d)).im) := by
  refine Polynomial.induction_on' Q ?_ ?_
  · intro p q ihp ihq
    constructor
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).re + (q.eval (z₁ + (s : ℂ) * d)).re := by
        ext s; simp [Polynomial.eval_add]
      rw [h]; exact ihp.1.add ihq.1
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).im + (q.eval (z₁ + (s : ℂ) * d)).im := by
        ext s; simp [Polynomial.eval_add]
      rw [h]; exact ihp.2.add ihq.2
  · intro k c
    have hpow := l2_continuous_seg_pow_re_im z₁ d k
    constructor
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).re -
            c.im * ((z₁ + (s : ℂ) * d) ^ k).im := by
        ext s; rw [Polynomial.eval_monomial, Complex.mul_re c ((z₁ + (s : ℂ) * d) ^ k)]
      rw [h]; exact (continuous_const.mul hpow.1).sub (continuous_const.mul hpow.2)
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).im +
            c.im * ((z₁ + (s : ℂ) * d) ^ k).re := by
        ext s; rw [Polynomial.eval_monomial, Complex.mul_im c ((z₁ + (s : ℂ) * d) ^ k)]
      rw [h]; exact (continuous_const.mul hpow.2).add (continuous_const.mul hpow.1)

private lemma l2_hasDerivAt_seg_pow_re_im (z₁ d : ℂ) (t : ℝ) :
    ∀ k : ℕ,
      HasDerivAt (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re)
        (((k : ℂ) * (z₁ + (t : ℂ) * d) ^ (k - 1) * d).re) t ∧
      HasDerivAt (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).im)
        (((k : ℂ) * (z₁ + (t : ℂ) * d) ^ (k - 1) * d).im) t
  | 0 => by
    constructor
    · simpa using hasDerivAt_const t (1 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  | k + 1 => by
    have ih := l2_hasDerivAt_seg_pow_re_im z₁ d t k
    have hγ_re : HasDerivAt (fun s : ℝ => (z₁ + (s : ℂ) * d).re) d.re t := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).re) = fun s : ℝ => z₁.re + s * d.re := by
        ext s; simp [Complex.add_re, Complex.mul_re]
      rw [h]
      exact (((hasDerivAt_id' t).mul_const d.re).const_add z₁.re).congr_deriv (one_mul d.re)
    have hγ_im : HasDerivAt (fun s : ℝ => (z₁ + (s : ℂ) * d).im) d.im t := by
      have h : (fun s : ℝ => (z₁ + (s : ℂ) * d).im) = fun s : ℝ => z₁.im + s * d.im := by
        ext s; simp [Complex.add_im, Complex.mul_im]
      rw [h]
      exact (((hasDerivAt_id' t).mul_const d.im).const_add z₁.im).congr_deriv (one_mul d.im)
    have hre_fun : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).re) =
        fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).re -
          ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).im := by
      ext s; rw [pow_succ, Complex.mul_re ((z₁ + (s : ℂ) * d) ^ k) (z₁ + (s : ℂ) * d)]
    have him_fun : (fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ (k + 1)).im) =
        fun s : ℝ => ((z₁ + (s : ℂ) * d) ^ k).re * (z₁ + (s : ℂ) * d).im +
          ((z₁ + (s : ℂ) * d) ^ k).im * (z₁ + (s : ℂ) * d).re := by
      ext s; rw [pow_succ, Complex.mul_im ((z₁ + (s : ℂ) * d) ^ k) (z₁ + (s : ℂ) * d)]
    set z : ℂ := z₁ + (t : ℂ) * d
    set q : ℂ := (k : ℂ) * z ^ (k - 1) * d
    have hkey : q * z + z ^ k * d = ((k + 1 : ℕ) : ℂ) * z ^ k * d := by
      dsimp only [q]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
    constructor
    · rw [hre_fun]
      refine ((ih.1.mul hγ_re).sub (ih.2.mul hγ_im)).congr_deriv ?_
      have hre_key : (q * z).re + (z ^ k * d).re = (((k + 1 : ℕ) : ℂ) * z ^ k * d).re := by
        rw [← Complex.add_re, hkey]
      rw [Complex.mul_re q z, Complex.mul_re (z ^ k) d] at hre_key
      rw [Nat.add_sub_cancel]
      change q.re * z.re + (z ^ k).re * d.re - (q.im * z.im + (z ^ k).im * d.im) =
        (((k + 1 : ℕ) : ℂ) * z ^ k * d).re
      linarith
    · rw [him_fun]
      refine ((ih.1.mul hγ_im).add (ih.2.mul hγ_re)).congr_deriv ?_
      have him_key : (q * z).im + (z ^ k * d).im = (((k + 1 : ℕ) : ℂ) * z ^ k * d).im := by
        rw [← Complex.add_im, hkey]
      rw [Complex.mul_im q z, Complex.mul_im (z ^ k) d] at him_key
      rw [Nat.add_sub_cancel]
      change q.re * z.im + (z ^ k).re * d.im + (q.im * z.re + (z ^ k).im * d.re) =
        (((k + 1 : ℕ) : ℂ) * z ^ k * d).im
      linarith

private lemma l2_hasDerivAt_poly_eval_seg_re_im (P : Polynomial ℂ) (z₁ d : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (P.eval (z₁ + (s : ℂ) * d)).re)
      (((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) * d).re) t ∧
    HasDerivAt (fun s : ℝ => (P.eval (z₁ + (s : ℂ) * d)).im)
      (((Polynomial.derivative P).eval (z₁ + (t : ℂ) * d) * d).im) t := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q ihp ihq
    constructor
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).re + (q.eval (z₁ + (s : ℂ) * d)).re := by
        ext s; simp [Polynomial.eval_add]
      rw [h, Polynomial.derivative_add, Polynomial.eval_add, add_mul, Complex.add_re]
      exact ihp.1.add ihq.1
    · have h : (fun s : ℝ => ((p + q).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => (p.eval (z₁ + (s : ℂ) * d)).im + (q.eval (z₁ + (s : ℂ) * d)).im := by
        ext s; simp [Polynomial.eval_add]
      rw [h, Polynomial.derivative_add, Polynomial.eval_add, add_mul, Complex.add_im]
      exact ihp.2.add ihq.2
  · intro k c
    have hpow := l2_hasDerivAt_seg_pow_re_im z₁ d t k
    set z : ℂ := z₁ + (t : ℂ) * d
    set q : ℂ := (k : ℂ) * z ^ (k - 1) * d
    have hmon : (Polynomial.derivative (Polynomial.monomial k c)).eval z * d = c * q := by
      dsimp only [q]
      simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    constructor
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).re) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).re -
            c.im * ((z₁ + (s : ℂ) * d) ^ k).im := by
        ext s; rw [Polynomial.eval_monomial, Complex.mul_re c ((z₁ + (s : ℂ) * d) ^ k)]
      rw [h]
      refine ((hpow.1.const_mul c.re).sub (hpow.2.const_mul c.im)).congr_deriv ?_
      change c.re * q.re - c.im * q.im =
        ((Polynomial.derivative (Polynomial.monomial k c)).eval z * d).re
      rw [hmon, Complex.mul_re c q]
    · have h : (fun s : ℝ => ((Polynomial.monomial k c).eval (z₁ + (s : ℂ) * d)).im) =
          fun s : ℝ => c.re * ((z₁ + (s : ℂ) * d) ^ k).im +
            c.im * ((z₁ + (s : ℂ) * d) ^ k).re := by
        ext s; rw [Polynomial.eval_monomial, Complex.mul_im c ((z₁ + (s : ℂ) * d) ^ k)]
      rw [h]
      refine ((hpow.2.const_mul c.re).add (hpow.1.const_mul c.im)).congr_deriv ?_
      change c.re * q.im + c.im * q.re =
        ((Polynomial.derivative (Polynomial.monomial k c)).eval z * d).im
      rw [hmon, Complex.mul_im c q]

private lemma l2_poly_eval_sub_norm_le_of_antideriv (F : Polynomial ℂ) (z₁ z₂ : ℂ)
    (G g : ℝ → ℝ) (hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g t) t) (hg_cont : Continuous g)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Polynomial.derivative F).eval (z₁ + (t : ℂ) * (z₂ - z₁)) * (z₂ - z₁)‖ ≤ g t) :
    ‖F.eval z₂ - F.eval z₁‖ ≤ G 1 - G 0 := by
  set w : ℂ := F.eval z₂ - F.eval z₁
  set d : ℂ := z₂ - z₁
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable 0 1)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_nonneg (by norm_num)
        (fun t ht => le_trans (norm_nonneg _) (hbound t ht))
    linarith
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set α : ℝ := w.re / ‖w‖
    set β : ℝ := w.im / ‖w‖
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : α ^ 2 + β ^ 2 = 1 := by
      dsimp only [α, β]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : α * w.re + β * w.im = ‖w‖ := by
      dsimp only [α, β]; field_simp [hr_ne]; exact hw_sq
    let u : ℝ → ℝ := fun s => (F.eval (z₁ + (s : ℂ) * d)).re
    let v : ℝ → ℝ := fun s => (F.eval (z₁ + (s : ℂ) * d)).im
    let u' : ℝ → ℝ := fun t => ((Polynomial.derivative F).eval (z₁ + (t : ℂ) * d) * d).re
    let v' : ℝ → ℝ := fun t => ((Polynomial.derivative F).eval (z₁ + (t : ℂ) * d) * d).im
    let ψ : ℝ → ℝ := fun s => G s - (α * u s + β * v s)
    let ψ' : ℝ → ℝ := fun t => g t - (α * u' t + β * v' t)
    have hψ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hdF := l2_hasDerivAt_poly_eval_seg_re_im F z₁ d t
      exact (hG t ht).sub ((hdF.1.const_mul α).add (hdF.2.const_mul β))
    have hψ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ' t := by
      intro t ht
      set q : ℂ := (Polynomial.derivative F).eval (z₁ + (t : ℂ) * d) * d
      have hq_sq : (u' t) ^ 2 + (v' t) ^ 2 = ‖q‖ ^ 2 := by
        change q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hdot_le : α * u' t + β * v' t ≤ ‖q‖ := by
        have hsq : (α * u' t + β * v' t) ^ 2 ≤ ‖q‖ ^ 2 := by
          have hid : (α * u' t + β * v' t) ^ 2 + (α * v' t - β * u' t) ^ 2 =
              (α ^ 2 + β ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, hq_sq] at hid
          linarith [sq_nonneg (α * v' t - β * u' t)]
        exact le_of_sq_le_sq hsq (norm_nonneg q)
      exact sub_nonneg.mpr (le_trans hdot_le (hbound t ht))
    have hcont : Continuous ψ' := by
      have hF' := l2_continuous_poly_eval_seg_re_im (Polynomial.derivative F) z₁ d
      have hu'_c : Continuous u' := by
        have h : u' = fun t : ℝ =>
            ((Polynomial.derivative F).eval (z₁ + (t : ℂ) * d)).re * d.re -
              ((Polynomial.derivative F).eval (z₁ + (t : ℂ) * d)).im * d.im := by
          ext t; dsimp only [u']; exact Complex.mul_re _ d
        rw [h]; exact (hF'.1.mul continuous_const).sub (hF'.2.mul continuous_const)
      have hv'_c : Continuous v' := by
        have h : v' = fun t : ℝ =>
            ((Polynomial.derivative F).eval (z₁ + (t : ℂ) * d)).re * d.im +
              ((Polynomial.derivative F).eval (z₁ + (t : ℂ) * d)).im * d.re := by
          ext t; dsimp only [v']; exact Complex.mul_im _ d
        rw [h]; exact (hF'.1.mul continuous_const).add (hF'.2.mul continuous_const)
      exact hg_cont.sub ((continuous_const.mul hu'_c).add (continuous_const.mul hv'_c))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hcont.intervalIntegrable 0 1)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ψ' t :=
      intervalIntegral.integral_nonneg (by norm_num) hψ'_nn
    have hdiff : ψ 1 - ψ 0 = (G 1 - G 0) - ‖w‖ := by
      dsimp only [ψ, u, v]
      have hz0 : z₁ + ((0 : ℝ) : ℂ) * d = z₁ := by simp
      have hz1 : z₁ + ((1 : ℝ) : ℂ) * d = z₂ := by dsimp only [d]; simp
      rw [hz0, hz1]
      have hw_re : (F.eval z₂).re - (F.eval z₁).re = w.re :=
        (Complex.sub_re (F.eval z₂) (F.eval z₁)).symm
      have hw_im : (F.eval z₂).im - (F.eval z₁).im = w.im :=
        (Complex.sub_im (F.eval z₂) (F.eval z₁)).symm
      linear_combination -α * hw_re - β * hw_im - hab_dot
    linarith

private lemma l2_norm_integral_poly_le_of_antideriv (Q : Polynomial ℂ) {a b : ℝ} (hab : a ≤ b)
    (G g : ℝ → ℝ) (hG : ∀ t ∈ Set.uIcc a b, HasDerivAt G (g t) t) (hg_cont : Continuous g)
    (hbound : ∀ t ∈ Set.Icc a b, ‖Q.eval (t : ℂ)‖ ≤ g t) :
    ‖∫ t in a..b, Q.eval (t : ℂ)‖ ≤ G b - G a := by
  obtain ⟨F, _, hFd⟩ := l2_exists_poly_antideriv Q
  have hint_eq : ∫ t in a..b, Q.eval (t : ℂ) = F.eval (b : ℂ) - F.eval (a : ℂ) := by
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => F.eval (s : ℂ)) (Q.eval (t : ℂ)) t := by
      intro t _
      rw [← hFd]
      exact l2_hasDerivAt_poly_eval_real F t
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((l2_continuous_poly_eval_real Q).intervalIntegrable a b)
  rw [hint_eq]
  set w : ℂ := F.eval (b : ℂ) - F.eval (a : ℂ)
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ t in a..b, g t :=
      intervalIntegral.integral_nonneg hab (fun t ht => le_trans (norm_nonneg _) (hbound t ht))
    linarith
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hr_ne : ‖w‖ ≠ 0 := ne_of_gt hr_pos
    set α : ℝ := w.re / ‖w‖
    set β : ℝ := w.im / ‖w‖
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab_sq : α ^ 2 + β ^ 2 = 1 := by
      dsimp only [α, β]; field_simp [hr_ne]; exact hw_sq
    have hab_dot : α * w.re + β * w.im = ‖w‖ := by
      dsimp only [α, β]; field_simp [hr_ne]; exact hw_sq
    let u : ℝ → ℝ := fun s => (F.eval (s : ℂ)).re
    let v : ℝ → ℝ := fun s => (F.eval (s : ℂ)).im
    let u' : ℝ → ℝ := fun t => (Q.eval (t : ℂ)).re
    let v' : ℝ → ℝ := fun t => (Q.eval (t : ℂ)).im
    let ψ : ℝ → ℝ := fun s => G s - (α * u s + β * v s)
    let ψ' : ℝ → ℝ := fun t => g t - (α * u' t + β * v' t)
    have hψ : ∀ t ∈ Set.uIcc a b, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hdF := l2_hasDerivAt_poly_eval_seg_re_im F 0 1 t
      have hu_eq : (fun s : ℝ => (F.eval (0 + (s : ℂ) * 1)).re) = u := by
        ext s; dsimp only [u]; simp
      have hv_eq : (fun s : ℝ => (F.eval (0 + (s : ℂ) * 1)).im) = v := by
        ext s; dsimp only [v]; simp
      have hu'_eq : ((Polynomial.derivative F).eval (0 + (t : ℂ) * 1) * 1).re = u' t := by
        dsimp only [u']; rw [hFd]; simp
      have hv'_eq : ((Polynomial.derivative F).eval (0 + (t : ℂ) * 1) * 1).im = v' t := by
        dsimp only [v']; rw [hFd]; simp
      have hd1 : HasDerivAt u (u' t) t := by rw [← hu_eq, ← hu'_eq]; exact hdF.1
      have hd2 : HasDerivAt v (v' t) t := by rw [← hv_eq, ← hv'_eq]; exact hdF.2
      exact (hG t ht).sub ((hd1.const_mul α).add (hd2.const_mul β))
    have hψ'_nn : ∀ t ∈ Set.Icc a b, 0 ≤ ψ' t := by
      intro t ht
      set q : ℂ := Q.eval (t : ℂ)
      have hq_sq : (u' t) ^ 2 + (v' t) ^ 2 = ‖q‖ ^ 2 := by
        change q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hdot_le : α * u' t + β * v' t ≤ ‖q‖ := by
        have hsq : (α * u' t + β * v' t) ^ 2 ≤ ‖q‖ ^ 2 := by
          have hid : (α * u' t + β * v' t) ^ 2 + (α * v' t - β * u' t) ^ 2 =
              (α ^ 2 + β ^ 2) * ((u' t) ^ 2 + (v' t) ^ 2) := by ring
          rw [hab_sq, one_mul, hq_sq] at hid
          linarith [sq_nonneg (α * v' t - β * u' t)]
        exact le_of_sq_le_sq hsq (norm_nonneg q)
      exact sub_nonneg.mpr (le_trans hdot_le (hbound t ht))
    have hcont : Continuous ψ' := by
      have hQc := l2_continuous_poly_eval_seg_re_im Q 0 1
      have hu'_eq : (fun t : ℝ => (Q.eval (0 + (t : ℂ) * 1)).re) = u' := by
        ext t; dsimp only [u']; simp
      have hv'_eq : (fun t : ℝ => (Q.eval (0 + (t : ℂ) * 1)).im) = v' := by
        ext t; dsimp only [v']; simp
      have hu'_c : Continuous u' := by rw [← hu'_eq]; exact hQc.1
      have hv'_c : Continuous v' := by rw [← hv'_eq]; exact hQc.2
      exact hg_cont.sub ((continuous_const.mul hu'_c).add (continuous_const.mul hv'_c))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hcont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ t in a..b, ψ' t :=
      intervalIntegral.integral_nonneg hab hψ'_nn
    have hdiff : ψ b - ψ a = (G b - G a) - ‖w‖ := by
      dsimp only [ψ, u, v]
      have hw_re : (F.eval (b : ℂ)).re - (F.eval (a : ℂ)).re = w.re :=
        (Complex.sub_re (F.eval (b : ℂ)) (F.eval (a : ℂ))).symm
      have hw_im : (F.eval (b : ℂ)).im - (F.eval (a : ℂ)).im = w.im :=
        (Complex.sub_im (F.eval (b : ℂ)) (F.eval (a : ℂ))).symm
      linear_combination -α * hw_re - β * hw_im - hab_dot
    linarith

/-- **Exact Integral Representation of `dualSmaleQuotient`**:
    Whenever `2 ≤ n` and `v j = 1`,
      `dualSmaleQuotient n v j = ∫ t in (0 : ℝ)..1, ∏ k : Fin (n - 1), (1 - (t : ℂ) * v k)`. -/
theorem dualSmaleQuotient_eq_integral {n : ℕ} (hn : 2 ≤ n) (v : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hvj : v j = 1) :
    dualSmaleQuotient n v j = ∫ t in (0 : ℝ)..1, ∏ k : Fin (n - 1), (1 - (t : ℂ) * v k) := by
  set c : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * elemSym (n - 1) v m
  have hnm : n - 1 + 1 = n := by omega
  have hfun_eq :
      (fun t : ℝ => ∏ k : Fin (n - 1), (1 - (t : ℂ) * v k)) =
        (fun t : ℝ => ∑ m ∈ Finset.range n, c m * (t : ℂ) ^ m) := by
    ext t
    have hcomm : ∏ k : Fin (n - 1), (1 - (t : ℂ) * v k) =
        ∏ k : Fin (n - 1), (1 - v k * (t : ℂ)) := by
      apply Finset.prod_congr rfl; intro k _; ring
    rw [hcomm, prod_one_sub_eq_sum_elemSym (n - 1) v (t : ℂ), hnm]
  rw [hfun_eq]
  let H : ℝ → ℂ := fun t =>
    ∑ m ∈ Finset.range n, (t ^ (m + 1) : ℝ) • (c m / ((m + 1 : ℕ) : ℂ))
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (∑ m ∈ Finset.range n, c m * (t : ℂ) ^ m) t := by
    intro t _
    refine l2_hasDerivAt_finset_sum_c (Finset.range n)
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
  have hcont : Continuous (fun t : ℝ => ∑ m ∈ Finset.range n, c m * (t : ℂ) ^ m) :=
    l2_continuous_finset_sum_c (Finset.range n) (fun m t => c m * (t : ℂ) ^ m)
      (fun m _ => continuous_const.mul (Complex.continuous_ofReal.pow m))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hcont.intervalIntegrable 0 1)]
  have hH1 : H 1 = dualSmaleQuotient n v j := by
    dsimp only [H, c]
    unfold dualSmaleQuotient
    have hdiv : (fun k : Fin (n - 1) => v k / v j) = v := by
      ext k; rw [hvj, div_one]
    rw [hdiv]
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

private lemma l2_hasDerivAt_one_sub_real_mul (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - (s : ℂ) * u) (-u) t := by
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
    have h := (hasDerivAt_id' t).smul_const u
    have hfun : (fun s : ℝ => s • u) = fun s : ℝ => (s : ℂ) * u := by
      ext s; exact Complex.real_smul
    rw [hfun] at h
    simpa using h
  exact ((hasDerivAt_const t (1 : ℂ)).sub hs).congr_deriv (by ring)

private lemma l2_hasDerivAt_one_sub_pow (u : ℂ) (t : ℝ) :
    ∀ k : ℕ,
      HasDerivAt (fun s : ℝ => (1 - (s : ℂ) * u) ^ (k + 1))
        (-((k + 1 : ℕ) : ℂ) * u * (1 - (t : ℂ) * u) ^ k) t
  | 0 => by
    have hfun : (fun s : ℝ => (1 - (s : ℂ) * u) ^ 1) = fun s : ℝ => 1 - (s : ℂ) * u := by
      ext s; exact pow_one _
    rw [hfun]
    exact (l2_hasDerivAt_one_sub_real_mul u t).congr_deriv (by simp)
  | k + 1 => by
    have ih := l2_hasDerivAt_one_sub_pow u t k
    have hlin := l2_hasDerivAt_one_sub_real_mul u t
    have hfun : (fun s : ℝ => (1 - (s : ℂ) * u) ^ (k + 2)) =
        fun s : ℝ => (1 - (s : ℂ) * u) ^ (k + 1) * (1 - (s : ℂ) * u) := by
      ext s; exact pow_succ _ (k + 1)
    rw [hfun]
    refine (ih.mul hlin).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- **Exact Main-Term FTC Integral**:
    For `n ≥ 2`, `u ≠ 0`, and any `t₀ : ℝ`,
      `(n : ℂ) * ∫ t in (0 : ℝ)..t₀, (1 - (t : ℂ) * u) ^ (n - 1) = (1 - (1 - (t₀ : ℂ) * u) ^ n) / u`. -/
set_option maxHeartbeats 400000 in
theorem integral_one_sub_pow_main {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu : u ≠ 0) (t₀ : ℝ) :
    (n : ℂ) * ∫ t in (0 : ℝ)..t₀, (1 - (t : ℂ) * u) ^ (n - 1) =
      (1 - (1 - (t₀ : ℂ) * u) ^ n) / u := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnu_ne : (n : ℂ) * u ≠ 0 := mul_ne_zero hn_ne hu
  have hnm : n - 1 + 1 = n := by omega
  let G : ℝ → ℂ := fun s => -((1 - (s : ℂ) * u) ^ n) / ((n : ℂ) * u)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) t₀, HasDerivAt G ((1 - (t : ℂ) * u) ^ (n - 1)) t := by
    intro t _
    have hpow := l2_hasDerivAt_one_sub_pow u t (n - 1)
    rw [hnm] at hpow
    have hneg : HasDerivAt (fun s : ℝ => -((1 - (s : ℂ) * u) ^ n))
        (-(-(n : ℂ) * u * (1 - (t : ℂ) * u) ^ (n - 1))) t := hpow.neg
    have hcancel : -(-(n : ℂ) * u * (1 - (t : ℂ) * u) ^ (n - 1)) / ((n : ℂ) * u) =
        (1 - (t : ℂ) * u) ^ (n - 1) := by
      rw [div_eq_iff hnu_ne]; ring
    exact (hneg.div_const ((n : ℂ) * u)).congr_deriv hcancel
  have hcont : Continuous (fun t : ℝ => (1 - (t : ℂ) * u) ^ (n - 1)) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow (n - 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t₀)]
  dsimp only [G]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_pow]
  rw [div_sub_div_same, mul_div_assoc', div_eq_div_iff hnu_ne hu]
  ring

/-- Elementary factorial lower bound for `Real.exp`:
    for all `k : ℕ` and `0 ≤ x`, `x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x`. -/
theorem pow_div_factorial_le_exp :
    ∀ (k : ℕ) {x : ℝ}, 0 ≤ x → x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x
  | 0, x, hx => by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith [Real.add_one_le_exp x]
  | k + 1, x, hx => by
    have ih : ∀ t : ℝ, 0 ≤ t → t ^ k / (Nat.factorial k : ℝ) ≤ Real.exp t :=
      fun t ht => pow_div_factorial_le_exp k ht
    let g : ℝ → ℝ := fun s => Real.exp s - s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
    let g' : ℝ → ℝ := fun s => Real.exp s - s ^ k / (Nat.factorial k : ℝ)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt g (g' t) t := by
      intro t _
      have hpow : HasDerivAt (fun s : ℝ => s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (t ^ k / (Nat.factorial k : ℝ)) t := by
        refine (((hasDerivAt_id' t).pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one, hfac]
        field_simp [hk1_ne, hfk_ne]
      exact (Real.hasDerivAt_exp t).sub hpow
    have hcont : Continuous g' :=
      Real.continuous_exp.sub ((continuous_id.pow k).div_const _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 x)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, g' t :=
      intervalIntegral.integral_nonneg hx (fun t ht => sub_nonneg.mpr (ih t ht.1))
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      rw [Real.exp_zero, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
    dsimp only [g] at hftc hg0
    linarith

/-- Elementary factorial exponential decay bound:
    for `x > 0` and any `k : ℕ`, `Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k`. -/
theorem exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  have h1 := pow_div_factorial_le_exp k (le_of_lt hx)
  have hfk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hxk_pos : 0 < x ^ k := pow_pos hx k
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hcancel] at hmul
  rw [le_div_iff₀ hxk_pos]
  have h2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hfk_pos)
  have hlhs : (Nat.factorial k : ℝ) * (x ^ k / (Nat.factorial k : ℝ) * Real.exp (-x)) =
      Real.exp (-x) * x ^ k := by
    field_simp [ne_of_gt hfk_pos]
  linarith

private lemma l2_exp_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ Real.exp t := fun t _ => by linarith [Real.add_one_le_exp t]
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2)) (Real.exp t - (1 + t)) t := by
      intro t _
      have hp : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
        have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
          simp
        exact hlin.add hsq
      exact (Real.hasDerivAt_exp t).sub hp
    have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t)) :=
      Real.continuous_exp.sub (continuous_const.add continuous_id)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp t - (1 + t)) :=
      intervalIntegral.integral_nonneg hy (fun t ht => sub_nonneg.mpr (h1 t ht.1))
    simp only [Real.exp_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self,
      sub_zero] at hftc
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6))
        (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t _
    have hp1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).congr_deriv (by ring)
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      exact hlin.add hsq
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    exact (Real.hasDerivAt_exp t).sub (hp1.add hp2)
  have hc : Continuous (fun t : ℝ => Real.exp t - (1 + t + t ^ 2 / 2)) :=
    Real.continuous_exp.sub ((continuous_const.add continuous_id).add ((continuous_id.pow 2).div_const 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, (Real.exp t - (1 + t + t ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => sub_nonneg.mpr (h2 t ht.1))
  simp only [Real.exp_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self, sub_zero] at hftc
  linarith

/-- Geometric exponential decay bound: `Real.exp (-(k : ℝ)) ≤ (3 / 8 : ℝ) ^ k` for all `k : ℕ`. -/
theorem exp_neg_nat_le_three_eighths_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (3 / 8 : ℝ) ^ k := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h := l2_exp_taylor3_le (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hneg1 : Real.exp (-1) ≤ 3 / 8 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-1)))
    have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hcancel] at hmul
    linarith
  have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos (-1))) hneg1 k
  rw [← Real.exp_nat_mul] at hpow
  have harg : (k : ℝ) * (-1 : ℝ) = -(k : ℝ) := by ring
  rwa [harg] at hpow

private lemma l2_exp_neg_taylor3_le {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h2 : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    intro y hy
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s))
          (Real.exp (-t) - (1 - t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
        have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
          simp
        exact ha.add hb
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
      exact (h1.sub he).congr_deriv (by ring)
    have hc : Continuous (fun t : ℝ => Real.exp (-t) - (1 - t)) :=
      (Real.continuous_exp.comp continuous_neg).sub (continuous_const.sub continuous_id)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 y)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..y, (Real.exp (-t) - (1 - t)) :=
      intervalIntegral.integral_nonneg hy (fun t _ => by linarith [Real.add_one_le_exp (-t)])
    simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero,
      Real.exp_zero, sub_self] at hftc
    linarith
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
        ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := by
    intro t _
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        refine (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv ?_
        simp
      exact ha.add hb
    have hp2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      refine (((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv ?_
      simp only [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℕ) - 1 = 2 by norm_num, mul_one]
      ring
    exact (he.sub (hp1.sub hp2)).congr_deriv (by ring)
  have hc : Continuous (fun t : ℝ => (1 - t + t ^ 2 / 2) - Real.exp (-t)) :=
    ((continuous_const.sub continuous_id).add ((continuous_id.pow 2).div_const 2)).sub
      (Real.continuous_exp.comp continuous_neg)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, ((1 - t + t ^ 2 / 2) - Real.exp (-t)) :=
    intervalIntegral.integral_nonneg hx (fun t ht => sub_nonneg.mpr (h2 t ht.1))
  simp only [neg_zero, Real.exp_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, sub_self] at hftc
  linarith

/-- Sharp rational exponential upper bounds for the Wave-10 Lock-2 Weierstrass constants:
    `Real.exp (2 / 11) ≤ 6 / 5`, `Real.exp (4 / 23) ≤ 6 / 5`, and `Real.exp (2 / 39) ≤ 53 / 50`. -/
theorem exp_two_elevenths_le_six_fifths :
    Real.exp (2 / 11 : ℝ) ≤ 6 / 5 ∧
    Real.exp (4 / 23 : ℝ) ≤ 6 / 5 ∧
    Real.exp (2 / 39 : ℝ) ≤ 53 / 50 := by
  have h211 : Real.exp (2 / 11 : ℝ) ≤ 6 / 5 := by
    have ht := l2_exp_neg_taylor3_le (by norm_num : (0 : ℝ) ≤ 2 / 11)
    have hmul := mul_le_mul_of_nonneg_right ht (le_of_lt (Real.exp_pos (2 / 11 : ℝ)))
    have hcancel : Real.exp (-(2 / 11 : ℝ)) * Real.exp (2 / 11 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hcancel] at hmul
    have hnum : (5 / 6 : ℝ) ≤ 1 - (2 / 11 : ℝ) + (2 / 11 : ℝ) ^ 2 / 2 - (2 / 11 : ℝ) ^ 3 / 6 := by
      norm_num
    have hpos : 0 < Real.exp (2 / 11 : ℝ) := Real.exp_pos _
    nlinarith
  have h423 : Real.exp (4 / 23 : ℝ) ≤ 6 / 5 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) h211
  have h239 : Real.exp (2 / 39 : ℝ) ≤ 53 / 50 := by
    have h1 : (37 / 39 : ℝ) ≤ Real.exp (-(2 / 39 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(2 / 39 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (2 / 39 : ℝ)))
    have hcancel : Real.exp (-(2 / 39 : ℝ)) * Real.exp (2 / 39 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hcancel] at hmul
    linarith
  exact ⟨h211, h423, h239⟩

private lemma l2_exp_sub_one_le_mul_exp {x : ℝ} :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos x))
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]; simp
  rw [hcancel] at hmul
  linarith

private lemma l2_norm_sq_one_sub_real_mul (t : ℝ) (z : ℂ) :
    ‖1 - (t : ℂ) * z‖ ^ 2 = 1 - 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private lemma l2_hasDerivAt_sq_exp_antideriv {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.exp (-α * s) * (s ^ 2 / α + 2 * s / α ^ 2 + 2 / α ^ 3))
      (u ^ 2 * Real.exp (-α * u)) u := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hα2_ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα_ne
  have hα3_ne : α ^ 3 ≠ 0 := pow_ne_zero 3 hα_ne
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
  refine (hexp.mul ((hp1.add hp2).add hp3)).congr_deriv ?_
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

/-- **Master Split Integral Lower Bound (`norm_nQ_ge_of_split`)**:
    Splits `n * Q_j(v) = n * ∫_0^1 ∏ (1 - t v_k) dt` at `t₀ ∈ (0, 1]` into:
      - Main term + boundary decay on `[0, t₀]`,
      - Centered Weierstrass perturbation error on `[0, t₀]` (via Module 2 & gamma integral),
      - AM–GM exponential tail on `[t₀, 1]` (via Module 2's `amgm_tail_decay_avg`). -/
set_option maxHeartbeats 400000 in
theorem norm_nQ_ge_of_split {n : ℕ} (hn : 2 ≤ n) (v : Fin (n - 1) → ℂ) (j : Fin (n - 1))
    (hvj : v j = 1) (hu_ne : meanW (n - 1) v ≠ 0)
    {t₀ ρ a B c_amgm : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1)
    (hρ_lt : ρ < 1) (ha_pos : 0 < a) (hB_nn : 0 ≤ B) (hc_pos : 0 < c_amgm)
    (hhead : ∀ t ∈ Set.Icc (0 : ℝ) t₀,
      1 - ρ ≤ ‖1 - (t : ℂ) * meanW (n - 1) v‖ ∧
      ‖1 - (t : ℂ) * meanW (n - 1) v‖ ≤ Real.exp (-a * t) ∧
      ∀ k : Fin (n - 1),
        ‖-((t : ℂ) * (v k - meanW (n - 1) v)) / (1 - (t : ℂ) * meanW (n - 1) v)‖ ≤ B)
    (hβ_pos : 0 < a - ((1 / 2 : ℝ) * Real.exp B) * varAbs (n - 1) v * t₀ / (1 - ρ) ^ 2)
    (htail : ∀ t ∈ Set.Icc t₀ 1,
      ‖1 - (t : ℂ) * meanW (n - 1) v‖ ^ 2 + t ^ 2 * varAbs (n - 1) v ≤ 1 - c_amgm * t ∧
      0 ≤ 1 - c_amgm * t) :
    let u := meanW (n - 1) v
    let V_v := varAbs (n - 1) v
    let C₀ := (1 / 2 : ℝ) * Real.exp B
    let β := a - C₀ * V_v * t₀ / (1 - ρ) ^ 2
    1 / ‖u‖ - Real.exp (-a * t₀ * (n : ℝ)) / ‖u‖ -
      (2 * C₀ * V_v / ((1 - ρ) ^ 2 * β ^ 3)) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ 2) -
      (n : ℝ) * Real.exp (-(c_amgm * t₀ * ((n - 1 : ℕ) : ℝ) / 2)) ≤
    ‖(n : ℂ) * dualSmaleQuotient n v j‖ := by
  dsimp only
  set u : ℂ := meanW (n - 1) v
  set V_v : ℝ := varAbs (n - 1) v
  set C₀ : ℝ := (1 / 2 : ℝ) * Real.exp B
  set β : ℝ := a - C₀ * V_v * t₀ / (1 - ρ) ^ 2
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_nat : 1 ≤ n - 1 := by omega
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have h1mρ2_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1mρ_pos
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hV_nn : 0 ≤ V_v := varAbs_nonneg (n - 1) v
  -- Continuity of the product integrand and main integrand
  let f : ℝ → ℂ := fun t => ∏ k : Fin (n - 1), (1 - (t : ℂ) * v k)
  let f₀ : ℝ → ℂ := fun t => (1 - (t : ℂ) * u) ^ (n - 1)
  have hf_cont : Continuous f :=
    l2_continuous_finset_prod_c Finset.univ (fun k t => 1 - (t : ℂ) * v k)
      (fun k _ => continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
  have hf₀_cont : Continuous f₀ :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow (n - 1)
  -- Exact integral split
  have hQ_eq : dualSmaleQuotient n v j = ∫ t in (0 : ℝ)..1, f t :=
    dualSmaleQuotient_eq_integral hn v j hvj
  have hadj : (∫ t in (0 : ℝ)..t₀, f t) + (∫ t in t₀..1, f t) = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 t₀) (hf_cont.intervalIntegrable t₀ 1)
  have hsub : ∫ t in (0 : ℝ)..t₀, (f t - f₀ t) =
      (∫ t in (0 : ℝ)..t₀, f t) - ∫ t in (0 : ℝ)..t₀, f₀ t :=
    intervalIntegral.integral_sub
      (hf_cont.intervalIntegrable 0 t₀) (hf₀_cont.intervalIntegrable 0 t₀)
  have hdecomp :
      (n : ℂ) * dualSmaleQuotient n v j =
        (n : ℂ) * (∫ t in (0 : ℝ)..t₀, f₀ t) +
        (n : ℂ) * (∫ t in (0 : ℝ)..t₀, (f t - f₀ t)) +
        (n : ℂ) * (∫ t in t₀..1, f t) := by
    rw [hQ_eq, ← hadj]
    linear_combination -(n : ℂ) * hsub
  -- 1. Main term + boundary lower bound
  have hmain_lb : 1 / ‖u‖ - Real.exp (-a * t₀ * (n : ℝ)) / ‖u‖ ≤
      ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, f₀ t‖ := by
    dsimp only [f₀]
    rw [integral_one_sub_pow_main hn hu_ne t₀, norm_div]
    have htri : 1 - ‖(1 - (t₀ : ℂ) * u) ^ n‖ ≤ ‖1 - (1 - (t₀ : ℂ) * u) ^ n‖ := by
      have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - (1 - (t₀ : ℂ) * u) ^ n‖ + ‖(1 - (t₀ : ℂ) * u) ^ n‖ := by
        calc ‖(1 : ℂ)‖ = ‖(1 - (1 - (t₀ : ℂ) * u) ^ n) + (1 - (t₀ : ℂ) * u) ^ n‖ := by ring_nf
          _ ≤ ‖1 - (1 - (t₀ : ℂ) * u) ^ n‖ + ‖(1 - (t₀ : ℂ) * u) ^ n‖ := norm_add_le _ _
      rw [norm_one] at h1
      linarith
    have hpow_le : ‖(1 - (t₀ : ℂ) * u) ^ n‖ ≤ Real.exp (-a * t₀ * (n : ℝ)) := by
      rw [norm_pow]
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) t₀ := ⟨le_of_lt ht₀_pos, le_rfl⟩
      have h1 := (hhead t₀ ht₀_mem).2.1
      calc ‖1 - (t₀ : ℂ) * u‖ ^ n
          ≤ (Real.exp (-a * t₀)) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
        _ = Real.exp ((n : ℝ) * (-a * t₀)) := (Real.exp_nat_mul (-a * t₀) n).symm
        _ = Real.exp (-a * t₀ * (n : ℝ)) := by ring_nf
    have hnum : 1 - Real.exp (-a * t₀ * (n : ℝ)) ≤ ‖1 - (1 - (t₀ : ℂ) * u) ^ n‖ := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hu_pos)
    rw [sub_div] at hdiv
    exact hdiv
  -- 2. Weierstrass perturbation bound on [0, t₀]
  have hweier_ub :
      ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)‖ ≤
        (2 * C₀ * V_v / ((1 - ρ) ^ 2 * β ^ 3)) * ((n : ℝ) / m ^ 2) := by
    let Qw : Polynomial ℂ :=
      (∏ k : Fin (n - 1), (1 - Polynomial.C (v k) * Polynomial.X)) -
      (1 - Polynomial.C u * Polynomial.X) ^ (n - 1)
    have hQw_eval : ∀ t : ℝ, Qw.eval (t : ℂ) = f t - f₀ t := by
      intro t
      dsimp only [Qw, f, f₀]
      rw [Polynomial.eval_sub, l2_poly_eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      congr 1
      · apply Finset.prod_congr rfl; intro k _
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
      · ring
    have hpt_weier : ∀ t ∈ Set.Icc (0 : ℝ) t₀,
        ‖Qw.eval (t : ℂ)‖ ≤
          (C₀ * m * V_v / (1 - ρ) ^ 2) * (t ^ 2 * Real.exp (-(β * m) * t)) := by
      intro t ht
      rw [hQw_eval t]
      have hhd := hhead t ht
      have hden_ge : 1 - ρ ≤ ‖1 - (t : ℂ) * u‖ := hhd.1
      have hden_pos : 0 < ‖1 - (t : ℂ) * u‖ := lt_of_lt_of_le h1mρ_pos hden_ge
      have hden_ne : 1 - (t : ℂ) * u ≠ 0 := norm_pos_iff.mp hden_pos
      let z : Fin (n - 1) → ℂ := fun k => -((t : ℂ) * (v k - u)) / (1 - (t : ℂ) * u)
      have hz_sum : ∑ k : Fin (n - 1), z k = 0 := by
        dsimp only [z]
        have hfac : ∀ k : Fin (n - 1),
            -((t : ℂ) * (v k - u)) / (1 - (t : ℂ) * u) =
              (-(t : ℂ) / (1 - (t : ℂ) * u)) * (v k - u) := by
          intro k; ring
        simp_rw [hfac]
        rw [← Finset.mul_sum]
        dsimp only [u]
        rw [sum_sub_meanW hm_nat v, mul_zero]
      have hz_B : ∀ k : Fin (n - 1), ‖z k‖ ≤ B := hhd.2.2
      have hprod_id : f t - f₀ t = f₀ t * ((∏ k : Fin (n - 1), (1 + z k)) - 1) := by
        have h1 : ∀ k : Fin (n - 1), 1 - (t : ℂ) * v k = (1 - (t : ℂ) * u) * (1 + z k) := by
          intro k
          dsimp only [z]
          field_simp [hden_ne]
          ring
        have h2 : f t = f₀ t * ∏ k : Fin (n - 1), (1 + z k) := by
          dsimp only [f, f₀]
          calc ∏ k : Fin (n - 1), (1 - (t : ℂ) * v k)
              = ∏ k : Fin (n - 1), ((1 - (t : ℂ) * u) * (1 + z k)) :=
                Finset.prod_congr rfl (fun k _ => h1 k)
            _ = (∏ _k : Fin (n - 1), (1 - (t : ℂ) * u)) * ∏ k : Fin (n - 1), (1 + z k) :=
                Finset.prod_mul_distrib
            _ = (1 - (t : ℂ) * u) ^ (n - 1) * ∏ k : Fin (n - 1), (1 + z k) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h2]; ring
      rw [hprod_id, norm_mul]
      have hwb := weierstrass_centered_prod_bound z hz_sum hz_B
      -- Bound `∑ k, ‖z k‖ ^ 2 ≤ m * V_v * t ^ 2 / (1 - ρ) ^ 2`
      have hsum_z2 : ∑ k : Fin (n - 1), ‖z k‖ ^ 2 ≤ m * V_v * t ^ 2 / (1 - ρ) ^ 2 := by
        have hzk : ∀ k : Fin (n - 1),
            ‖z k‖ ^ 2 ≤ (t ^ 2 / (1 - ρ) ^ 2) * ‖v k - u‖ ^ 2 := by
          intro k
          dsimp only [z]
          rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1, div_pow, mul_pow]
          have hsq_ge : (1 - ρ) ^ 2 ≤ ‖1 - (t : ℂ) * u‖ ^ 2 :=
            pow_le_pow_left₀ (le_of_lt h1mρ_pos) hden_ge 2
          have hdiv_le : t ^ 2 * ‖v k - u‖ ^ 2 / ‖1 - (t : ℂ) * u‖ ^ 2 ≤
              t ^ 2 * ‖v k - u‖ ^ 2 / (1 - ρ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) h1mρ2_pos hsq_ge
          have hrhs : t ^ 2 * ‖v k - u‖ ^ 2 / (1 - ρ) ^ 2 =
              (t ^ 2 / (1 - ρ) ^ 2) * ‖v k - u‖ ^ 2 := by ring
          linarith
        calc ∑ k : Fin (n - 1), ‖z k‖ ^ 2
            ≤ ∑ k : Fin (n - 1), (t ^ 2 / (1 - ρ) ^ 2) * ‖v k - u‖ ^ 2 :=
              Finset.sum_le_sum (fun k _ => hzk k)
          _ = (t ^ 2 / (1 - ρ) ^ 2) * ∑ k : Fin (n - 1), ‖v k - u‖ ^ 2 := by rw [← Finset.mul_sum]
          _ = m * V_v * t ^ 2 / (1 - ρ) ^ 2 := by
              have hvar_eq : ∑ k : Fin (n - 1), ‖v k - u‖ ^ 2 = m * V_v := by
                dsimp only [V_v, varAbs, m, u]
                field_simp [hm_ne]
              rw [hvar_eq]; ring
      set E : ℝ := C₀ * m * V_v * t ^ 2 / (1 - ρ) ^ 2
      have hE_ge : (1 / 2 : ℝ) * Real.exp B * ∑ k : Fin (n - 1), ‖z k‖ ^ 2 ≤ E := by
        have hmul := mul_le_mul_of_nonneg_left hsum_z2 (le_of_lt hC₀_pos)
        dsimp only [E, C₀] at hmul ⊢
        have hrhs : (1 / 2 : ℝ) * Real.exp B * (m * V_v * t ^ 2 / (1 - ρ) ^ 2) =
            (1 / 2 : ℝ) * Real.exp B * m * V_v * t ^ 2 / (1 - ρ) ^ 2 := by ring
        linarith
      have hpert_le : ‖(∏ k : Fin (n - 1), (1 + z k)) - 1‖ ≤ E * Real.exp E := by
        have h1 : Real.exp ((1 / 2 : ℝ) * Real.exp B * ∑ k : Fin (n - 1), ‖z k‖ ^ 2) - 1 ≤
            Real.exp E - 1 := by linarith [Real.exp_le_exp.mpr hE_ge]
        linarith [hwb, l2_exp_sub_one_le_mul_exp (x := E)]
      have hf₀_le : ‖f₀ t‖ ≤ Real.exp (-a * m * t) := by
        dsimp only [f₀]
        rw [norm_pow]
        calc ‖1 - (t : ℂ) * u‖ ^ (n - 1)
            ≤ (Real.exp (-a * t)) ^ (n - 1) := pow_le_pow_left₀ (norm_nonneg _) hhd.2.1 (n - 1)
          _ = Real.exp (m * (-a * t)) := (Real.exp_nat_mul (-a * t) (n - 1)).symm
          _ = Real.exp (-a * m * t) := by ring_nf
      have hE_lin : E ≤ (C₀ * V_v * t₀ / (1 - ρ) ^ 2) * m * t := by
        dsimp only [E]
        have ht2 : t ^ 2 ≤ t₀ * t := by
          calc t ^ 2 = t * t := sq t
            _ ≤ t₀ * t := mul_le_mul_of_nonneg_right ht.2 ht.1
        have hcoef_nn : 0 ≤ C₀ * m * V_v / (1 - ρ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left ht2 hcoef_nn
        have hl : C₀ * m * V_v / (1 - ρ) ^ 2 * t ^ 2 = C₀ * m * V_v * t ^ 2 / (1 - ρ) ^ 2 := by ring
        have hr : C₀ * m * V_v / (1 - ρ) ^ 2 * (t₀ * t) =
            C₀ * V_v * t₀ / (1 - ρ) ^ 2 * m * t := by ring
        linarith
      have hexp_comb : Real.exp (-a * m * t) * Real.exp E ≤ Real.exp (-(β * m) * t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [β]
        linarith
      have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
      calc ‖f₀ t‖ * ‖(∏ k : Fin (n - 1), (1 + z k)) - 1‖
          ≤ Real.exp (-a * m * t) * (E * Real.exp E) :=
            mul_le_mul hf₀_le hpert_le (norm_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = E * (Real.exp (-a * m * t) * Real.exp E) := by ring
        _ ≤ E * Real.exp (-(β * m) * t) := mul_le_mul_of_nonneg_left hexp_comb hE_nn
        _ = (C₀ * m * V_v / (1 - ρ) ^ 2) * (t ^ 2 * Real.exp (-(β * m) * t)) := by
            dsimp only [E]; ring
    set α : ℝ := β * m
    have hα_pos : 0 < α := mul_pos hβ_pos hm_pos
    set K : ℝ := C₀ * m * V_v / (1 - ρ) ^ 2
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    let Gw : ℝ → ℝ := fun s =>
      K * (-Real.exp (-α * s) * (s ^ 2 / α + 2 * s / α ^ 2 + 2 / α ^ 3))
    let gw : ℝ → ℝ := fun s => K * (s ^ 2 * Real.exp (-α * s))
    have hGw_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) t₀, HasDerivAt Gw (gw t) t := by
      intro t _
      exact (l2_hasDerivAt_sq_exp_antideriv hα_pos t).const_mul K
    have hgw_cont : Continuous gw := by dsimp only [gw]; fun_prop
    have hint_le := l2_norm_integral_poly_le_of_antideriv Qw (le_of_lt ht₀_pos) Gw gw
      hGw_deriv hgw_cont hpt_weier
    have hfun_w : (fun t : ℝ => Qw.eval (t : ℂ)) = (fun t : ℝ => f t - f₀ t) := by
      ext t; exact hQw_eval t
    rw [hfun_w] at hint_le
    have hGw_diff : Gw t₀ - Gw 0 ≤ K * (2 / α ^ 3) := by
      dsimp only [Gw]
      simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add]
      have htail_nn : 0 ≤ K * (Real.exp (-α * t₀) * (t₀ ^ 2 / α + 2 * t₀ / α ^ 2 + 2 / α ^ 3)) := by
        positivity
      linarith
    have hnorm_n : ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)‖ =
        (n : ℝ) * ‖∫ t in (0 : ℝ)..t₀, (f t - f₀ t)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_n]
    have hprod_le : (n : ℝ) * ‖∫ t in (0 : ℝ)..t₀, (f t - f₀ t)‖ ≤ (n : ℝ) * (K * (2 / α ^ 3)) :=
      mul_le_mul_of_nonneg_left (le_trans hint_le hGw_diff) (le_of_lt hn_pos)
    have hrhs_eq : (n : ℝ) * (K * (2 / α ^ 3)) =
        (2 * C₀ * V_v / ((1 - ρ) ^ 2 * β ^ 3)) * ((n : ℝ) / m ^ 2) := by
      dsimp only [K, α]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      have h1mρ_ne : 1 - ρ ≠ 0 := ne_of_gt h1mρ_pos
      field_simp [hm_ne, hβ_ne, h1mρ_ne]
    linarith
  -- 3. AM-GM tail bound on [t₀, 1]
  have htail_ub :
      ‖(n : ℂ) * ∫ t in t₀..1, f t‖ ≤
        (n : ℝ) * Real.exp (-(c_amgm * t₀ * m / 2)) := by
    let Qt : Polynomial ℂ := ∏ k : Fin (n - 1), (1 - Polynomial.C (v k) * Polynomial.X)
    have hQt_eval : ∀ t : ℝ, Qt.eval (t : ℂ) = f t := by
      intro t
      dsimp only [Qt, f]
      rw [l2_poly_eval_prod]
      apply Finset.prod_congr rfl; intro k _
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    set Ctail : ℝ := Real.exp (-(c_amgm * t₀ * m / 2))
    have hpt_tail : ∀ t ∈ Set.Icc t₀ 1, ‖Qt.eval (t : ℂ)‖ ≤ Ctail := by
      intro t ht
      rw [hQt_eval t]
      have hamgm := amgm_tail_decay_avg hm_nat v t
      have hpar : 1 - 2 * t * u.re + t ^ 2 * moment2 (n - 1) v =
          ‖1 - (t : ℂ) * u‖ ^ 2 + t ^ 2 * V_v := by
        rw [moment2_eq_varAbs_add_norm_meanW_sq hm_nat v, l2_norm_sq_one_sub_real_mul]
        dsimp only [u, V_v]; ring
      have hle1 : ‖f t‖ ^ ((2 : ℝ) / m) ≤ Real.exp (-c_amgm * t) := by
        have h1 : 1 - c_amgm * t ≤ Real.exp (-c_amgm * t) := by
          linarith [Real.add_one_le_exp (-c_amgm * t)]
        dsimp only [f]
        linarith [(htail t ht).1]
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (f t)) _) hle1
        (by positivity : (0 : ℝ) ≤ m / 2)
      rw [← Real.rpow_mul (norm_nonneg (f t))] at hrpow
      have hexp1 : (2 : ℝ) / m * (m / 2) = 1 := by field_simp [hm_ne]
      rw [hexp1, Real.rpow_one] at hrpow
      rw [Real.rpow_def_of_pos (Real.exp_pos (-c_amgm * t)), Real.log_exp] at hrpow
      have hmono : Real.exp ((-c_amgm * t) * (m / 2)) ≤ Ctail := by
        dsimp only [Ctail]
        apply Real.exp_le_exp.mpr
        have h1 : c_amgm * t₀ * m / 2 ≤ c_amgm * t * m / 2 := by
          have h := mul_le_mul_of_nonneg_left ht.1 (le_of_lt hc_pos)
          have h' := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ m / 2)
          linarith
        linarith
      exact le_trans hrpow hmono
    let Gt : ℝ → ℝ := fun s => s * Ctail
    have hGt_deriv : ∀ t ∈ Set.uIcc t₀ 1, HasDerivAt Gt Ctail t := by
      intro t _
      simpa [one_mul] using (hasDerivAt_id' t).mul_const Ctail
    have hint_le := l2_norm_integral_poly_le_of_antideriv Qt ht₀_le Gt (fun _ => Ctail)
      hGt_deriv continuous_const hpt_tail
    have hfun_t : (fun t : ℝ => Qt.eval (t : ℂ)) = f := by ext t; exact hQt_eval t
    rw [hfun_t] at hint_le
    have hGt_le : Gt 1 - Gt t₀ ≤ Ctail := by
      dsimp only [Gt]
      have hpos : 0 < Ctail := Real.exp_pos _
      nlinarith
    have hnorm_n : ‖(n : ℂ) * ∫ t in t₀..1, f t‖ = (n : ℝ) * ‖∫ t in t₀..1, f t‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnorm_n]
    exact mul_le_mul_of_nonneg_left (le_trans hint_le hGt_le) (le_of_lt hn_pos)
  -- 4. Combine via triangle inequality
  have htri :
      ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, f₀ t‖ ≤
        ‖(n : ℂ) * dualSmaleQuotient n v j‖ +
        ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)‖ +
        ‖(n : ℂ) * ∫ t in t₀..1, f t‖ := by
    have hrearr :
        (n : ℂ) * ∫ t in (0 : ℝ)..t₀, f₀ t =
          (n : ℂ) * dualSmaleQuotient n v j +
          (-((n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t))) +
          (-((n : ℂ) * ∫ t in t₀..1, f t)) := by
      linear_combination -hdecomp
    calc ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, f₀ t‖
        = ‖((n : ℂ) * dualSmaleQuotient n v j +
            (-((n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)))) +
            (-((n : ℂ) * ∫ t in t₀..1, f t))‖ := by rw [hrearr]
      _ ≤ ‖(n : ℂ) * dualSmaleQuotient n v j +
            (-((n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)))‖ +
          ‖-((n : ℂ) * ∫ t in t₀..1, f t)‖ := norm_add_le _ _
      _ ≤ ‖(n : ℂ) * dualSmaleQuotient n v j‖ +
          ‖-((n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t))‖ +
          ‖-((n : ℂ) * ∫ t in t₀..1, f t)‖ := by
        have hna := norm_add_le ((n : ℂ) * dualSmaleQuotient n v j)
          (-((n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)))
        linarith
      _ = ‖(n : ℂ) * dualSmaleQuotient n v j‖ +
          ‖(n : ℂ) * ∫ t in (0 : ℝ)..t₀, (f t - f₀ t)‖ +
          ‖(n : ℂ) * ∫ t in t₀..1, f t‖ := by rw [norm_neg, norm_neg]
  linarith

/-! ### Part 2: Centered Local Ball Bridge (`n ≥ 15`, `ρ = 1 / 4`) -/

private lemma l2_prod_sub_eq_sum_elemSym :
    ∀ (m : ℕ) (d : Fin m → ℂ) (a b : ℂ),
      (∏ k : Fin m, (a - d k * b)) =
        ∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r * elemSym m d r * a ^ (m - r) * b ^ r := by
  intro m
  induction m with
  | zero => intro d a b; simp [elemSym]
  | succ m ih =>
    intro d a b
    rw [Fin.prod_univ_castSucc, ih (fun i => d i.castSucc) a b]
    have hlast : elemSym m (fun i => d i.castSucc) (m + 1) = 0 :=
      elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
    symm
    rw [Finset.sum_range_succ']
    have he0_succ : elemSym (m + 1) d 0 = 1 := rfl
    rw [he0_succ]
    simp only [pow_zero, mul_one, one_mul, Nat.sub_zero]
    have hsplit :
        ∑ r ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (r + 1) * elemSym (m + 1) d (r + 1) * a ^ (m + 1 - (r + 1)) * b ^ (r + 1) =
        (∑ r ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (r + 1) * elemSym m (fun i => d i.castSucc) (r + 1) * a ^ (m - r) * b ^ (r + 1)) -
        (d (Fin.last m) * b) *
          (∑ r ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ r * elemSym m (fun i => d i.castSucc) r * a ^ (m - r) * b ^ r) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      have hsub : m + 1 - (r + 1) = m - r := by omega
      rw [hsub]
      dsimp only [elemSym]
      ring
    rw [hsplit]
    have h1 :
        (∑ r ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (r + 1) * elemSym m (fun i => d i.castSucc) (r + 1) * a ^ (m - r) * b ^ (r + 1)) +
          a ^ (m + 1) =
        a * ∑ r ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ r * elemSym m (fun i => d i.castSucc) r * a ^ (m - r) * b ^ r := by
      have hshift :
          ∑ r ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (r + 1) * elemSym m (fun i => d i.castSucc) (r + 1) * a ^ (m - r) * b ^ (r + 1) =
          a * ∑ r ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (r + 1) * elemSym m (fun i => d i.castSucc) (r + 1) * a ^ (m - (r + 1)) * b ^ (r + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r hr
        rw [Finset.mem_range] at hr
        by_cases hrm : r = m
        · subst hrm
          rw [hlast]
          ring
        · have hpow : a ^ (m - r) = a * a ^ (m - (r + 1)) := by
            conv_lhs => rw [show m - r = (m - (r + 1)) + 1 by omega, pow_succ']
          rw [hpow]; ring
      rw [hshift]
      have hsum2 :
          (∑ r ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ (r + 1) * elemSym m (fun i => d i.castSucc) (r + 1) * a ^ (m - (r + 1)) * b ^ (r + 1)) +
            a ^ m =
          ∑ r ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ r * elemSym m (fun i => d i.castSucc) r * a ^ (m - r) * b ^ r := by
        rw [Finset.sum_range_succ, hlast, mul_zero, zero_mul, zero_mul, add_zero]
        rw [Finset.sum_range_succ']
        have he0 : elemSym m (fun i => d i.castSucc) 0 = 1 := by cases m <;> rfl
        simp [he0]
      linear_combination a * hsum2
    linear_combination h1

private lemma l2_choose_mul_factorial :
    ∀ (m r : ℕ), r ≤ m →
      Nat.choose m r * Nat.factorial r * Nat.factorial (m - r) = Nat.factorial m := by
  intro m
  induction m with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ m ih =>
    intro r hr
    cases r with
    | zero => simp
    | succ k =>
      by_cases hkm : k = m
      · subst hkm; simp
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hpasc : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
          Nat.choose_succ_succ m k
        have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        rw [hpasc, hsub1]
        have hf1 : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
        have hf2 : Nat.factorial (m - k) = (m - k) * Nat.factorial (m - (k + 1)) := by
          conv_lhs => rw [hsub2]
          rw [Nat.factorial_succ, ← hsub2]
        have hf3 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
        have hadd : (k + 1) + (m - k) = m + 1 := by omega
        calc (Nat.choose m k + Nat.choose m (k + 1)) * Nat.factorial (k + 1) * Nat.factorial (m - k)
            = (k + 1) * (Nat.choose m k * Nat.factorial k * Nat.factorial (m - k)) +
              (m - k) * (Nat.choose m (k + 1) * Nat.factorial (k + 1) * Nat.factorial (m - (k + 1))) := by
              conv_lhs => rw [add_mul, add_mul]
              congr 1
              · rw [hf1]; ring
              · rw [hf2]; ring
          _ = (k + 1) * Nat.factorial m + (m - k) * Nat.factorial m := by rw [h1, h2]
          _ = ((k + 1) + (m - k)) * Nat.factorial m := by ring
          _ = (m + 1) * Nat.factorial m := by rw [hadd]
          _ = Nat.factorial (m + 1) := hf3.symm

private lemma l2_hasDerivAt_pow_succ {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (k : ℕ) :
    HasDerivAt (fun t => f t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * f x ^ k * f') x := by
  have h := hf.pow (k + 1)
  rwa [Nat.add_sub_cancel] at h

private lemma l2_beta_antideriv :
    ∀ (m p : ℕ), ∃ F : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt F (t ^ m * (1 - t) ^ p) t) ∧
      F 1 - F 0 =
        ((Nat.factorial m : ℝ) * (Nat.factorial p : ℝ)) / (Nat.factorial (m + p + 1) : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro p
    refine ⟨fun s => -(1 - s) ^ (p + 1) / ((p + 1 : ℕ) : ℝ), ?_, ?_⟩
    · intro t
      have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hpow := l2_hasDerivAt_pow_succ hlin p
      refine ((hpow.neg).div_const ((p + 1 : ℕ) : ℝ)).congr_deriv ?_
      rw [pow_zero, one_mul]
      field_simp [hp1_ne]
    · dsimp only
      have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      have hfp_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hfac : (Nat.factorial (0 + p + 1) : ℝ) = ((p + 1 : ℕ) : ℝ) * (Nat.factorial p : ℝ) := by
        rw [zero_add, Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, Nat.factorial_zero, Nat.cast_one, one_mul, sub_self, zero_pow (Nat.succ_ne_zero p),
        sub_zero, one_pow]
      field_simp [hp1_ne, hfp_ne]
      ring
  | succ m ih =>
    intro p
    obtain ⟨F_prev, hF_deriv, hF_val⟩ := ih (p + 1)
    have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    refine ⟨fun s => -(s ^ (m + 1) * (1 - s) ^ (p + 1)) / ((p + 1 : ℕ) : ℝ) +
        (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * F_prev s, ?_, ?_⟩
    · intro t
      have h1 := l2_hasDerivAt_pow_succ (hasDerivAt_id' t) m
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have h2 := l2_hasDerivAt_pow_succ hlin p
      have hpart1 := ((h1.mul h2).neg).div_const ((p + 1 : ℕ) : ℝ)
      have hpart2 := (hF_deriv t).const_mul (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ))
      refine (hpart1.add hpart2).congr_deriv ?_
      field_simp [hp1_ne]
      ring
    · dsimp only
      rw [sub_self, zero_pow (Nat.succ_ne_zero p), mul_zero, neg_zero, zero_div, zero_add,
        zero_pow (Nat.succ_ne_zero m), zero_mul, neg_zero, zero_div, zero_add]
      have hdiff : (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * F_prev 1 -
          (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * F_prev 0 =
          (((m + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * (F_prev 1 - F_prev 0) := by ring
      rw [hdiff, hF_val]
      have hfm : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfp : (Nat.factorial (p + 1) : ℝ) = ((p + 1 : ℕ) : ℝ) * (Nat.factorial p : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hidx : m + (p + 1) + 1 = m + 1 + p + 1 := by omega
      rw [hidx, hfm, hfp]
      field_simp [hp1_ne]

private lemma l2_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hih hs0 (le_trans ha0 hag)

/-- **Unconditional Centered Local Ball Theorem (`n ≥ 15`, `ρ = 1 / 4`)**:
    If `15 ≤ n`, `meanW (n - 1) w ≠ 0`, `0 < varAbs (n - 1) w`, and every centered displacement
    satisfies `‖w k / meanW (n - 1) w - 1‖ ≤ 1 / 4`, then
      `∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖`. -/
set_option maxHeartbeats 400000 in
theorem centered_local_ball_strict_gt_one_w {n : ℕ} (hn : 15 ≤ n)
    (w : Fin (n - 1) → ℂ)
    (hmean : meanW (n - 1) w ≠ 0)
    (hvar : 0 < varAbs (n - 1) w)
    (hball : ∀ k : Fin (n - 1), ‖w k / meanW (n - 1) w - 1‖ ≤ 1 / 4) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖ := by
  set z_star : ℂ := meanW (n - 1) w
  set d : Fin (n - 1) → ℂ := fun k => w k / z_star - 1
  have hm_nat : 1 ≤ n - 1 := by omega
  have hn2 : 2 ≤ n := by omega
  have h1d : ∀ k : Fin (n - 1), 1 + d k = w k / z_star := by
    intro k; dsimp only [d]; ring
  have h1d_ne : ∀ k : Fin (n - 1), 1 + d k ≠ 0 := by
    intro k
    have hge : (3 / 4 : ℝ) ≤ ‖(1 : ℂ) + d k‖ := by
      have h1 : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + d k‖ + ‖-d k‖ := by
        calc ‖(1 : ℂ)‖ = ‖((1 : ℂ) + d k) + (-d k)‖ := by rw [add_neg_cancel_right]
          _ ≤ ‖(1 : ℂ) + d k‖ + ‖-d k‖ := norm_add_le _ _
      rw [norm_one, norm_neg] at h1
      linarith [hball k]
    exact norm_pos_iff.mp (by linarith)
  have hsum_d : ∑ k : Fin (n - 1), d k = 0 := by
    have hrew : ∀ k : Fin (n - 1), d k = z_star⁻¹ * (w k - z_star) := by
      intro k; dsimp only [d]; field_simp [hmean]
    simp_rw [hrew]
    rw [← Finset.mul_sum]
    dsimp only [z_star]
    rw [sum_sub_meanW hm_nat w, mul_zero]
  have hV_pos : 0 < ∑ k : Fin (n - 1), ‖d k‖ ^ 2 := by
    have hrew : ∀ k : Fin (n - 1), ‖d k‖ ^ 2 = ‖w k - z_star‖ ^ 2 / ‖z_star‖ ^ 2 := by
      intro k
      have h1 : d k = (w k - z_star) / z_star := by dsimp only [d]; field_simp [hmean]
      rw [h1, norm_div, div_pow]
    simp_rw [hrew, ← Finset.sum_div]
    have hnum_pos : 0 < ∑ k : Fin (n - 1), ‖w k - z_star‖ ^ 2 := by
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold varAbs at hvar
      exact (div_pos_iff_of_pos_right hm_pos).mp hvar
    exact div_pos hnum_pos (sq_pos_of_pos (norm_pos_iff.mpr hmean))
  -- Construct exact polynomial `G` with `G.eval 0 = 0` and `G' = ∏ k, (1 - C (1 + d k) * X)`
  let Q : Polynomial ℂ := ∏ k : Fin (n - 1), (1 - Polynomial.C (1 + d k) * Polynomial.X)
  obtain ⟨G, hG0, hGd⟩ := l2_exists_poly_antideriv Q
  -- 1. Prove `(n : ℂ) * G.eval 1 = centeredCoreFactor n d` via exact Beta-integral expansion
  have hG1 : (n : ℂ) * G.eval 1 = centeredCoreFactor n d := by
    have hint := poly_eval_eq_mul_integral_deriv G hG0 1
    rw [one_mul, hGd] at hint
    rw [hint]
    have hnm : n - 1 + 1 = n := by omega
    have hintegrand :
        (fun t : ℝ => Q.eval ((t : ℂ) * 1)) =
          fun t : ℝ => ∑ r ∈ Finset.range n,
            ((t ^ r * (1 - t) ^ (n - 1 - r) : ℝ) : ℂ) *
              ((-1 : ℂ) ^ r * elemSym (n - 1) d r) := by
      ext t
      dsimp only [Q]
      rw [mul_one, l2_poly_eval_prod]
      have hfac : ∏ k : Fin (n - 1), (1 - Polynomial.C (1 + d k) * Polynomial.X).eval (t : ℂ) =
          ∏ k : Fin (n - 1), ((1 - (t : ℂ)) - d k * (t : ℂ)) := by
        apply Finset.prod_congr rfl; intro k _
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
      rw [hfac, l2_prod_sub_eq_sum_elemSym (n - 1) d (1 - (t : ℂ)) (t : ℂ), hnm]
      apply Finset.sum_congr rfl; intro r _
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hintegrand]
    let betaPair := fun r : ℕ => Classical.choose (l2_beta_antideriv r (n - 1 - r))
    have hbeta_spec : ∀ r : ℕ,
        (∀ t : ℝ, HasDerivAt (betaPair r) (t ^ r * (1 - t) ^ (n - 1 - r)) t) ∧
        betaPair r 1 - betaPair r 0 =
          ((Nat.factorial r : ℝ) * (Nat.factorial (n - 1 - r) : ℝ)) /
            (Nat.factorial (r + (n - 1 - r) + 1) : ℝ) :=
      fun r => Classical.choose_spec (l2_beta_antideriv r (n - 1 - r))
    let c : ℕ → ℂ := fun r => (-1 : ℂ) ^ r * elemSym (n - 1) d r
    let H : ℝ → ℂ := fun s => ∑ r ∈ Finset.range n, (betaPair r s : ℝ) • c r
    have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (∑ r ∈ Finset.range n, ((t ^ r * (1 - t) ^ (n - 1 - r) : ℝ) : ℂ) * c r) t := by
      intro t _
      refine l2_hasDerivAt_finset_sum_c (Finset.range n)
        (fun r s => (betaPair r s : ℝ) • c r)
        (fun r s => ((s ^ r * (1 - s) ^ (n - 1 - r) : ℝ) : ℂ) * c r) t ?_
      intro r _
      refine ((hbeta_spec r).1 t).smul_const (c r) |>.congr_deriv ?_
      simp [Complex.real_smul]
    have hcont : Continuous (fun t : ℝ => ∑ r ∈ Finset.range n,
        ((t ^ r * (1 - t) ^ (n - 1 - r) : ℝ) : ℂ) * c r) :=
      l2_continuous_finset_sum_c (Finset.range n)
        (fun r t => ((t ^ r * (1 - t) ^ (n - 1 - r) : ℝ) : ℂ) * c r)
        (fun r _ =>
          (Complex.continuous_ofReal.comp
            ((continuous_id.pow r).mul ((continuous_const.sub continuous_id).pow (n - 1 - r)))).mul
            continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hcont.intervalIntegrable 0 1)]
    have hH_diff : (n : ℂ) * (H 1 - H 0) =
        ∑ r ∈ Finset.range n,
          ((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r := by
      dsimp only [H]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hr_le : r ≤ n - 1 := by omega
      have hidx : r + (n - 1 - r) + 1 = n := by omega
      have hterm : (betaPair r 1 : ℝ) • c r - (betaPair r 0 : ℝ) • c r =
          ((betaPair r 1 - betaPair r 0 : ℝ) : ℂ) * c r := by
        simp only [Complex.real_smul, Complex.ofReal_sub]; ring
      rw [hterm, (hbeta_spec r).2, hidx]
      have hcm := l2_choose_mul_factorial (n - 1) r hr_le
      have hfn : Nat.factorial n = n * Nat.factorial (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [Nat.factorial_succ, show n - 1 + 1 = n by omega]
      have hch_ne : ((Nat.choose (n - 1) r : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Nat.choose_pos hr_le)
      have hfn_ne : ((Nat.factorial n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero n
      have hfac_c :
          ((Nat.choose (n - 1) r : ℝ) : ℂ) *
            (((Nat.factorial r : ℝ) * (Nat.factorial (n - 1 - r) : ℝ)) : ℂ) * (n : ℂ) =
          ((Nat.factorial n : ℝ) : ℂ) := by
        have hnat : Nat.choose (n - 1) r * (Nat.factorial r * Nat.factorial (n - 1 - r)) * n =
            Nat.factorial n := by
          rw [hfn]
          calc Nat.choose (n - 1) r * (Nat.factorial r * Nat.factorial (n - 1 - r)) * n
              = (Nat.choose (n - 1) r * Nat.factorial r * Nat.factorial (n - 1 - r)) * n := by ring
            _ = Nat.factorial (n - 1) * n := by rw [hcm]
            _ = n * Nat.factorial (n - 1) := by ring
        have hcast : ((Nat.choose (n - 1) r * (Nat.factorial r * Nat.factorial (n - 1 - r)) * n : ℕ) : ℂ) =
            ((Nat.factorial n : ℕ) : ℂ) := congrArg Nat.cast hnat
        simpa [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc] using hcast
      dsimp only [c]
      simp only [Complex.ofReal_div, Complex.ofReal_mul]
      have hdiv_eq :
          (((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ)) /
            ((Nat.factorial n : ℝ) : ℂ) * (n : ℂ) =
          1 / ((Nat.choose (n - 1) r : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hch_ne
        apply mul_right_cancel₀ hfn_ne
        have h1 : (((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ)) /
            ((Nat.factorial n : ℝ) : ℂ) * ((Nat.factorial n : ℝ) : ℂ) =
            ((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ) :=
          div_mul_cancel₀ _ hfn_ne
        have h2 : (1 / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * ((Nat.choose (n - 1) r : ℝ) : ℂ) = 1 :=
          one_div_mul_cancel hch_ne
        calc (((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ)) /
              ((Nat.factorial n : ℝ) : ℂ) * (n : ℂ) * ((Nat.choose (n - 1) r : ℝ) : ℂ) *
              ((Nat.factorial n : ℝ) : ℂ)
            = ((((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ)) /
                ((Nat.factorial n : ℝ) : ℂ) * ((Nat.factorial n : ℝ) : ℂ)) *
                (n : ℂ) * ((Nat.choose (n - 1) r : ℝ) : ℂ) := by ring
          _ = ((Nat.choose (n - 1) r : ℝ) : ℂ) *
                (((Nat.factorial r : ℝ) * (Nat.factorial (n - 1 - r) : ℝ)) : ℂ) * (n : ℂ) := by
                rw [h1]; ring
          _ = ((Nat.factorial n : ℝ) : ℂ) := hfac_c
          _ = 1 * ((Nat.factorial n : ℝ) : ℂ) := (one_mul _).symm
          _ = (1 / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * ((Nat.choose (n - 1) r : ℝ) : ℂ) *
                ((Nat.factorial n : ℝ) : ℂ) := by rw [h2]
      calc (n : ℂ) *
            ((((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ)) /
              ((Nat.factorial n : ℝ) : ℂ) * ((-1 : ℂ) ^ r * elemSym (n - 1) d r))
          = ((((Nat.factorial r : ℝ) : ℂ) * ((Nat.factorial (n - 1 - r) : ℝ) : ℂ)) /
              ((Nat.factorial n : ℝ) : ℂ) * (n : ℂ)) * ((-1 : ℂ) ^ r * elemSym (n - 1) d r) := by ring
        _ = (1 / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * ((-1 : ℂ) ^ r * elemSym (n - 1) d r) := by
              rw [hdiv_eq]
        _ = ((-1 : ℂ) ^ r / ((Nat.choose (n - 1) r : ℝ) : ℂ)) * elemSym (n - 1) d r := by ring
    rw [hH_diff]
    unfold centeredCoreFactor
    have hsplit_set : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (n - 1)) := by simp
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 (n - 1) := by simp
    rw [hsplit_set, Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Complex.ofReal_one, div_one,
      elemSym_zero_right, mul_one, elemSym_one_right, hsum_d, mul_zero, zero_add]
  -- 2. Connect `(n : ℂ) * dualSmaleQuotient n w j = (n : ℂ) * (1 + d j) * G.eval ((1 + d j)⁻¹)`
  let nQ : Fin (n - 1) → ℂ := fun j => (n : ℂ) * dualSmaleQuotient n w j
  have hnQ_eq : ∀ j : Fin (n - 1), nQ j = (n : ℂ) * (1 + d j) * G.eval ((1 + d j)⁻¹) := by
    intro j
    have hq1 := eval_div_eq_dualSmaleQ hn2 (fun k => 1 + d k) hG0 hGd j
      (inv_ne_zero (h1d_ne j)) (inv_inv (1 + d j)).symm
    have hscale : dualSmaleQuotient n (fun k => 1 + d k) j = dualSmaleQuotient n w j := by
      have hfun : (fun k : Fin (n - 1) => 1 + d k) = (fun k => z_star⁻¹ * w k) := by
        ext k; rw [h1d k, div_eq_inv_mul]
      rw [hfun]
      exact dualSmaleQuotient_scale w j (inv_ne_zero hmean)
    rw [hscale] at hq1
    have hG_eq : G.eval ((1 + d j)⁻¹) / (1 + d j)⁻¹ = (1 + d j) * G.eval ((1 + d j)⁻¹) := by
      rw [div_inv_eq_mul, mul_comm]
    dsimp only [nQ]
    rw [← hq1, hG_eq]
    ring
  -- 3. Bound the segment remainder `Δ j := (1 + d j) * centeredCoreFactor n d - nQ j`
  let Δ : Fin (n - 1) → ℂ := fun j => (1 + d j) * centeredCoreFactor n d - nQ j
  have hdecomp : ∀ j : Fin (n - 1), nQ j = (1 + d j) * centeredCoreFactor n d - Δ j := by
    intro j; dsimp only [Δ]; ring
  have hΔ : ∀ j : Fin (n - 1), ‖Δ j‖ ≤ ((n : ℝ) / 2) * (2 / 3 : ℝ) ^ (n - 2) * ‖d j‖ ^ 2 := by
    intro j
    have hΔ_eq : Δ j = (n : ℂ) * (1 + d j) * (G.eval 1 - G.eval ((1 + d j)⁻¹)) := by
      dsimp only [Δ]; rw [← hG1, hnQ_eq j]; ring
    rw [hΔ_eq, norm_mul, norm_mul, Complex.norm_natCast]
    set z₁ : ℂ := (1 + d j)⁻¹
    set z₂ : ℂ := 1
    set δ : ℂ := z₂ - z₁
    have h1dj_ne : 1 + d j ≠ 0 := h1d_ne j
    have h1dj_pos : 0 < ‖1 + d j‖ := norm_pos_iff.mpr h1dj_ne
    have hδ_eq : δ = d j / (1 + d j) := by
      dsimp only [δ, z₁, z₂]
      field_simp [h1dj_ne]
      ring
    have hγ_eq : ∀ s : ℝ, z₁ + (s : ℂ) * δ = (1 + (s : ℂ) * d j) / (1 + d j) := by
      intro s
      dsimp only [δ, z₁, z₂]
      field_simp [h1dj_ne]
      ring
    set C_seg : ℝ := (2 / 3 : ℝ) ^ (n - 2) * (‖d j‖ ^ 2 / ‖1 + d j‖)
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(Polynomial.derivative G).eval (z₁ + (s : ℂ) * δ) * δ‖ ≤ C_seg * s := by
      intro s hs
      rw [hGd, hγ_eq s, norm_mul, hδ_eq, norm_div]
      dsimp only [Q]
      rw [l2_poly_eval_prod, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      -- Factor `k = j` has norm `s * ‖d j‖`
      have hfj : ‖(1 - Polynomial.C (1 + d j) * Polynomial.X).eval ((1 + (s : ℂ) * d j) / (1 + d j))‖ =
          s * ‖d j‖ := by
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        have hcancel : (1 + d j) * ((1 + (s : ℂ) * d j) / (1 + d j)) = 1 + (s : ℂ) * d j :=
          mul_div_cancel₀ _ h1dj_ne
        rw [hcancel]
        have hsub : 1 - (1 + (s : ℂ) * d j) = -((s : ℂ) * d j) := by ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      -- Each factor `k ≠ j` has norm `≤ 2 / 3` via `segment_remainder_factor_bound`
      have hfk : ∀ k ∈ Finset.univ.erase j,
          ‖(1 - Polynomial.C (1 + d k) * Polynomial.X).eval ((1 + (s : ℂ) * d j) / (1 + d j))‖ ≤
            2 / 3 := by
        intro k _
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        set u_s : ℝ := 1 - s
        have hu0 : 0 ≤ u_s := by dsimp only [u_s]; linarith [hs.2]
        have hu1 : u_s ≤ 1 := by dsimp only [u_s]; linarith [hs.1]
        have hfac_eq :
            1 - (1 + d k) * ((1 + (s : ℂ) * d j) / (1 + d j)) =
              ((u_s : ℂ) * d j - d k * (1 + ((1 - u_s : ℝ) : ℂ) * d j)) / (1 + d j) := by
          have h1u : (1 - u_s : ℝ) = s := by dsimp only [u_s]; ring
          rw [h1u]
          dsimp only [u_s]
          simp only [Complex.ofReal_sub, Complex.ofReal_one]
          field_simp [h1dj_ne]
          ring
        rw [hfac_eq]
        exact segment_remainder_factor_bound hu0 hu1 (hball j) (hball k)
      have hprod_erase :
          ∏ k ∈ Finset.univ.erase j,
            ‖(1 - Polynomial.C (1 + d k) * Polynomial.X).eval ((1 + (s : ℂ) * d j) / (1 + d j))‖ ≤
            (2 / 3 : ℝ) ^ (n - 2) := by
        have h1 := l2_prod_le_prod (Finset.univ.erase j)
          (fun k => ‖(1 - Polynomial.C (1 + d k) * Polynomial.X).eval ((1 + (s : ℂ) * d j) / (1 + d j))‖)
          (fun _ => (2 / 3 : ℝ)) (fun _ _ => norm_nonneg _) hfk
        have hconst : ∏ _k ∈ Finset.univ.erase j, (2 / 3 : ℝ) = (2 / 3 : ℝ) ^ (n - 2) := by
          have hmul := Finset.mul_prod_erase Finset.univ (fun _ : Fin (n - 1) => (2 / 3 : ℝ)) (Finset.mem_univ j)
          conv_rhs at hmul => rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hpow : (2 / 3 : ℝ) ^ (n - 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (n - 2) := by
            conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
          rw [hpow] at hmul
          exact mul_left_cancel₀ (by norm_num : (2 / 3 : ℝ) ≠ 0) hmul
        linarith
      rw [hfj]
      have hmul1 : s * ‖d j‖ * ∏ k ∈ Finset.univ.erase j,
            ‖(1 - Polynomial.C (1 + d k) * Polynomial.X).eval ((1 + (s : ℂ) * d j) / (1 + d j))‖ ≤
          s * ‖d j‖ * (2 / 3 : ℝ) ^ (n - 2) :=
        mul_le_mul_of_nonneg_left hprod_erase (mul_nonneg hs.1 (norm_nonneg _))
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (div_nonneg (norm_nonneg (d j)) (le_of_lt h1dj_pos))
      have hrhs : s * ‖d j‖ * (2 / 3 : ℝ) ^ (n - 2) * (‖d j‖ / ‖1 + d j‖) = C_seg * s := by
        dsimp only [C_seg]; ring
      linarith
    let Gseg : ℝ → ℝ := fun s => (C_seg / 2) * s ^ 2
    have hGseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Gseg (C_seg * t) t := by
      intro t _
      refine (((hasDerivAt_id' t).pow 2).const_mul (C_seg / 2)).congr_deriv ?_
      simp; ring
    have hres := l2_poly_eval_sub_norm_le_of_antideriv G z₁ z₂ Gseg (fun s => C_seg * s)
      hGseg (continuous_const.mul continuous_id) hpt
    have hGdiff : Gseg 1 - Gseg 0 = (C_seg / 2) := by
      dsimp only [Gseg]; ring
    have hmul_out := mul_le_mul_of_nonneg_left (le_trans hres (le_of_eq hGdiff))
      (mul_nonneg (Nat.cast_nonneg n) (le_of_lt h1dj_pos))
    have hcancel_out : (n : ℝ) * ‖1 + d j‖ * (C_seg / 2) =
        ((n : ℝ) / 2) * (2 / 3 : ℝ) ^ (n - 2) * ‖d j‖ ^ 2 := by
      dsimp only [C_seg]
      field_simp [ne_of_gt h1dj_pos]
      all_goals ring
    linarith
  exact (centered_local_ball_mean_sq_gt_one hn d nQ Δ hsum_d hball hV_pos hdecomp hΔ).2

/-! ### Part 3: Branch 1 (`88 / 100 ≤ (1 / z_*).re`) — Subbranches 1a & 1b -/

private lemma l2_m_div_R2_ge_5796 {R m : ℝ} (hR : 1 ≤ R) (hm : 140 * R ^ 4 + 60000 ≤ m) :
    5796 ≤ m / R ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  rw [le_div_iff₀ hR2_pos]
  have hid : 140 * (140 * R ^ 4 + 60000 - 5796 * R ^ 2) = (140 * R ^ 2 - 2898) ^ 2 + 1596 := by ring
  linarith [sq_nonneg (140 * R ^ 2 - 2898)]

private lemma l2_m_div_R_ge_12000 {R m : ℝ} (hR : 1 ≤ R) (hm : 140 * R ^ 4 + 60000 ≤ m) :
    12000 ≤ m / R := by
  have hR_pos : 0 < R := by linarith
  rw [le_div_iff₀ hR_pos]
  by_cases hR5 : R ≤ 5
  · have h1 : 12000 * R ≤ 60000 := by linarith
    have h2 : 0 ≤ 140 * R ^ 4 := by positivity
    linarith
  · have hR5' : 5 < R := not_le.mp hR5
    have hR2 : 25 ≤ R ^ 2 := by nlinarith
    have hR3 : 125 ≤ R ^ 3 := by nlinarith
    have h1 : 12000 * R ≤ 140 * R ^ 4 := by nlinarith
    linarith

private lemma l2_inv_ge_one_add_half_sub_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 + (1 / 2 : ℝ) * (1 - r ^ 2) ≤ 1 / r := by
  rw [le_div_iff₀ hr0]
  have hid : 1 - (1 + (1 / 2 : ℝ) * (1 - r ^ 2)) * r =
      (1 / 2 : ℝ) * (1 - r) * (2 - r - r ^ 2) := by ring
  have h1mr : 0 ≤ 1 - r := by linarith
  have hfac : 0 ≤ 2 - r - r ^ 2 := by nlinarith
  nlinarith

private lemma l2_re_inv_eq {z : ℂ} (hz : z ≠ 0) :
    ((1 : ℂ) / z).re = z.re / ‖z‖ ^ 2 := by
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hnorm_ne_c : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hnorm_pos
  have hmul_conj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  have hinv_eq : (1 : ℂ) / z = starRingEnd ℂ z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hz hnorm_ne_c, one_mul, mul_comm, hmul_conj]
  rw [hinv_eq, Complex.div_ofReal_re, Complex.conj_re]

private lemma l2_fac2 : (Nat.factorial 2 : ℝ) = 2 := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_zero]; norm_num

private lemma l2_fac4 : (Nat.factorial 4 : ℝ) = 24 := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_zero]; norm_num

private lemma l2_const_1a_weier :
    (2 * (53 / 100 : ℝ) / ((1 - (1 / 40 : ℝ)) ^ 2 * (76 / 100 : ℝ) ^ 3)) * (2 / 60140 : ℝ) <
      1 / 4 := by norm_num

private lemma l2_const_1a_bdry :
    (105 / 100 : ℝ) * 24 < (1 / 144 : ℝ) * ((77 / 4000 : ℝ) ^ 4 * (60141 : ℝ) ^ 3) := by norm_num

private lemma l2_const_1a_amgm :
    4 * (800 : ℝ) ^ 2 * (3 / 8 : ℝ) ^ 30 < 1 / 144 := by norm_num

private lemma l2_const_1b_beta :
    (60 / 100 : ℝ) * (55 / 100 : ℝ) * (2 / 25 : ℝ) / (1 - (2 / 25 : ℝ)) ^ 2 ≤ 4 / 100 := by
  norm_num

private lemma l2_const_1b_weier :
    2 * (60 / 100 : ℝ) * (55 / 100 : ℝ) / ((1 - (2 / 25 : ℝ)) ^ 2 * (80 / 100 : ℝ) ^ 3) ≤ 2 := by
  norm_num

private lemma l2_const_1b_bdry :
    (2 : ℝ) / ((168 / 2500 : ℝ) ^ 2 * 140 * 5796) < 1 / 200 := by norm_num

private lemma l2_const_1b_amgm :
    (64 * (2500 / 21 : ℝ) ^ 2 / 140) * (3 / 8 : ℝ) ^ 36 < 1 / 200 := by norm_num

private lemma l2_const_21_weier :
    2 * (60 / 100 : ℝ) / ((1 - (1 / 12 : ℝ)) ^ 2 * (66 / 100 : ℝ) ^ 3 * (34 / 100 : ℝ)) ≤ 15 := by
  norm_num

private lemma l2_const_21_bdry :
    (105 / 100 : ℝ) * 24 * (120 / 7 : ℝ) ^ 4 * (1 / 140 : ℝ) * (1 / (60000 : ℝ) ^ 2) <
      1 / 464 := by norm_num

private lemma l2_const_21_amgm :
    (48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000)) * (3 / 8 : ℝ) ^ 39 < 1 / 464 := by norm_num

private lemma l2_const_22_beta :
    (60 / 100 : ℝ) * (55 / 100 : ℝ) * (1 / 12 : ℝ) / (1 - (1 / 12 : ℝ)) ^ 2 ≤ 4 / 100 := by
  norm_num

private lemma l2_const_22_weier :
    2 * (60 / 100 : ℝ) * (55 / 100 : ℝ) / ((1 - (1 / 12 : ℝ)) ^ 2 * (74 / 100 : ℝ) ^ 3) ≤ 2 := by
  norm_num

private lemma l2_const_22_bdry :
    (2 : ℝ) / ((13 / 200 : ℝ) ^ 2 * 140 * 5796) < 1 / 200 := by norm_num

private lemma l2_const_22_amgm :
    (4 * (14400 / 11 : ℝ) ^ 2 / 140) * (3 / 8 : ℝ) ^ 21 < 1 / 200 := by norm_num

/-- **Wave-10 Lock 2 — Subbranch 1a** (`88 / 100 ≤ Re(1 / z_*)`, `1 ≤ R ≤ 105 / 100`):
    Unconditionally yields `∃ j, 1 < ‖(n : ℂ) * dualSmaleQuotient n u j‖`. -/
set_option maxHeartbeats 1600000 in
theorem lock2_branch1a_unconditional_w {n : ℕ} (u : Fin (n - 1) → ℂ) (k₀ : Fin (n - 1))
    (hu_le : ∀ k : Fin (n - 1), ‖u k‖ ≤ 1)
    (huk₀ : u k₀ = 1)
    (hz_ne : meanW (n - 1) u ≠ 0)
    (hnonext : 0 < varAbs (n - 1) u)
    (hR_le : 1 / ‖meanW (n - 1) u‖ ≤ 105 / 100)
    (hre : (88 / 100 : ℝ) ≤ ((1 : ℂ) / meanW (n - 1) u).re)
    (hvar : (1 / ‖meanW (n - 1) u‖) ^ 2 * varAbs (n - 1) u ≤ 55 / 100)
    (hn : 140 * (1 / ‖meanW (n - 1) u‖) ^ 4 + 60001 ≤ (n : ℝ)) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n u j‖ := by
  set z_star : ℂ := meanW (n - 1) u
  set R : ℝ := 1 / ‖z_star‖
  have hz_pos : 0 < ‖z_star‖ := norm_pos_iff.mpr hz_ne
  have hR_pos : 0 < R := div_pos zero_lt_one hz_pos
  have hn_gt : (60001 : ℝ) < (n : ℝ) := by
    have h1 : 0 < 140 * R ^ 4 := by positivity
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge_60001 : 60001 ≤ n := by
    by_contra hlt
    have hlt' : n < 60001 := not_le.mp hlt
    have hcast : (n : ℝ) < 60001 := by exact_mod_cast hlt'
    linarith
  have hn2 : 2 ≤ n := by omega
  have hm_nat : 1 ≤ n - 1 := by omega
  have hz_le_one : ‖z_star‖ ≤ 1 := norm_meanW_le_one hm_nat u hu_le
  have hR_ge_one : 1 ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hz_pos]; linarith
  have hn_ge_60141_r : (60141 : ℝ) ≤ (n : ℝ) := by
    have hR4 : (1 : ℝ) ≤ R ^ 4 := l2_one_le_pow hR_ge_one 4
    linarith
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_cast : m = (n : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
  have hm_ge : (60140 : ℝ) ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hn_le_2m : (n : ℝ) ≤ 2 * m := by linarith
  -- Case split: inside vs. outside the centered `1 / 4`-ball
  by_cases hball : ∀ k : Fin (n - 1), ‖u k / z_star - 1‖ ≤ 1 / 4
  · exact centered_local_ball_strict_gt_one_w (by omega : 15 ≤ n) u hz_ne hnonext hball
  · have hex : ∃ k : Fin (n - 1), (1 / 4 : ℝ) < ‖u k / z_star - 1‖ := by
      by_contra hno
      apply hball
      intro k
      by_contra hgt
      exact hno ⟨k, not_le.mp hgt⟩
    obtain ⟨k₁, hk₁⟩ := hex
    -- Lower bound `1 / (18 * m) < varAbs (n - 1) u`
    have hvar_lb : 1 / (18 * m) < varAbs (n - 1) u := by
      have h1 : ‖u k₁ / z_star - 1‖ = ‖u k₁ - z_star‖ / ‖z_star‖ := by
        rw [← norm_div]
        congr 1; field_simp [hz_ne]
      rw [h1] at hk₁
      have hsq : (1 / 16 : ℝ) < (‖u k₁ - z_star‖ / ‖z_star‖) ^ 2 := by nlinarith
      rw [div_pow] at hsq
      have hmul := (lt_div_iff₀ (sq_pos_of_pos hz_pos)).mp hsq
      have hz2_ge : (400 / 441 : ℝ) ≤ ‖z_star‖ ^ 2 := by
        have h1 : (100 / 105 : ℝ) ≤ ‖z_star‖ := by
          dsimp only [R] at hR_le
          have h := (div_le_iff₀ hz_pos).mp hR_le
          linarith
        nlinarith
      have hdiff_gt : (1 / 18 : ℝ) < ‖u k₁ - z_star‖ ^ 2 := by nlinarith
      have hsum_ge : ‖u k₁ - z_star‖ ^ 2 ≤ ∑ k : Fin (n - 1), ‖u k - z_star‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖u k - z_star‖ ^ 2)
          (fun k _ => sq_nonneg ‖u k - z_star‖) (Finset.mem_univ k₁)
      unfold varAbs
      change 1 / (18 * m) < (∑ k : Fin (n - 1), ‖u k - z_star‖ ^ 2) / m
      rw [div_lt_div_iff₀ (by positivity) hm_pos]
      nlinarith
    have hvar_le_gap : varAbs (n - 1) u ≤ 1 - ‖z_star‖ ^ 2 :=
      varAbs_le_one_sub_norm_meanW_sq hm_nat u hu_le
    have hgap_pos : 0 < 1 - ‖z_star‖ ^ 2 := lt_of_lt_of_le hnonext hvar_le_gap
    -- Lower bound `z_star.re ≥ (88 / 100) / R ^ 2 ≥ 8800 / 11025`
    have hzre_ge : (8800 / 11025 : ℝ) ≤ z_star.re := by
      have h1 := l2_re_inv_eq hz_ne
      rw [h1] at hre
      have h2 : (88 / 100 : ℝ) * ‖z_star‖ ^ 2 ≤ z_star.re := (le_div_iff₀ (sq_pos_of_pos hz_pos)).mp hre
      have hz2_ge : (100 / 105 : ℝ) ^ 2 ≤ ‖z_star‖ ^ 2 := by
        dsimp only [R] at hR_le
        have h := (div_le_iff₀ hz_pos).mp hR_le
        nlinarith
      nlinarith
    have hvar_le_55 : varAbs (n - 1) u ≤ 55 / 100 := by
      have hR2 : 1 ≤ R ^ 2 := l2_one_le_pow hR_ge_one 2
      have hvn := varAbs_nonneg (n - 1) u
      nlinarith
    -- Apply `norm_nQ_ge_of_split` at `j = k₀` with `t₀ = 1/40`, `ρ = 1/40`, `a = 77/100`, `B = 2/39`, `c_amgm = 1/2`
    have hexpB : Real.exp (2 / 39 : ℝ) ≤ 53 / 50 := exp_two_elevenths_le_six_fifths.2.2
    have hC₀_le : (1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ) ≤ 53 / 100 := by linarith
    have hβ_ge : (76 / 100 : ℝ) ≤
        (77 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u * (1 / 40 : ℝ) /
          (1 - (1 / 40 : ℝ)) ^ 2 := by
      have h1 : ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u ≤
          (53 / 100 : ℝ) * (55 / 100 : ℝ) :=
        mul_le_mul hC₀_le hvar_le_55 (varAbs_nonneg _ _) (by norm_num)
      have h2 : ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u * (1 / 40 : ℝ) /
          (1 - (1 / 40 : ℝ)) ^ 2 ≤
          (53 / 100 : ℝ) * (55 / 100 : ℝ) * (1 / 40 : ℝ) / (1 - (1 / 40 : ℝ)) ^ 2 := by
        have hden : (0 : ℝ) < (1 - (1 / 40 : ℝ)) ^ 2 := by norm_num
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (le_of_lt hden)
      have hnum : (53 / 100 : ℝ) * (55 / 100 : ℝ) * (1 / 40 : ℝ) / (1 - (1 / 40 : ℝ)) ^ 2 ≤ 1 / 100 := by
        norm_num
      linarith only [h2, hnum]
    have hhead : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 40 : ℝ),
        1 - (1 / 40 : ℝ) ≤ ‖1 - (t : ℂ) * z_star‖ ∧
        ‖1 - (t : ℂ) * z_star‖ ≤ Real.exp (-(77 / 100 : ℝ) * t) ∧
        ∀ k : Fin (n - 1),
          ‖-((t : ℂ) * (u k - z_star)) / (1 - (t : ℂ) * z_star)‖ ≤ 2 / 39 := by
      intro t ht
      have hlow : 1 - (1 / 40 : ℝ) ≤ ‖1 - (t : ℂ) * z_star‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (t : ℂ) * z_star‖ + ‖(t : ℂ) * z_star‖ := by
          calc ‖(1 : ℂ)‖ = ‖(1 - (t : ℂ) * z_star) + (t : ℂ) * z_star‖ := by ring_nf
            _ ≤ ‖1 - (t : ℂ) * z_star‖ + ‖(t : ℂ) * z_star‖ := norm_add_le _ _
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
        have ht_le : t * ‖z_star‖ ≤ 1 / 40 := by nlinarith only [ht.1, ht.2, hz_le_one]
        linarith only [htri, ht_le]
      have hup : ‖1 - (t : ℂ) * z_star‖ ≤ Real.exp (-(77 / 100 : ℝ) * t) := by
        have hsq : ‖1 - (t : ℂ) * z_star‖ ^ 2 ≤ (Real.exp (-(77 / 100 : ℝ) * t)) ^ 2 := by
          rw [l2_norm_sq_one_sub_real_mul, ← Real.exp_nat_mul]
          have h1 : 1 - 2 * t * z_star.re + t ^ 2 * ‖z_star‖ ^ 2 ≤
              1 + ((2 : ℕ) : ℝ) * (-(77 / 100 : ℝ) * t) := by
            have hz2 : ‖z_star‖ ^ 2 ≤ 1 := by nlinarith only [hz_le_one, norm_nonneg z_star]
            have ht2 : t ^ 2 ≤ (1 / 40 : ℝ) * t := by nlinarith only [ht.1, ht.2]
            have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
            rw [hcast]
            nlinarith only [ht.1, ht2, hz2, hzre_ge, sq_nonneg t]
          exact le_trans h1 (by linarith only [Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-(77 / 100 : ℝ) * t))])
        exact le_of_sq_le_sq hsq (le_of_lt (Real.exp_pos _))
      refine ⟨hlow, hup, ?_⟩
      intro k
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hdiff : ‖u k - z_star‖ ≤ 2 := by
        calc ‖u k - z_star‖ ≤ ‖u k‖ + ‖z_star‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith only [hu_le k, hz_le_one]
      rw [div_le_iff₀ (by linarith only [hlow])]
      nlinarith only [ht.1, ht.2, hlow, hdiff]
    have htail : ∀ t ∈ Set.Icc (1 / 40 : ℝ) 1,
        ‖1 - (t : ℂ) * z_star‖ ^ 2 + t ^ 2 * varAbs (n - 1) u ≤ 1 - (1 / 2 : ℝ) * t ∧
        0 ≤ 1 - (1 / 2 : ℝ) * t := by
      intro t ht
      refine ⟨?_, by linarith [ht.2]⟩
      rw [l2_norm_sq_one_sub_real_mul]
      have hsum_le : ‖z_star‖ ^ 2 + varAbs (n - 1) u ≤ 1 := by linarith [hvar_le_gap]
      have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
      have h1 : t ^ 2 * (‖z_star‖ ^ 2 + varAbs (n - 1) u) ≤ t := by
        nlinarith [sq_nonneg t, hsum_le, ht2]
      nlinarith [ht.1, hzre_ge]
    have hsplit := norm_nQ_ge_of_split hn2 u k₀ huk₀ hz_ne
      (by norm_num : (0 : ℝ) < 1 / 40) (by norm_num : (1 / 40 : ℝ) ≤ 1)
      (by norm_num : (1 / 40 : ℝ) < 1) (by norm_num : (0 : ℝ) < 77 / 100)
      (by norm_num : (0 : ℝ) ≤ 2 / 39) (by norm_num : (0 : ℝ) < 1 / 2)
      hhead (by linarith) htail
    dsimp only at hsplit
    -- Main term `≥ 1 + (1/2) * (1 - ‖z_star‖^2)`
    have hmain : 1 + (1 / 2 : ℝ) * (1 - ‖z_star‖ ^ 2) ≤ 1 / ‖z_star‖ :=
      l2_inv_ge_one_add_half_sub_sq hz_pos hz_le_one
    -- Weierstrass term `< (1/4) * (1 - ‖z_star‖^2)`
    have hweier :
        (2 * ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u /
          ((1 - (1 / 40 : ℝ)) ^ 2 *
            ((77 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u * (1 / 40 : ℝ) /
              (1 - (1 / 40 : ℝ)) ^ 2) ^ 3)) * ((n : ℝ) / m ^ 2) <
        (1 / 4 : ℝ) * (1 - ‖z_star‖ ^ 2) := by
      have hβ3 : (76 / 100 : ℝ) ^ 3 ≤
          ((77 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u * (1 / 40 : ℝ) /
            (1 - (1 / 40 : ℝ)) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hβ_ge 3
      have hcoef :
          2 * ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u /
            ((1 - (1 / 40 : ℝ)) ^ 2 *
              ((77 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u * (1 / 40 : ℝ) /
                (1 - (1 / 40 : ℝ)) ^ 2) ^ 3) ≤
          (2 * (53 / 100 : ℝ) / ((1 - (1 / 40 : ℝ)) ^ 2 * (76 / 100 : ℝ) ^ 3)) * varAbs (n - 1) u := by
        have hnum : 2 * ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u ≤
            2 * (53 / 100 : ℝ) * varAbs (n - 1) u := by nlinarith [hC₀_le, hnonext]
        have hden_le : (1 - (1 / 40 : ℝ)) ^ 2 * (76 / 100 : ℝ) ^ 3 ≤
            (1 - (1 / 40 : ℝ)) ^ 2 *
              ((77 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 39 : ℝ)) * varAbs (n - 1) u * (1 / 40 : ℝ) /
                (1 - (1 / 40 : ℝ)) ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left hβ3 (by norm_num)
        have hdiv := l2_div_le_div (mul_nonneg (by positivity) (varAbs_nonneg _ _)) hnum (by positivity) hden_le
        have hrhs : 2 * (53 / 100 : ℝ) * varAbs (n - 1) u /
            ((1 - (1 / 40 : ℝ)) ^ 2 * (76 / 100 : ℝ) ^ 3) =
            (2 * (53 / 100 : ℝ) / ((1 - (1 / 40 : ℝ)) ^ 2 * (76 / 100 : ℝ) ^ 3)) * varAbs (n - 1) u := by
          ring
        exact le_trans hdiv (le_of_eq hrhs)
      have hnm2 : (n : ℝ) / m ^ 2 ≤ 2 / 60140 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by norm_num)]
        nlinarith only [hn_le_2m, hm_ge]
      have hprod := mul_le_mul hcoef hnm2 (by positivity) (mul_nonneg (by norm_num) (le_of_lt hnonext))
      have hconst := l2_const_1a_weier
      have hlt1 : (2 * (53 / 100 : ℝ) / ((1 - (1 / 40 : ℝ)) ^ 2 * (76 / 100 : ℝ) ^ 3)) *
          varAbs (n - 1) u * (2 / 60140 : ℝ) < (1 / 4 : ℝ) * varAbs (n - 1) u := by
        have h := mul_lt_mul_of_pos_right hconst hnonext
        linarith only [h]
      linarith only [hprod, hlt1, hvar_le_gap]
    -- Boundary term `< (1 / 144) / m`
    have hbdry : Real.exp (-(77 / 100 : ℝ) * (1 / 40 : ℝ) * (n : ℝ)) / ‖z_star‖ < (1 / 144 : ℝ) / m := by
      set x : ℝ := (77 / 4000 : ℝ) * (n : ℝ)
      have hx_pos : 0 < x := by dsimp only [x]; positivity
      have harg : -(77 / 100 : ℝ) * (1 / 40 : ℝ) * (n : ℝ) = -x := by dsimp only [x]; ring
      rw [harg]
      have hexp := exp_neg_le_factorial_div_pow hx_pos 4
      rw [l2_fac4] at hexp
      have h1 : Real.exp (-x) / ‖z_star‖ ≤ (105 / 100 : ℝ) * (24 / x ^ 4) := by
        have h := mul_le_mul hR_le hexp (le_of_lt (Real.exp_pos _)) (by norm_num)
        have hl : R * Real.exp (-x) = Real.exp (-x) / ‖z_star‖ := by dsimp only [R]; ring
        linarith
      have h2 : (105 / 100 : ℝ) * (24 / x ^ 4) < (1 / 144 : ℝ) / m := by
        have hm_lt_n : m < (n : ℝ) := by linarith
        have hx4_pos : 0 < x ^ 4 := pow_pos hx_pos 4
        rw [show (105 / 100 : ℝ) * (24 / x ^ 4) = (105 / 100 : ℝ) * 24 / x ^ 4 by ring,
          div_lt_div_iff₀ hx4_pos hm_pos]
        have hn3 : (60141 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hn_ge_60141_r 3
        have hx4_ge : (77 / 4000 : ℝ) ^ 4 * (60141 : ℝ) ^ 3 * m < x ^ 4 := by
          dsimp only [x]
          rw [mul_pow, show (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) by ring]
          have h1 : (60141 : ℝ) ^ 3 * m < (n : ℝ) ^ 3 * (n : ℝ) := by
            have ha := mul_le_mul_of_nonneg_right hn3 (le_of_lt hm_pos)
            have hb := mul_lt_mul_of_pos_left hm_lt_n (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (77 / 4000 : ℝ) ^ 4)
          linarith
        have hnum := l2_const_1a_bdry
        nlinarith [hm_pos]
      linarith
    -- AM-GM tail term `< (1 / 144) / m`
    have hamgm : (n : ℝ) * Real.exp (-((1 / 2 : ℝ) * (1 / 40 : ℝ) * m / 2)) < (1 / 144 : ℝ) / m := by
      set x : ℝ := m / 160
      have hx_pos : 0 < x := by dsimp only [x]; positivity
      have harg : -((1 / 2 : ℝ) * (1 / 40 : ℝ) * m / 2) = -(x / 5) + -(4 * x / 5) := by
        dsimp only [x]; ring
      rw [harg, Real.exp_add]
      have hpart1 : Real.exp (-(x / 5)) ≤ 2 / (x / 5) ^ 2 := by
        have h := exp_neg_le_factorial_div_pow (by positivity : 0 < x / 5) 2
        rwa [l2_fac2] at h
      have hpart2 : Real.exp (-(4 * x / 5)) ≤ (3 / 8 : ℝ) ^ 30 := by
        have h30 : (30 : ℝ) ≤ 4 * x / 5 := by dsimp only [x]; linarith
        calc Real.exp (-(4 * x / 5))
            ≤ Real.exp (-((30 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
          _ ≤ (3 / 8 : ℝ) ^ 30 := exp_neg_nat_le_three_eighths_pow 30
      have hprod1 : (n : ℝ) * Real.exp (-(x / 5)) ≤ 4 * (800 : ℝ) ^ 2 / m := by
        have h1 : (n : ℝ) * Real.exp (-(x / 5)) ≤ (2 * m) * (2 / (x / 5) ^ 2) :=
          mul_le_mul hn_le_2m hpart1 (le_of_lt (Real.exp_pos _)) (by positivity)
        have h2 : (2 * m) * (2 / (x / 5) ^ 2) = 4 * (800 : ℝ) ^ 2 / m := by
          dsimp only [x]; field_simp [ne_of_gt hm_pos]; all_goals ring
        linarith
      have hprod2 : (n : ℝ) * (Real.exp (-(x / 5)) * Real.exp (-(4 * x / 5))) ≤
          (4 * (800 : ℝ) ^ 2 * (3 / 8 : ℝ) ^ 30) / m := by
        have h := mul_le_mul hprod1 hpart2 (le_of_lt (Real.exp_pos _)) (by positivity)
        have hl : (n : ℝ) * Real.exp (-(x / 5)) * Real.exp (-(4 * x / 5)) =
            (n : ℝ) * (Real.exp (-(x / 5)) * Real.exp (-(4 * x / 5))) := by ring
        have hr : 4 * (800 : ℝ) ^ 2 / m * (3 / 8 : ℝ) ^ 30 =
            (4 * (800 : ℝ) ^ 2 * (3 / 8 : ℝ) ^ 30) / m := by ring
        linarith
      have hlt := div_lt_div_of_pos_right l2_const_1a_amgm hm_pos
      linarith
    have hsum_tail :
        Real.exp (-(77 / 100 : ℝ) * (1 / 40 : ℝ) * (n : ℝ)) / ‖z_star‖ +
          (n : ℝ) * Real.exp (-((1 / 2 : ℝ) * (1 / 40 : ℝ) * m / 2)) <
        (1 / 4 : ℝ) * (1 - ‖z_star‖ ^ 2) := by
      have h1 : (1 / 144 : ℝ) / m + (1 / 144 : ℝ) / m = (1 / 4 : ℝ) * (1 / (18 * m)) := by ring
      linarith
    refine ⟨k₀, ?_⟩
    linarith

/-- **Wave-10 Lock 2 — Subbranch 1b** (`88 / 100 ≤ Re(1 / z_*)`, `105 / 100 < R`):
    Unconditionally yields `∃ j, 1 < ‖(n : ℂ) * dualSmaleQuotient n u j‖`. -/
set_option maxHeartbeats 1600000 in
theorem lock2_branch1b_unconditional_w {n : ℕ} (u : Fin (n - 1) → ℂ) (k₀ : Fin (n - 1))
    (hu_le : ∀ k : Fin (n - 1), ‖u k‖ ≤ 1)
    (huk₀ : u k₀ = 1)
    (hz_ne : meanW (n - 1) u ≠ 0)
    (hR_gt : 105 / 100 < 1 / ‖meanW (n - 1) u‖)
    (hre : (88 / 100 : ℝ) ≤ ((1 : ℂ) / meanW (n - 1) u).re)
    (hvar : (1 / ‖meanW (n - 1) u‖) ^ 2 * varAbs (n - 1) u ≤ 55 / 100)
    (hn : 140 * (1 / ‖meanW (n - 1) u‖) ^ 4 + 60001 ≤ (n : ℝ)) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n u j‖ := by
  set z_star : ℂ := meanW (n - 1) u
  set R : ℝ := 1 / ‖z_star‖
  have hz_pos : 0 < ‖z_star‖ := norm_pos_iff.mpr hz_ne
  have hR_ge_one : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  have hR4_pos : 0 < R ^ 4 := pow_pos hR_pos 4
  have hn_gt : (60001 : ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge_60001 : 60001 ≤ n := by
    by_contra hlt
    have hcast : (n : ℝ) < 60001 := by exact_mod_cast (not_le.mp hlt)
    linarith
  have hn2 : 2 ≤ n := by omega
  have hm_nat : 1 ≤ n - 1 := by omega
  have hz_le_one : ‖z_star‖ ≤ 1 := norm_meanW_le_one hm_nat u hu_le
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_cast : m = (n : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
  have hm_ge_full : 140 * R ^ 4 + 60000 ≤ m := by linarith
  have hm_ge_R4 : 140 * R ^ 4 ≤ m := by linarith
  have hm_ge_60000 : (60000 : ℝ) ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hn_le_2m : (n : ℝ) ≤ 2 * m := by linarith
  have hm_div_R2 : 5796 ≤ m / R ^ 2 := l2_m_div_R2_ge_5796 hR_ge_one hm_ge_full
  have hz_norm_sq : ‖z_star‖ ^ 2 = 1 / R ^ 2 := by
    dsimp only [R]; field_simp [ne_of_gt hz_pos]
  have hzre_ge : (88 / 100 : ℝ) / R ^ 2 ≤ z_star.re := by
    have h1 := l2_re_inv_eq hz_ne
    rw [h1, hz_norm_sq] at hre
    have h2 : (88 / 100 : ℝ) * (1 / R ^ 2) ≤ z_star.re :=
      (le_div_iff₀ (div_pos zero_lt_one hR2_pos)).mp hre
    have h2' : (88 / 100 : ℝ) * (1 / R ^ 2) = (88 / 100 : ℝ) / R ^ 2 := by ring
    linarith
  have hvar_le : varAbs (n - 1) u ≤ (55 / 100 : ℝ) / R ^ 2 := by
    rw [le_div_iff₀ hR2_pos, mul_comm]; exact hvar
  -- Apply `norm_nQ_ge_of_split` at `j = k₀` with `t₀ = 2/25`, `ρ = 2/25`, `a = (84/100)/R^2`, `B = 4/23`, `c_amgm = (21/100)/R^2`
  have hexpB : Real.exp (4 / 23 : ℝ) ≤ 6 / 5 := exp_two_elevenths_le_six_fifths.2.1
  have hC₀_le : (1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ) ≤ 60 / 100 := by linarith
  have hβ_ge : (80 / 100 : ℝ) / R ^ 2 ≤
      (84 / 100 : ℝ) / R ^ 2 -
        ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u * (2 / 25 : ℝ) /
          (1 - (2 / 25 : ℝ)) ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u ≤
        (60 / 100 : ℝ) * ((55 / 100 : ℝ) / R ^ 2) :=
      mul_le_mul hC₀_le hvar_le (varAbs_nonneg _ _) (by norm_num)
    have h2 : ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u * (2 / 25 : ℝ) /
        (1 - (2 / 25 : ℝ)) ^ 2 ≤
        ((60 / 100 : ℝ) * (55 / 100 : ℝ) * (2 / 25 : ℝ) / (1 - (2 / 25 : ℝ)) ^ 2) / R ^ 2 := by
      have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2 / 25))
        (by norm_num : (0 : ℝ) ≤ (1 - (2 / 25 : ℝ)) ^ 2)
      have hr : (60 / 100 : ℝ) * ((55 / 100 : ℝ) / R ^ 2) * (2 / 25 : ℝ) / (1 - (2 / 25 : ℝ)) ^ 2 =
          ((60 / 100 : ℝ) * (55 / 100 : ℝ) * (2 / 25 : ℝ) / (1 - (2 / 25 : ℝ)) ^ 2) / R ^ 2 := by ring
      linarith
    have hdiv := div_le_div_of_nonneg_right l2_const_1b_beta (le_of_lt hR2_pos)
    have hsub : (84 / 100 : ℝ) / R ^ 2 - (4 / 100 : ℝ) / R ^ 2 = (80 / 100 : ℝ) / R ^ 2 := by ring
    linarith
  have hhead : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 25 : ℝ),
      1 - (2 / 25 : ℝ) ≤ ‖1 - (t : ℂ) * z_star‖ ∧
      ‖1 - (t : ℂ) * z_star‖ ≤ Real.exp (-((84 / 100 : ℝ) / R ^ 2) * t) ∧
      ∀ k : Fin (n - 1),
        ‖-((t : ℂ) * (u k - z_star)) / (1 - (t : ℂ) * z_star)‖ ≤ 4 / 23 := by
    intro t ht
    have hlow : 1 - (2 / 25 : ℝ) ≤ ‖1 - (t : ℂ) * z_star‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (t : ℂ) * z_star‖ + ‖(t : ℂ) * z_star‖ := by
        calc ‖(1 : ℂ)‖ = ‖(1 - (t : ℂ) * z_star) + (t : ℂ) * z_star‖ := by ring_nf
          _ ≤ ‖1 - (t : ℂ) * z_star‖ + ‖(t : ℂ) * z_star‖ := norm_add_le _ _
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
      have ht_le : t * ‖z_star‖ ≤ 2 / 25 := by nlinarith [ht.1, ht.2, hz_le_one]
      linarith
    have hup : ‖1 - (t : ℂ) * z_star‖ ≤ Real.exp (-((84 / 100 : ℝ) / R ^ 2) * t) := by
      have hsq : ‖1 - (t : ℂ) * z_star‖ ^ 2 ≤ (Real.exp (-((84 / 100 : ℝ) / R ^ 2) * t)) ^ 2 := by
        rw [l2_norm_sq_one_sub_real_mul, hz_norm_sq, ← Real.exp_nat_mul]
        have h1 : 1 - 2 * t * z_star.re + t ^ 2 * (1 / R ^ 2) ≤
            1 + ((2 : ℕ) : ℝ) * (-((84 / 100 : ℝ) / R ^ 2) * t) := by
          have ht2 : t ^ 2 ≤ (2 / 25 : ℝ) * t := by nlinarith [ht.1, ht.2]
          have h2 : t ^ 2 * (1 / R ^ 2) ≤ (2 / 25 : ℝ) * t * (1 / R ^ 2) :=
            mul_le_mul_of_nonneg_right ht2 (by positivity)
          have h3 : 2 * t * ((88 / 100 : ℝ) / R ^ 2) ≤ 2 * t * z_star.re :=
            mul_le_mul_of_nonneg_left hzre_ge (by linarith [ht.1])
          have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
          rw [hcast]
          have hid : 1 - 2 * t * ((88 / 100 : ℝ) / R ^ 2) + (2 / 25 : ℝ) * t * (1 / R ^ 2) =
              1 + 2 * (-((84 / 100 : ℝ) / R ^ 2) * t) := by ring
          linarith
        exact le_trans h1
          (by linarith [Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-((84 / 100 : ℝ) / R ^ 2) * t))])
      exact le_of_sq_le_sq hsq (le_of_lt (Real.exp_pos _))
    refine ⟨hlow, hup, ?_⟩
    intro k
    rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hdiff : ‖u k - z_star‖ ≤ 2 := by
      calc ‖u k - z_star‖ ≤ ‖u k‖ + ‖z_star‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hu_le k, hz_le_one]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [ht.1, ht.2, hlow]
  have htail : ∀ t ∈ Set.Icc (2 / 25 : ℝ) 1,
      ‖1 - (t : ℂ) * z_star‖ ^ 2 + t ^ 2 * varAbs (n - 1) u ≤ 1 - ((21 / 100 : ℝ) / R ^ 2) * t ∧
      0 ≤ 1 - ((21 / 100 : ℝ) / R ^ 2) * t := by
    intro t ht
    constructor
    · rw [l2_norm_sq_one_sub_real_mul, hz_norm_sq]
      have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
      have h1 : t ^ 2 * (1 / R ^ 2) + t ^ 2 * varAbs (n - 1) u ≤
          t * ((155 / 100 : ℝ) / R ^ 2) := by
        have ha : 1 / R ^ 2 + varAbs (n - 1) u ≤ (155 / 100 : ℝ) / R ^ 2 := by
          have hid : 1 / R ^ 2 + (55 / 100 : ℝ) / R ^ 2 = (155 / 100 : ℝ) / R ^ 2 := by ring
          linarith
        have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
        have hc := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ (155 / 100 : ℝ) / R ^ 2)
        linarith
      have h2 : 2 * t * ((88 / 100 : ℝ) / R ^ 2) ≤ 2 * t * z_star.re :=
        mul_le_mul_of_nonneg_left hzre_ge (by linarith [ht.1])
      have hid : 1 - 2 * t * ((88 / 100 : ℝ) / R ^ 2) + t * ((155 / 100 : ℝ) / R ^ 2) =
          1 - ((21 / 100 : ℝ) / R ^ 2) * t := by ring
      linarith
    · have hR2_ge : 1 ≤ R ^ 2 := l2_one_le_pow hR_ge_one 2
      have h1 : ((21 / 100 : ℝ) / R ^ 2) * t ≤ (21 / 100 : ℝ) * 1 := by
        have ha : (21 / 100 : ℝ) / R ^ 2 ≤ 21 / 100 := by
          rw [div_le_iff₀ hR2_pos]; linarith
        exact mul_le_mul ha ht.2 (by linarith [ht.1]) (by norm_num)
      linarith
  have hsplit := norm_nQ_ge_of_split hn2 u k₀ huk₀ hz_ne
    (by norm_num : (0 : ℝ) < 2 / 25) (by norm_num : (2 / 25 : ℝ) ≤ 1)
    (by norm_num : (2 / 25 : ℝ) < 1) (by positivity : 0 < (84 / 100 : ℝ) / R ^ 2)
    (by norm_num : (0 : ℝ) ≤ 4 / 23) (by positivity : 0 < (21 / 100 : ℝ) / R ^ 2)
    hhead (lt_of_lt_of_le (by positivity) hβ_ge) htail
  dsimp only at hsplit
  -- Weierstrass term `≤ 2 / 100` via `lock2_wave10_vcut_margins`
  have hweier :
      (2 * ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u /
        ((1 - (2 / 25 : ℝ)) ^ 2 *
          ((84 / 100 : ℝ) / R ^ 2 -
            ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u * (2 / 25 : ℝ) /
              (1 - (2 / 25 : ℝ)) ^ 2) ^ 3)) * ((n : ℝ) / m ^ 2) ≤ 2 / 100 := by
    have hβ3 : ((80 / 100 : ℝ) / R ^ 2) ^ 3 ≤
        ((84 / 100 : ℝ) / R ^ 2 -
          ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u * (2 / 25 : ℝ) /
            (1 - (2 / 25 : ℝ)) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hβ_ge 3
    have hnum : 2 * ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u ≤
        2 * (60 / 100 : ℝ) * ((55 / 100 : ℝ) / R ^ 2) := by
      have h := mul_le_mul hC₀_le hvar_le (varAbs_nonneg _ _) (by norm_num)
      linarith
    have hden_le : (1 - (2 / 25 : ℝ)) ^ 2 * ((80 / 100 : ℝ) / R ^ 2) ^ 3 ≤
        (1 - (2 / 25 : ℝ)) ^ 2 *
          ((84 / 100 : ℝ) / R ^ 2 -
            ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u * (2 / 25 : ℝ) /
              (1 - (2 / 25 : ℝ)) ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left hβ3 (by norm_num)
    have hdiv := l2_div_le_div (mul_nonneg (by positivity) (varAbs_nonneg _ _)) hnum (by positivity) hden_le
    have hsimp :
        2 * (60 / 100 : ℝ) * ((55 / 100 : ℝ) / R ^ 2) /
          ((1 - (2 / 25 : ℝ)) ^ 2 * ((80 / 100 : ℝ) / R ^ 2) ^ 3) =
        (2 * (60 / 100 : ℝ) * (55 / 100 : ℝ) / ((1 - (2 / 25 : ℝ)) ^ 2 * (80 / 100 : ℝ) ^ 3)) * R ^ 4 := by
      field_simp [ne_of_gt hR_pos]; all_goals ring
    have hcoef_le :
        2 * ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u /
          ((1 - (2 / 25 : ℝ)) ^ 2 *
            ((84 / 100 : ℝ) / R ^ 2 -
              ((1 / 2 : ℝ) * Real.exp (4 / 23 : ℝ)) * varAbs (n - 1) u * (2 / 25 : ℝ) /
                (1 - (2 / 25 : ℝ)) ^ 2) ^ 3) ≤ 2 * R ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right l2_const_1b_weier (le_of_lt hR4_pos)
      exact le_trans hdiv (by rw [hsimp]; exact h1)
    have hmul := mul_le_mul_of_nonneg_right hcoef_le (by positivity : (0 : ℝ) ≤ (n : ℝ) / m ^ 2)
    have hvc := lock2_wave10_vcut_margins.2.2.2 R (n : ℝ) hR_ge_one (by linarith only [hm_ge_full, hm_cast])
    rw [← hm_cast] at hvc
    have heq : 2 * R ^ 4 * ((n : ℝ) / m ^ 2) = 2 * R ^ 4 * (n : ℝ) / m ^ 2 := by ring
    linarith only [hmul, hvc, heq]
  -- Boundary term `< 1 / 200`
  have hbdry :
      Real.exp (-((84 / 100 : ℝ) / R ^ 2) * (2 / 25 : ℝ) * (n : ℝ)) / ‖z_star‖ < 1 / 200 := by
    set x : ℝ := (168 / 2500 : ℝ) * ((n : ℝ) / R ^ 2)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have harg : -((84 / 100 : ℝ) / R ^ 2) * (2 / 25 : ℝ) * (n : ℝ) = -x := by dsimp only [x]; ring
    rw [harg]
    have hexp := exp_neg_le_factorial_div_pow hx_pos 2
    rw [l2_fac2] at hexp
    have h1 : Real.exp (-x) / ‖z_star‖ ≤ R * (2 / x ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hexp (le_of_lt hR_pos)
      have hl : R * Real.exp (-x) = Real.exp (-x) / ‖z_star‖ := by dsimp only [R]; ring
      linarith
    have hn_div_R2_1 : 140 * R ^ 2 ≤ (n : ℝ) / R ^ 2 := by
      rw [le_div_iff₀ hR2_pos]; nlinarith [hm_ge_R4, hm_cast]
    have hn_div_R2_2 : 5796 ≤ (n : ℝ) / R ^ 2 := by
      have hm_le_n : m ≤ (n : ℝ) := by linarith
      exact le_trans hm_div_R2 (div_le_div_of_nonneg_right hm_le_n (le_of_lt hR2_pos))
    have hx2_ge : ((168 / 2500 : ℝ) ^ 2 * 140 * 5796) * R ^ 2 ≤ x ^ 2 := by
      dsimp only [x]
      have ha : (168 / 2500 : ℝ) * (140 * R ^ 2) ≤ (168 / 2500 : ℝ) * ((n : ℝ) / R ^ 2) :=
        mul_le_mul_of_nonneg_left hn_div_R2_1 (by norm_num)
      have hb : (168 / 2500 : ℝ) * 5796 ≤ (168 / 2500 : ℝ) * ((n : ℝ) / R ^ 2) :=
        mul_le_mul_of_nonneg_left hn_div_R2_2 (by norm_num)
      have hprod := mul_le_mul ha hb (by positivity) (by positivity)
      have hl : (168 / 2500 : ℝ) * (140 * R ^ 2) * ((168 / 2500 : ℝ) * 5796) =
          ((168 / 2500 : ℝ) ^ 2 * 140 * 5796) * R ^ 2 := by ring
      linarith [sq ((168 / 2500 : ℝ) * ((n : ℝ) / R ^ 2))]
    have h2 : R * (2 / x ^ 2) ≤ 2 / ((168 / 2500 : ℝ) ^ 2 * 140 * 5796) := by
      rw [show R * (2 / x ^ 2) = 2 * R / x ^ 2 by ring,
        div_le_div_iff₀ (sq_pos_of_pos hx_pos) (by norm_num)]
      have hR_le_R2 : R ≤ R ^ 2 := by nlinarith [hR_ge_one]
      nlinarith [hx2_ge, hR_le_R2]
    linarith [l2_const_1b_bdry]
  -- AM-GM tail term `< 1 / 200`
  have hamgm : (n : ℝ) * Real.exp (-(((21 / 100 : ℝ) / R ^ 2) * (2 / 25 : ℝ) * m / 2)) < 1 / 200 := by
    set x : ℝ := (21 / 2500 : ℝ) * (m / R ^ 2)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have harg : -(((21 / 100 : ℝ) / R ^ 2) * (2 / 25 : ℝ) * m / 2) = -(x / 4) + -(3 * x / 4) := by
      dsimp only [x]; ring
    rw [harg, Real.exp_add]
    have hpart1 : Real.exp (-(x / 4)) ≤ 2 / (x / 4) ^ 2 := by
      have h := exp_neg_le_factorial_div_pow (by positivity : 0 < x / 4) 2
      rwa [l2_fac2] at h
    have hpart2 : Real.exp (-(3 * x / 4)) ≤ (3 / 8 : ℝ) ^ 36 := by
      have h36 : (36 : ℝ) ≤ 3 * x / 4 := by
        dsimp only [x]
        have h := mul_le_mul_of_nonneg_left hm_div_R2 (by norm_num : (0 : ℝ) ≤ 21 / 2500)
        linarith
      calc Real.exp (-(3 * x / 4))
          ≤ Real.exp (-((36 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
        _ ≤ (3 / 8 : ℝ) ^ 36 := exp_neg_nat_le_three_eighths_pow 36
    have hprod1 : (n : ℝ) * Real.exp (-(x / 4)) ≤ 64 * (2500 / 21 : ℝ) ^ 2 / 140 := by
      have h1 : (n : ℝ) * Real.exp (-(x / 4)) ≤ (2 * m) * (2 / (x / 4) ^ 2) :=
        mul_le_mul hn_le_2m hpart1 (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 : (2 * m) * (2 / (x / 4) ^ 2) = 64 * (2500 / 21 : ℝ) ^ 2 * (R ^ 4 / m) := by
        dsimp only [x]
        field_simp [ne_of_gt hm_pos, ne_of_gt hR_pos]
        all_goals ring
      have h3 : R ^ 4 / m ≤ 1 / 140 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 64 * (2500 / 21 : ℝ) ^ 2)
      linarith
    have hprod2 : (n : ℝ) * (Real.exp (-(x / 4)) * Real.exp (-(3 * x / 4))) ≤
        (64 * (2500 / 21 : ℝ) ^ 2 / 140) * (3 / 8 : ℝ) ^ 36 := by
      have h := mul_le_mul hprod1 hpart2 (le_of_lt (Real.exp_pos _)) (by positivity)
      have hl : (n : ℝ) * Real.exp (-(x / 4)) * Real.exp (-(3 * x / 4)) =
          (n : ℝ) * (Real.exp (-(x / 4)) * Real.exp (-(3 * x / 4))) := by ring
      linarith
    exact lt_of_le_of_lt hprod2 l2_const_1b_amgm
  refine ⟨k₀, ?_⟩
  linarith only [hsplit, hR_gt, hweier, hbdry, hamgm]

/-! ### Part 4: Branch 2 (`(1 / z_*).re < 88 / 100`) — Subbranches 2.1 & 2.2 -/

private lemma l2_exists_max_on {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty) :
    ∃ j ∈ S, ∀ k ∈ S, f k ≤ f j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj_mem, hj_max⟩ := ih hs
      rcases le_total (f a) (f j) with hle | hge
      · refine ⟨j, Finset.mem_insert_of_mem hj_mem, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact hle
        · exact hj_max k hks
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact le_rfl
        · exact le_trans (hj_max k hks) hge
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact le_rfl
      · exact absurd ⟨k, hks⟩ hs

private lemma l2_sum_filter_add_not {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ι → M) :
    (∑ x ∈ s.filter P, f x) + (∑ x ∈ s.filter (fun x => ¬ P x), f x) = ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hP : P a
    · have h1 : (insert a s).filter P = insert a (s.filter P) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hPx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hPx⟩
        · rintro (rfl | ⟨hx, hPx⟩)
          · exact ⟨Or.inl rfl, hP⟩
          · exact ⟨Or.inr hx, hPx⟩
      have h2 : (insert a s).filter (fun x => ¬ P x) = s.filter (fun x => ¬ P x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hnP⟩
          · exact absurd hP hnP
          · exact ⟨hx, hnP⟩
        · rintro ⟨hx, hnP⟩
          exact ⟨Or.inr hx, hnP⟩
      have ha' : a ∉ s.filter P := fun h => ha (Finset.mem_filter.mp h).1
      rw [h1, h2, Finset.sum_insert ha', Finset.sum_insert ha, add_assoc, ih]
    · have h1 : (insert a s).filter P = s.filter P := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hPx⟩
          · exact absurd hPx hP
          · exact ⟨hx, hPx⟩
        · rintro ⟨hx, hPx⟩
          exact ⟨Or.inr hx, hPx⟩
      have h2 : (insert a s).filter (fun x => ¬ P x) = insert a (s.filter (fun x => ¬ P x)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hnP⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hnP⟩
        · rintro (rfl | ⟨hx, hnP⟩)
          · exact ⟨Or.inl rfl, hP⟩
          · exact ⟨Or.inr hx, hnP⟩
      have ha' : a ∉ s.filter (fun x => ¬ P x) := fun h => ha (Finset.mem_filter.mp h).1
      rw [h1, h2, Finset.sum_insert ha', Finset.sum_insert ha, add_left_comm, ih]

private lemma l2_parallel_axis_finset {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w : ι → ℂ) (z : ℂ) :
    let μ : ℂ := (∑ k ∈ S, w k) / (S.card : ℂ)
    (∑ k ∈ S, ‖w k - z‖ ^ 2) / (S.card : ℝ) =
      (∑ k ∈ S, ‖w k - μ‖ ^ 2) / (S.card : ℝ) + ‖μ - z‖ ^ 2 := by
  dsimp only
  set μ : ℂ := (∑ k ∈ S, w k) / (S.card : ℂ)
  set δ : ℂ := μ - z
  have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hc_ne_r : (S.card : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hc_ne_c : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hS))
  have hsum_zero : ∑ k ∈ S, (w k - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul : (S.card : ℂ) * μ = ∑ k ∈ S, w k := by dsimp only [μ]; field_simp [hc_ne_c]
    rw [hmul, sub_self]
  have hterm : ∀ k ∈ S,
      ‖w k - z‖ ^ 2 = ‖w k - μ‖ ^ 2 + 2 * (starRingEnd ℂ δ * (w k - μ)).re + ‖δ‖ ^ 2 := by
    intro k _
    have hsplit : w k - z = (w k - μ) + δ := by dsimp only [δ]; ring
    rw [hsplit]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∑ k ∈ S, (starRingEnd ℂ δ * (w k - μ)).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hsum_zero, mul_zero, Complex.zero_re]
  have hsum : ∑ k ∈ S, ‖w k - z‖ ^ 2 =
      (∑ k ∈ S, ‖w k - μ‖ ^ 2) + (S.card : ℝ) * ‖δ‖ ^ 2 := by
    calc ∑ k ∈ S, ‖w k - z‖ ^ 2
        = ∑ k ∈ S, (‖w k - μ‖ ^ 2 + 2 * (starRingEnd ℂ δ * (w k - μ)).re + ‖δ‖ ^ 2) :=
          Finset.sum_congr rfl hterm
      _ = (∑ k ∈ S, ‖w k - μ‖ ^ 2) + 2 * (∑ k ∈ S, (starRingEnd ℂ δ * (w k - μ)).re) +
          (S.card : ℝ) * ‖δ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ = (∑ k ∈ S, ‖w k - μ‖ ^ 2) + (S.card : ℝ) * ‖δ‖ ^ 2 := by rw [hcross]; ring
  rw [hsum]
  field_simp [hc_ne_r]
  all_goals ring

/-- **Wave-10 Lock 2 — Subbranch 2.1** (`(1 / z_*).re < 88 / 100`, `1 ≤ M ≤ 105 / 100`):
    Given the rescaled vector `v k = w̃ k / c` centered on the `S`-modulus maximizer `j_*`
    with `M = ‖c‖ ≤ 105 / 100`, unconditionally yields `1 < ‖(n : ℂ) * dualSmaleQuotient n v j_*‖`. -/
set_option maxHeartbeats 1600000 in
theorem lock2_branch2_sub1_unconditional_w {n : ℕ} (v : Fin (n - 1) → ℂ) (j_star : Fin (n - 1))
    {R M V : ℝ}
    (hvj : v j_star = 1)
    (hR_ge : 1 ≤ R)
    (hM_ge : 1 ≤ M) (hM_le : M ≤ 105 / 100)
    (hV_nn : 0 ≤ V) (hV_le : V ≤ 55 / 100)
    (hv_le : ∀ k : Fin (n - 1), ‖v k‖ ≤ R / M)
    (hmean_norm : ‖meanW (n - 1) v‖ = 1 / M)
    (hmean_re : (83 / 100 : ℝ) / M ^ 2 ≤ (meanW (n - 1) v).re)
    (hvar_eq : varAbs (n - 1) v = V / M ^ 2)
    (hV_miracle : V ≤ ((R + 1) ^ 2 / (34 / 100 : ℝ)) * (M ^ 2 - 1))
    (hM2_gap : 1 / (52 * ((n - 1 : ℕ) : ℝ)) ≤ M ^ 2 - 1)
    (hn : 140 * R ^ 4 + 60001 ≤ (n : ℝ)) :
    1 < ‖(n : ℂ) * dualSmaleQuotient n v j_star‖ := by
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hn_gt : (60001 : ℝ) < (n : ℝ) := by
    have : 0 < 140 * R ^ 4 := by positivity
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge_60001 : 60001 ≤ n := by
    by_contra hlt
    have hcast : (n : ℝ) < 60001 := by exact_mod_cast (not_le.mp hlt)
    linarith
  have hn2 : 2 ≤ n := by omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_cast : m = (n : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
  have hm_ge_full : 140 * R ^ 4 + 60000 ≤ m := by linarith
  have hm_ge_R4 : 140 * R ^ 4 ≤ m := by linarith
  have hm_ge_60000 : (60000 : ℝ) ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hn_le_2m : (n : ℝ) ≤ 2 * m := by linarith
  have hm_div_R2 : 5796 ≤ m / R ^ 2 := l2_m_div_R2_ge_5796 hR_ge hm_ge_full
  have hm_div_R : 12000 ≤ m / R := l2_m_div_R_ge_12000 hR_ge hm_ge_full
  set u : ℂ := meanW (n - 1) v
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hmean_norm]; positivity)
  -- Gap `1 - 1 / M ^ 2 ≥ 1 / (58 * m)`
  have hgap_ge : 1 / (58 * m) ≤ 1 - 1 / M ^ 2 := by
    have heq : 1 - 1 / M ^ 2 = (M ^ 2 - 1) / M ^ 2 := by field_simp [ne_of_gt hM2_pos]
    rw [heq]
    have hM2_le : M ^ 2 ≤ (105 / 100 : ℝ) ^ 2 := by nlinarith
    have h1 : (1 / (52 * m)) / (105 / 100 : ℝ) ^ 2 ≤ (M ^ 2 - 1) / M ^ 2 :=
      l2_div_le_div (by positivity) hM2_gap hM2_pos hM2_le
    have h2 : 1 / (58 * m) ≤ (1 / (52 * m)) / (105 / 100 : ℝ) ^ 2 := by
      rw [show (1 / (52 * m)) / (105 / 100 : ℝ) ^ 2 = 1 / (52 * (105 / 100 : ℝ) ^ 2 * m) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hm_pos]
    linarith
  have hgap_pos : 0 < 1 - 1 / M ^ 2 := lt_of_lt_of_le (by positivity) hgap_ge
  have hM2_ge_one : 1 ≤ M ^ 2 := by nlinarith
  have hM2_le : M ^ 2 ≤ (105 / 100 : ℝ) ^ 2 := by nlinarith
  have hure_ge : (8300 / 11025 : ℝ) ≤ u.re := by
    have h1 : (83 / 100 : ℝ) / (105 / 100 : ℝ) ^ 2 ≤ (83 / 100 : ℝ) / M ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) hM2_pos hM2_le
    have h2 : (83 / 100 : ℝ) / (105 / 100 : ℝ) ^ 2 = 8300 / 11025 := by norm_num
    linarith
  have hvar_le_55 : varAbs (n - 1) v ≤ 55 / 100 := by
    rw [hvar_eq]
    calc V / M ^ 2 ≤ V / 1 := div_le_div_of_nonneg_left hV_nn zero_lt_one hM2_ge_one
      _ = V := div_one V
      _ ≤ 55 / 100 := hV_le
  -- Apply `norm_nQ_ge_of_split` with `t₀ = 1/(12*R)`, `ρ = 1/12`, `a = 70/100`, `B = 2/11`, `c_amgm = 99/1000`
  set t₀ : ℝ := 1 / (12 * R)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_le12 : t₀ ≤ 1 / 12 := by
    dsimp only [t₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexpB : Real.exp (2 / 11 : ℝ) ≤ 6 / 5 := exp_two_elevenths_le_six_fifths.1
  have hC₀_le : (1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ) ≤ 60 / 100 := by linarith
  have hβ_ge : (66 / 100 : ℝ) ≤
      (70 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
        (1 - (1 / 12 : ℝ)) ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v ≤
        (60 / 100 : ℝ) * (55 / 100 : ℝ) :=
      mul_le_mul hC₀_le hvar_le_55 (varAbs_nonneg _ _) (by norm_num)
    have h2 : ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ ≤
        (60 / 100 : ℝ) * (55 / 100 : ℝ) * (1 / 12 : ℝ) :=
      mul_le_mul h1 ht₀_le12 (le_of_lt ht₀_pos) (by norm_num)
    have h3 := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ (1 - (1 / 12 : ℝ)) ^ 2)
    linarith only [h3, l2_const_22_beta]
  have hhead : ∀ t ∈ Set.Icc (0 : ℝ) t₀,
      1 - (1 / 12 : ℝ) ≤ ‖1 - (t : ℂ) * u‖ ∧
      ‖1 - (t : ℂ) * u‖ ≤ Real.exp (-(70 / 100 : ℝ) * t) ∧
      ∀ k : Fin (n - 1),
        ‖-((t : ℂ) * (v k - u)) / (1 - (t : ℂ) * u)‖ ≤ 2 / 11 := by
    intro t ht
    have hu_le1 : ‖u‖ ≤ 1 := by rw [hmean_norm, div_le_iff₀ hM_pos]; linarith only [hM_ge]
    have hlow : 1 - (1 / 12 : ℝ) ≤ ‖1 - (t : ℂ) * u‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (t : ℂ) * u‖ + ‖(t : ℂ) * u‖ := by
        calc ‖(1 : ℂ)‖ = ‖(1 - (t : ℂ) * u) + (t : ℂ) * u‖ := by ring_nf
          _ ≤ ‖1 - (t : ℂ) * u‖ + ‖(t : ℂ) * u‖ := norm_add_le _ _
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
      have ht_le : t * ‖u‖ ≤ 1 / 12 := by nlinarith only [ht.1, ht.2, ht₀_le12, hu_le1]
      linarith only [htri, ht_le]
    have hup : ‖1 - (t : ℂ) * u‖ ≤ Real.exp (-(70 / 100 : ℝ) * t) := by
      have hsq : ‖1 - (t : ℂ) * u‖ ^ 2 ≤ (Real.exp (-(70 / 100 : ℝ) * t)) ^ 2 := by
        rw [l2_norm_sq_one_sub_real_mul, ← Real.exp_nat_mul]
        have h1 : 1 - 2 * t * u.re + t ^ 2 * ‖u‖ ^ 2 ≤
            1 + ((2 : ℕ) : ℝ) * (-(70 / 100 : ℝ) * t) := by
          have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith only [hu_le1, norm_nonneg u]
          have ht2 : t ^ 2 ≤ (1 / 12 : ℝ) * t := by nlinarith only [ht.1, ht.2, ht₀_le12]
          have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
          rw [hcast]
          nlinarith only [ht.1, ht2, hu2, hure_ge, sq_nonneg t]
        exact le_trans h1
          (by linarith only [Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-(70 / 100 : ℝ) * t))])
      exact le_of_sq_le_sq hsq (le_of_lt (Real.exp_pos _))
    refine ⟨hlow, hup, ?_⟩
    intro k
    rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hdiff : ‖v k - u‖ ≤ 2 * R := by
      have h1 : ‖v k - u‖ ≤ ‖v k‖ + ‖u‖ := norm_sub_le _ _
      have h2 : R / M ≤ R := by rw [div_le_iff₀ hM_pos]; nlinarith only [hM_ge, hR_pos]
      linarith only [h1, h2, hv_le k, hu_le1, hR_ge]
    rw [div_le_iff₀ (by linarith only [hlow])]
    have ht_R : t * (2 * R) ≤ 1 / 6 := by
      have h := mul_le_mul_of_nonneg_right ht.2 (by positivity : (0 : ℝ) ≤ 2 * R)
      have hr : t₀ * (2 * R) = 1 / 6 := by dsimp only [t₀]; field_simp [ne_of_gt hR_pos]; all_goals ring
      linarith only [h, hr]
    have hprod : t * ‖v k - u‖ ≤ t * (2 * R) := mul_le_mul_of_nonneg_left hdiff ht.1
    nlinarith only [hlow, hprod, ht_R]
  have htail : ∀ t ∈ Set.Icc t₀ 1,
      ‖1 - (t : ℂ) * u‖ ^ 2 + t ^ 2 * varAbs (n - 1) v ≤ 1 - (99 / 1000 : ℝ) * t ∧
      0 ≤ 1 - (99 / 1000 : ℝ) * t := by
    intro t ht
    refine ⟨?_, by linarith [ht.2]⟩
    rw [l2_norm_sq_one_sub_real_mul, hmean_norm, hvar_eq, div_pow, one_pow]
    have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2, ht₀_pos]
    have h1 : t ^ 2 * (1 / M ^ 2) + t ^ 2 * (V / M ^ 2) ≤ t * ((155 / 100 : ℝ) / M ^ 2) := by
      have ha : 1 / M ^ 2 + V / M ^ 2 ≤ (155 / 100 : ℝ) / M ^ 2 := by
        have h := div_le_div_of_nonneg_right hV_le (le_of_lt hM2_pos)
        have hid : 1 / M ^ 2 + (55 / 100 : ℝ) / M ^ 2 = (155 / 100 : ℝ) / M ^ 2 := by ring
        linarith
      have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
      have hc := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ (155 / 100 : ℝ) / M ^ 2)
      linarith
    have h2 : 2 * t * ((83 / 100 : ℝ) / M ^ 2) ≤ 2 * t * u.re :=
      mul_le_mul_of_nonneg_left hmean_re (by linarith [ht.1, ht₀_pos])
    have h3 : (99 / 1000 : ℝ) ≤ (11 / 100 : ℝ) / M ^ 2 := by
      have ha : (11 / 100 : ℝ) / (105 / 100 : ℝ) ^ 2 ≤ (11 / 100 : ℝ) / M ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) hM2_pos hM2_le
      have hb : (99 / 1000 : ℝ) ≤ (11 / 100 : ℝ) / (105 / 100 : ℝ) ^ 2 := by norm_num
      linarith
    have h4 : (99 / 1000 : ℝ) * t ≤ ((11 / 100 : ℝ) / M ^ 2) * t :=
      mul_le_mul_of_nonneg_right h3 (by linarith [ht.1, ht₀_pos])
    have hid : 1 - 2 * t * ((83 / 100 : ℝ) / M ^ 2) + t * ((155 / 100 : ℝ) / M ^ 2) =
        1 - ((11 / 100 : ℝ) / M ^ 2) * t := by ring
    linarith
  have hsplit := norm_nQ_ge_of_split hn2 v j_star hvj hu_ne
    ht₀_pos (by linarith) (by norm_num : (1 / 12 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 70 / 100) (by norm_num : (0 : ℝ) ≤ 2 / 11)
    (by norm_num : (0 : ℝ) < 99 / 1000) hhead (by linarith) htail
  dsimp only at hsplit
  rw [hmean_norm] at hsplit
  have hinv_M : (1 : ℝ) / (1 / M) = M := by field_simp [ne_of_gt hM_pos]
  -- 1. Main term `1 / (1 / M) = M ≥ 1 + (1 / 2) * (1 - 1 / M ^ 2)`
  have hmain : 1 + (1 / 2 : ℝ) * (1 - 1 / M ^ 2) ≤ 1 / (1 / M) := by
    rw [hinv_M]
    have h := l2_inv_ge_one_add_half_sub_sq (by positivity : 0 < 1 / M)
      (by rw [div_le_iff₀ hM_pos]; linarith)
    rw [hinv_M, div_pow, one_pow] at h
    exact h
  -- 2. Weierstrass term `< (1 / 4) * (1 - 1 / M ^ 2)`
  have hweier :
      (2 * ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v /
        ((1 - (1 / 12 : ℝ)) ^ 2 *
          ((70 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
            (1 - (1 / 12 : ℝ)) ^ 2) ^ 3)) * ((n : ℝ) / m ^ 2) <
      (1 / 4 : ℝ) * (1 - 1 / M ^ 2) := by
    have hV_v_le : varAbs (n - 1) v ≤ ((R + 1) ^ 2 / (34 / 100 : ℝ)) * (1 - 1 / M ^ 2) := by
      rw [hvar_eq]
      have hdiv := div_le_div_of_nonneg_right hV_miracle (le_of_lt hM2_pos)
      have hr : ((R + 1) ^ 2 / (34 / 100 : ℝ)) * (M ^ 2 - 1) / M ^ 2 =
          ((R + 1) ^ 2 / (34 / 100 : ℝ)) * (1 - 1 / M ^ 2) := by
        field_simp [ne_of_gt hM2_pos]
      linarith
    have hβ3 : (66 / 100 : ℝ) ^ 3 ≤
        ((70 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
          (1 - (1 / 12 : ℝ)) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hβ_ge 3
    have hnum : 2 * ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v ≤
        2 * (60 / 100 : ℝ) * (((R + 1) ^ 2 / (34 / 100 : ℝ)) * (1 - 1 / M ^ 2)) := by
      have h := mul_le_mul hC₀_le hV_v_le (varAbs_nonneg _ _) (by norm_num)
      linarith
    have hden_le : (1 - (1 / 12 : ℝ)) ^ 2 * (66 / 100 : ℝ) ^ 3 ≤
        (1 - (1 / 12 : ℝ)) ^ 2 *
          ((70 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
            (1 - (1 / 12 : ℝ)) ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left hβ3 (by norm_num)
    have hdiv := l2_div_le_div (mul_nonneg (by positivity) (varAbs_nonneg _ _)) hnum (by positivity) hden_le
    have hsimp :
        2 * (60 / 100 : ℝ) * (((R + 1) ^ 2 / (34 / 100 : ℝ)) * (1 - 1 / M ^ 2)) /
          ((1 - (1 / 12 : ℝ)) ^ 2 * (66 / 100 : ℝ) ^ 3) =
        (2 * (60 / 100 : ℝ) / ((1 - (1 / 12 : ℝ)) ^ 2 * (66 / 100 : ℝ) ^ 3 * (34 / 100 : ℝ))) *
          ((R + 1) ^ 2 * (1 - 1 / M ^ 2)) := by ring
    have hcoef15 :
        2 * ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v /
          ((1 - (1 / 12 : ℝ)) ^ 2 *
            ((70 / 100 : ℝ) - ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
              (1 - (1 / 12 : ℝ)) ^ 2) ^ 3) ≤
        15 * (R + 1) ^ 2 * (1 - 1 / M ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right l2_const_21_weier
        (mul_nonneg (sq_nonneg (R + 1)) (le_of_lt hgap_pos))
      have h1' : 15 * ((R + 1) ^ 2 * (1 - 1 / M ^ 2)) = 15 * (R + 1) ^ 2 * (1 - 1 / M ^ 2) := by ring
      exact le_trans hdiv (by rw [hsimp]; exact le_trans h1 (le_of_eq h1'))
    have hR1_sq : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by nlinarith only [hR_ge]
    have hR2_m : R ^ 2 / m ≤ 1 / 5796 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have h := (le_div_iff₀ (sq_pos_of_pos hR_pos)).mp hm_div_R2
      linarith only [h]
    have hnm2 : (n : ℝ) / m ^ 2 ≤ 2 / m := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
      nlinarith only [hn_le_2m, hm_pos]
    have hprod :
        15 * (R + 1) ^ 2 * (1 - 1 / M ^ 2) * ((n : ℝ) / m ^ 2) ≤
        (120 / 5796 : ℝ) * (1 - 1 / M ^ 2) := by
      have h1 : 15 * (R + 1) ^ 2 * (1 - 1 / M ^ 2) ≤ 60 * R ^ 2 * (1 - 1 / M ^ 2) := by
        nlinarith only [hR1_sq, hgap_pos]
      have h2 := mul_le_mul h1 hnm2 (by positivity) (mul_nonneg (by positivity) (le_of_lt hgap_pos))
      have h3 : 60 * R ^ 2 * (1 - 1 / M ^ 2) * (2 / m) = 120 * (R ^ 2 / m) * (1 - 1 / M ^ 2) := by ring
      have h4 : 120 * (R ^ 2 / m) * (1 - 1 / M ^ 2) ≤ 120 * (1 / 5796 : ℝ) * (1 - 1 / M ^ 2) := by
        nlinarith only [hR2_m, hgap_pos]
      linarith only [h2, h3, h4]
    have hmul := mul_le_mul_of_nonneg_right hcoef15 (by positivity : (0 : ℝ) ≤ (n : ℝ) / m ^ 2)
    have hnum_lt : (120 / 5796 : ℝ) < 1 / 4 := by norm_num
    nlinarith only [hmul, hprod, hnum_lt, hgap_pos]
  -- 3. Boundary term `< (1 / 464) / m`
  have hbdry : Real.exp (-(70 / 100 : ℝ) * t₀ * (n : ℝ)) / (1 / M) < (1 / 464 : ℝ) / m := by
    have hdivM : Real.exp (-(70 / 100 : ℝ) * t₀ * (n : ℝ)) / (1 / M) =
        Real.exp (-(70 / 100 : ℝ) * t₀ * (n : ℝ)) * M := by field_simp [ne_of_gt hM_pos]
    rw [hdivM]
    set x : ℝ := (7 / 120 : ℝ) * (m / R)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hmono : Real.exp (-(70 / 100 : ℝ) * t₀ * (n : ℝ)) ≤ Real.exp (-x) := by
      apply Real.exp_le_exp.mpr
      have hm_le_n : m ≤ (n : ℝ) := by linarith
      have h1 : (70 / 100 : ℝ) * t₀ * m ≤ (70 / 100 : ℝ) * t₀ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le_n (by positivity)
      have h2 : (70 / 100 : ℝ) * t₀ * m = x := by dsimp only [x, t₀]; ring
      linarith
    have hexp := exp_neg_le_factorial_div_pow hx_pos 4
    rw [l2_fac4] at hexp
    have h1 : Real.exp (-(70 / 100 : ℝ) * t₀ * (n : ℝ)) * M ≤ (105 / 100 : ℝ) * (24 / x ^ 4) := by
      have h := mul_le_mul (le_trans hmono hexp) hM_le (le_of_lt hM_pos) (by positivity)
      linarith
    have h2 : (105 / 100 : ℝ) * (24 / x ^ 4) =
        ((105 / 100 : ℝ) * 24 * (120 / 7 : ℝ) ^ 4 * (R ^ 4 / m) * (1 / m ^ 2)) / m := by
      dsimp only [x]
      field_simp [ne_of_gt hm_pos, ne_of_gt hR_pos]
      all_goals ring
    have hR4_m : R ^ 4 / m ≤ 1 / 140 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    have hm2_inv : 1 / m ^ 2 ≤ 1 / (60000 : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by norm_num)]
      nlinarith [hm_ge_60000]
    have h3 : (105 / 100 : ℝ) * 24 * (120 / 7 : ℝ) ^ 4 * (R ^ 4 / m) * (1 / m ^ 2) ≤
        (105 / 100 : ℝ) * 24 * (120 / 7 : ℝ) ^ 4 * (1 / 140 : ℝ) * (1 / (60000 : ℝ) ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left hR4_m (by positivity : (0 : ℝ) ≤ (105 / 100 : ℝ) * 24 * (120 / 7 : ℝ) ^ 4)
      exact mul_le_mul ha hm2_inv (by positivity) (by positivity)
    have hlt := div_lt_div_of_pos_right (lt_of_le_of_lt h3 l2_const_21_bdry) hm_pos
    linarith
  -- 4. AM-GM tail term `< (1 / 464) / m`
  have hamgm : (n : ℝ) * Real.exp (-((99 / 1000 : ℝ) * t₀ * m / 2)) < (1 / 464 : ℝ) / m := by
    set x : ℝ := (33 / 8000 : ℝ) * (m / R)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have harg : -((99 / 1000 : ℝ) * t₀ * m / 2) = -(x / 5) + -(4 * x / 5) := by
      dsimp only [x, t₀]; ring
    rw [harg, Real.exp_add]
    have hpart1 : Real.exp (-(x / 5)) ≤ 24 / (x / 5) ^ 4 := by
      have h := exp_neg_le_factorial_div_pow (by positivity : 0 < x / 5) 4
      rwa [l2_fac4] at h
    have hpart2 : Real.exp (-(4 * x / 5)) ≤ (3 / 8 : ℝ) ^ 39 := by
      have h39 : (39 : ℝ) ≤ 4 * x / 5 := by
        dsimp only [x]
        have h := mul_le_mul_of_nonneg_left hm_div_R (by norm_num : (0 : ℝ) ≤ 33 / 8000)
        linarith
      calc Real.exp (-(4 * x / 5))
          ≤ Real.exp (-((39 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
        _ ≤ (3 / 8 : ℝ) ^ 39 := exp_neg_nat_le_three_eighths_pow 39
    have hprod1 : (n : ℝ) * Real.exp (-(x / 5)) ≤
        (48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000)) / m := by
      have h1 : (n : ℝ) * Real.exp (-(x / 5)) ≤ (2 * m) * (24 / (x / 5) ^ 4) :=
        mul_le_mul hn_le_2m hpart1 (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 : (2 * m) * (24 / (x / 5) ^ 4) =
          (48 * (40000 / 33 : ℝ) ^ 4 * (R ^ 4 / m) * (1 / m)) / m := by
        dsimp only [x]
        field_simp [ne_of_gt hm_pos, ne_of_gt hR_pos]
        all_goals ring
      have hR4_m : R ^ 4 / m ≤ 1 / 140 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      have hm_inv : 1 / m ≤ 1 / 60000 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      have h3 : 48 * (40000 / 33 : ℝ) ^ 4 * (R ^ 4 / m) * (1 / m) ≤
          48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000) := by
        have ha := mul_le_mul_of_nonneg_left hR4_m (by positivity : (0 : ℝ) ≤ 48 * (40000 / 33 : ℝ) ^ 4)
        have hb := mul_le_mul ha hm_inv (by positivity) (by positivity)
        have hr : 48 * (40000 / 33 : ℝ) ^ 4 * (1 / 140 : ℝ) * (1 / 60000 : ℝ) =
            48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000) := by ring
        linarith
      have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hm_pos)
      linarith
    have hprod2 : (n : ℝ) * (Real.exp (-(x / 5)) * Real.exp (-(4 * x / 5))) ≤
        ((48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000)) * (3 / 8 : ℝ) ^ 39) / m := by
      have h := mul_le_mul hprod1 hpart2 (le_of_lt (Real.exp_pos _)) (by positivity)
      have hl : (n : ℝ) * Real.exp (-(x / 5)) * Real.exp (-(4 * x / 5)) =
          (n : ℝ) * (Real.exp (-(x / 5)) * Real.exp (-(4 * x / 5))) := by ring
      have hr : (48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000)) / m * (3 / 8 : ℝ) ^ 39 =
          ((48 * (40000 / 33 : ℝ) ^ 4 / (140 * 60000)) * (3 / 8 : ℝ) ^ 39) / m := by ring
      linarith
    have hlt := div_lt_div_of_pos_right l2_const_21_amgm hm_pos
    linarith
  have hsum_tail :
      Real.exp (-(70 / 100 : ℝ) * t₀ * (n : ℝ)) / (1 / M) +
        (n : ℝ) * Real.exp (-((99 / 1000 : ℝ) * t₀ * m / 2)) <
      (1 / 4 : ℝ) * (1 - 1 / M ^ 2) := by
    have h1 : (1 / 464 : ℝ) / m + (1 / 464 : ℝ) / m = (1 / 4 : ℝ) * (1 / (58 * m)) := by ring
    linarith
  linarith

/-- **Wave-10 Lock 2 — Subbranch 2.2** (`(1 / z_*).re < 88 / 100`, `105 / 100 < M ≤ R`):
    Given the rescaled vector `v k = w̃ k / c` centered on the `S`-modulus maximizer `j_*`
    with `105 / 100 < M = ‖c‖ ≤ R`, unconditionally yields `1 < ‖(n : ℂ) * dualSmaleQuotient n v j_*‖`. -/
set_option maxHeartbeats 1600000 in
theorem lock2_branch2_sub2_unconditional_w {n : ℕ} (v : Fin (n - 1) → ℂ) (j_star : Fin (n - 1))
    {R M V : ℝ}
    (hvj : v j_star = 1)
    (hM_gt : 105 / 100 < M) (hM_le_R : M ≤ R)
    (hV_nn : 0 ≤ V) (hV_le : V ≤ 55 / 100)
    (hv_le : ∀ k : Fin (n - 1), ‖v k‖ ≤ R / M)
    (hmean_norm : ‖meanW (n - 1) v‖ = 1 / M)
    (hmean_re : (83 / 100 : ℝ) / M ^ 2 ≤ (meanW (n - 1) v).re)
    (hvar_eq : varAbs (n - 1) v = V / M ^ 2)
    (hn : 140 * R ^ 4 + 60001 ≤ (n : ℝ)) :
    1 < ‖(n : ℂ) * dualSmaleQuotient n v j_star‖ := by
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hM4_pos : 0 < M ^ 4 := pow_pos hM_pos 4
  have hR_ge_one : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  have hMR_pos : 0 < M * R := mul_pos hM_pos hR_pos
  have hn_gt : (60001 : ℝ) < (n : ℝ) := by
    have : 0 < 140 * R ^ 4 := by positivity
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge_60001 : 60001 ≤ n := by
    by_contra hlt
    have hcast : (n : ℝ) < 60001 := by exact_mod_cast (not_le.mp hlt)
    linarith
  have hn2 : 2 ≤ n := by omega
  set m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_cast : m = (n : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ n)
  have hm_ge_full : 140 * R ^ 4 + 60000 ≤ m := by linarith
  have hm_ge_R4 : 140 * R ^ 4 ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have hn_le_2m : (n : ℝ) ≤ 2 * m := by linarith
  have hm_div_R2 : 5796 ≤ m / R ^ 2 := l2_m_div_R2_ge_5796 hR_ge_one hm_ge_full
  set u : ℂ := meanW (n - 1) v
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hmean_norm]; positivity)
  have hvar_le : varAbs (n - 1) v ≤ (55 / 100 : ℝ) / M ^ 2 := by
    rw [hvar_eq]; exact div_le_div_of_nonneg_right hV_le (le_of_lt hM2_pos)
  -- Apply `norm_nQ_ge_of_split` with `t₀ = M/(12*R)`, `ρ = 1/12`, `a = (78/100)/M^2`, `B = 2/11`, `c_amgm = (11/100)/M^2`
  set t₀ : ℝ := M / (12 * R)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_le12 : t₀ ≤ 1 / 12 := by
    dsimp only [t₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexpB : Real.exp (2 / 11 : ℝ) ≤ 6 / 5 := exp_two_elevenths_le_six_fifths.1
  have hC₀_le : (1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ) ≤ 60 / 100 := by linarith
  have hβ_ge : (74 / 100 : ℝ) / M ^ 2 ≤
      (78 / 100 : ℝ) / M ^ 2 -
        ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
          (1 - (1 / 12 : ℝ)) ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v ≤
        (60 / 100 : ℝ) * ((55 / 100 : ℝ) / M ^ 2) :=
      mul_le_mul hC₀_le hvar_le (varAbs_nonneg _ _) (by norm_num)
    have h2 : ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ ≤
        (60 / 100 : ℝ) * ((55 / 100 : ℝ) / M ^ 2) * (1 / 12 : ℝ) :=
      mul_le_mul h1 ht₀_le12 (le_of_lt ht₀_pos) (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ (1 - (1 / 12 : ℝ)) ^ 2)
    have h4 : (60 / 100 : ℝ) * ((55 / 100 : ℝ) / M ^ 2) * (1 / 12 : ℝ) / (1 - (1 / 12 : ℝ)) ^ 2 ≤
        (4 / 100 : ℝ) / M ^ 2 := by
      have ha := div_le_div_of_nonneg_right l2_const_22_beta (le_of_lt hM2_pos)
      have hl : (60 / 100 : ℝ) * ((55 / 100 : ℝ) / M ^ 2) * (1 / 12 : ℝ) / (1 - (1 / 12 : ℝ)) ^ 2 =
          ((60 / 100 : ℝ) * (55 / 100 : ℝ) * (1 / 12 : ℝ) / (1 - (1 / 12 : ℝ)) ^ 2) / M ^ 2 := by ring
      linarith
    have hsub : (78 / 100 : ℝ) / M ^ 2 - (4 / 100 : ℝ) / M ^ 2 = (74 / 100 : ℝ) / M ^ 2 := by ring
    linarith
  have hhead : ∀ t ∈ Set.Icc (0 : ℝ) t₀,
      1 - (1 / 12 : ℝ) ≤ ‖1 - (t : ℂ) * u‖ ∧
      ‖1 - (t : ℂ) * u‖ ≤ Real.exp (-((78 / 100 : ℝ) / M ^ 2) * t) ∧
      ∀ k : Fin (n - 1),
        ‖-((t : ℂ) * (v k - u)) / (1 - (t : ℂ) * u)‖ ≤ 2 / 11 := by
    intro t ht
    have hlow : 1 - (1 / 12 : ℝ) ≤ ‖1 - (t : ℂ) * u‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - (t : ℂ) * u‖ + ‖(t : ℂ) * u‖ := by
        calc ‖(1 : ℂ)‖ = ‖(1 - (t : ℂ) * u) + (t : ℂ) * u‖ := by ring_nf
          _ ≤ ‖1 - (t : ℂ) * u‖ + ‖(t : ℂ) * u‖ := norm_add_le _ _
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hmean_norm] at htri
      have ht_le : t * (1 / M) ≤ 1 / 12 := by
        have h1 : t * (1 / M) ≤ t₀ * (1 / M) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
        have h2 : t₀ * (1 / M) = 1 / (12 * R) := by dsimp only [t₀]; field_simp [ne_of_gt hM_pos]
        have h3 : 1 / (12 * R) ≤ 1 / 12 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      linarith
    have hup : ‖1 - (t : ℂ) * u‖ ≤ Real.exp (-((78 / 100 : ℝ) / M ^ 2) * t) := by
      have hsq : ‖1 - (t : ℂ) * u‖ ^ 2 ≤ (Real.exp (-((78 / 100 : ℝ) / M ^ 2) * t)) ^ 2 := by
        rw [l2_norm_sq_one_sub_real_mul, hmean_norm, div_pow, one_pow, ← Real.exp_nat_mul]
        have h1 : 1 - 2 * t * u.re + t ^ 2 * (1 / M ^ 2) ≤
            1 + ((2 : ℕ) : ℝ) * (-((78 / 100 : ℝ) / M ^ 2) * t) := by
          have ht2 : t ^ 2 ≤ (1 / 12 : ℝ) * t := by nlinarith [ht.1, ht.2, ht₀_le12]
          have h2 : t ^ 2 * (1 / M ^ 2) ≤ (1 / 12 : ℝ) * t * (1 / M ^ 2) :=
            mul_le_mul_of_nonneg_right ht2 (by positivity)
          have h3 : 2 * t * ((83 / 100 : ℝ) / M ^ 2) ≤ 2 * t * u.re :=
            mul_le_mul_of_nonneg_left hmean_re (by linarith [ht.1])
          have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
          rw [hcast]
          have hcoef : (1 / 12 : ℝ) - 2 * (83 / 100 : ℝ) ≤ 2 * (-(78 / 100 : ℝ)) := by norm_num
          have h4 : ((1 / 12 : ℝ) - 2 * (83 / 100 : ℝ)) * (t / M ^ 2) ≤
              (2 * (-(78 / 100 : ℝ))) * (t / M ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (div_nonneg ht.1 (le_of_lt hM2_pos))
          have hl : 1 - 2 * t * ((83 / 100 : ℝ) / M ^ 2) + (1 / 12 : ℝ) * t * (1 / M ^ 2) =
              1 + ((1 / 12 : ℝ) - 2 * (83 / 100 : ℝ)) * (t / M ^ 2) := by ring
          have hr : 1 + 2 * (-((78 / 100 : ℝ) / M ^ 2) * t) =
              1 + (2 * (-(78 / 100 : ℝ))) * (t / M ^ 2) := by ring
          linarith
        exact le_trans h1
          (by linarith [Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-((78 / 100 : ℝ) / M ^ 2) * t))])
      exact le_of_sq_le_sq hsq (le_of_lt (Real.exp_pos _))
    refine ⟨hlow, hup, ?_⟩
    intro k
    rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hdiff : ‖v k - u‖ ≤ 2 * R / M := by
      have h1 : ‖v k - u‖ ≤ ‖v k‖ + ‖u‖ := norm_sub_le _ _
      have h2 : 1 / M ≤ R / M := div_le_div_of_nonneg_right hR_ge_one (le_of_lt hM_pos)
      have h3 : R / M + R / M = 2 * R / M := by ring
      linarith [hv_le k, hmean_norm]
    rw [div_le_iff₀ (by linarith)]
    have ht_fac : t * (2 * R / M) ≤ 1 / 6 := by
      have h := mul_le_mul_of_nonneg_right ht.2 (by positivity : (0 : ℝ) ≤ 2 * R / M)
      have hr : t₀ * (2 * R / M) = 1 / 6 := by
        dsimp only [t₀]; field_simp [ne_of_gt hR_pos, ne_of_gt hM_pos]; all_goals ring
      linarith
    have hprod : t * ‖v k - u‖ ≤ t * (2 * R / M) := mul_le_mul_of_nonneg_left hdiff ht.1
    nlinarith [hlow]
  have htail : ∀ t ∈ Set.Icc t₀ 1,
      ‖1 - (t : ℂ) * u‖ ^ 2 + t ^ 2 * varAbs (n - 1) v ≤ 1 - ((11 / 100 : ℝ) / M ^ 2) * t ∧
      0 ≤ 1 - ((11 / 100 : ℝ) / M ^ 2) * t := by
    intro t ht
    constructor
    · rw [l2_norm_sq_one_sub_real_mul, hmean_norm, hvar_eq, div_pow, one_pow]
      have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2, ht₀_pos]
      have h1 : t ^ 2 * (1 / M ^ 2) + t ^ 2 * (V / M ^ 2) ≤ t * ((155 / 100 : ℝ) / M ^ 2) := by
        have ha : 1 / M ^ 2 + V / M ^ 2 ≤ (155 / 100 : ℝ) / M ^ 2 := by
          have h := div_le_div_of_nonneg_right hV_le (le_of_lt hM2_pos)
          have hid : 1 / M ^ 2 + (55 / 100 : ℝ) / M ^ 2 = (155 / 100 : ℝ) / M ^ 2 := by ring
          linarith
        have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
        have hc := mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ (155 / 100 : ℝ) / M ^ 2)
        linarith
      have h2 : 2 * t * ((83 / 100 : ℝ) / M ^ 2) ≤ 2 * t * u.re :=
        mul_le_mul_of_nonneg_left hmean_re (by linarith [ht.1, ht₀_pos])
      have hid : 1 - 2 * t * ((83 / 100 : ℝ) / M ^ 2) + t * ((155 / 100 : ℝ) / M ^ 2) =
          1 - ((11 / 100 : ℝ) / M ^ 2) * t := by ring
      linarith
    · have hM2_ge : 1 ≤ M ^ 2 := l2_one_le_pow hM_ge_one 2
      have h1 : ((11 / 100 : ℝ) / M ^ 2) * t ≤ (11 / 100 : ℝ) * 1 := by
        have ha : (11 / 100 : ℝ) / M ^ 2 ≤ 11 / 100 := by
          rw [div_le_iff₀ hM2_pos]; linarith
        exact mul_le_mul ha ht.2 (by linarith [ht.1, ht₀_pos]) (by norm_num)
      linarith
  have hsplit := norm_nQ_ge_of_split hn2 v j_star hvj hu_ne
    ht₀_pos (by linarith) (by norm_num : (1 / 12 : ℝ) < 1)
    (by positivity : 0 < (78 / 100 : ℝ) / M ^ 2) (by norm_num : (0 : ℝ) ≤ 2 / 11)
    (by positivity : 0 < (11 / 100 : ℝ) / M ^ 2) hhead
    (lt_of_lt_of_le (by positivity) hβ_ge) htail
  dsimp only at hsplit
  rw [hmean_norm] at hsplit
  have hinv_M : (1 : ℝ) / (1 / M) = M := by field_simp [ne_of_gt hM_pos]
  -- 1. Main term `1 / (1 / M) = M > 105 / 100`
  have hmain : 105 / 100 < 1 / (1 / M) := by rw [hinv_M]; exact hM_gt
  -- 2. Weierstrass term `≤ 2 / 100`
  have hweier :
      (2 * ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v /
        ((1 - (1 / 12 : ℝ)) ^ 2 *
          ((78 / 100 : ℝ) / M ^ 2 -
            ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
              (1 - (1 / 12 : ℝ)) ^ 2) ^ 3)) * ((n : ℝ) / m ^ 2) ≤ 2 / 100 := by
    have hβ3 : ((74 / 100 : ℝ) / M ^ 2) ^ 3 ≤
        ((78 / 100 : ℝ) / M ^ 2 -
          ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
            (1 - (1 / 12 : ℝ)) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hβ_ge 3
    have hnum : 2 * ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v ≤
        2 * (60 / 100 : ℝ) * ((55 / 100 : ℝ) / M ^ 2) := by
      have h := mul_le_mul hC₀_le hvar_le (varAbs_nonneg _ _) (by norm_num)
      linarith
    have hden_le : (1 - (1 / 12 : ℝ)) ^ 2 * ((74 / 100 : ℝ) / M ^ 2) ^ 3 ≤
        (1 - (1 / 12 : ℝ)) ^ 2 *
          ((78 / 100 : ℝ) / M ^ 2 -
            ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
              (1 - (1 / 12 : ℝ)) ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left hβ3 (by norm_num)
    have hdiv := l2_div_le_div (mul_nonneg (by positivity) (varAbs_nonneg _ _)) hnum (by positivity) hden_le
    have hsimp :
        2 * (60 / 100 : ℝ) * ((55 / 100 : ℝ) / M ^ 2) /
          ((1 - (1 / 12 : ℝ)) ^ 2 * ((74 / 100 : ℝ) / M ^ 2) ^ 3) =
        (2 * (60 / 100 : ℝ) * (55 / 100 : ℝ) / ((1 - (1 / 12 : ℝ)) ^ 2 * (74 / 100 : ℝ) ^ 3)) * M ^ 4 := by
      field_simp [ne_of_gt hM_pos]; all_goals ring
    have hM4_le_R4 : M ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (le_of_lt hM_pos) hM_le_R 4
    have hcoef_le :
        2 * ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v /
          ((1 - (1 / 12 : ℝ)) ^ 2 *
            ((78 / 100 : ℝ) / M ^ 2 -
              ((1 / 2 : ℝ) * Real.exp (2 / 11 : ℝ)) * varAbs (n - 1) v * t₀ /
                (1 - (1 / 12 : ℝ)) ^ 2) ^ 3) ≤ 2 * R ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right l2_const_22_weier (le_of_lt hM4_pos)
      have h2 : 2 * M ^ 4 ≤ 2 * R ^ 4 := by linarith only [hM4_le_R4]
      exact le_trans hdiv (by rw [hsimp]; exact le_trans h1 h2)
    have hmul := mul_le_mul_of_nonneg_right hcoef_le (by positivity : (0 : ℝ) ≤ (n : ℝ) / m ^ 2)
    have hvc := lock2_wave10_vcut_margins.2.2.2 R (n : ℝ) hR_ge_one (by linarith only [hm_ge_full, hm_cast])
    rw [← hm_cast] at hvc
    have heq : 2 * R ^ 4 * ((n : ℝ) / m ^ 2) = 2 * R ^ 4 * (n : ℝ) / m ^ 2 := by ring
    linarith only [hmul, hvc, heq]
  -- 3. Boundary term `< 1 / 200`
  have hbdry :
      Real.exp (-((78 / 100 : ℝ) / M ^ 2) * t₀ * (n : ℝ)) / (1 / M) < 1 / 200 := by
    have hdivM : Real.exp (-((78 / 100 : ℝ) / M ^ 2) * t₀ * (n : ℝ)) / (1 / M) =
        Real.exp (-((78 / 100 : ℝ) / M ^ 2) * t₀ * (n : ℝ)) * M := by
      field_simp [ne_of_gt hM_pos]
    rw [hdivM]
    set x : ℝ := (13 / 200 : ℝ) * ((n : ℝ) / (M * R))
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have harg : -((78 / 100 : ℝ) / M ^ 2) * t₀ * (n : ℝ) = -x := by
      dsimp only [x, t₀]; field_simp [ne_of_gt hM_pos, ne_of_gt hR_pos]; all_goals ring
    rw [harg]
    have hexp := exp_neg_le_factorial_div_pow hx_pos 2
    rw [l2_fac2] at hexp
    have hMR_le : M * R ≤ R ^ 2 := by nlinarith [hM_le_R, hR_pos]
    have hn_div_MR_1 : 140 * M ^ 2 ≤ (n : ℝ) / (M * R) := by
      rw [le_div_iff₀ hMR_pos]
      have h1 : M ^ 2 * (M * R) ≤ R ^ 4 := by
        have hM2_le : M ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (le_of_lt hM_pos) hM_le_R 2
        nlinarith [hM2_le, hMR_le, hR2_pos]
      nlinarith [hm_ge_R4, hm_cast]
    have hn_div_MR_2 : 5796 ≤ (n : ℝ) / (M * R) := by
      have hm_le_n : m ≤ (n : ℝ) := by linarith
      have h1 : m / R ^ 2 ≤ (n : ℝ) / (M * R) :=
        l2_div_le_div (by linarith) hm_le_n hMR_pos hMR_le
      linarith
    have hx2_ge : ((13 / 200 : ℝ) ^ 2 * 140 * 5796) * M ^ 2 ≤ x ^ 2 := by
      dsimp only [x]
      have ha : (13 / 200 : ℝ) * (140 * M ^ 2) ≤ (13 / 200 : ℝ) * ((n : ℝ) / (M * R)) :=
        mul_le_mul_of_nonneg_left hn_div_MR_1 (by norm_num)
      have hb : (13 / 200 : ℝ) * 5796 ≤ (13 / 200 : ℝ) * ((n : ℝ) / (M * R)) :=
        mul_le_mul_of_nonneg_left hn_div_MR_2 (by norm_num)
      have hprod := mul_le_mul ha hb (by positivity) (by positivity)
      have hl : (13 / 200 : ℝ) * (140 * M ^ 2) * ((13 / 200 : ℝ) * 5796) =
          ((13 / 200 : ℝ) ^ 2 * 140 * 5796) * M ^ 2 := by ring
      linarith [sq ((13 / 200 : ℝ) * ((n : ℝ) / (M * R)))]
    have h1 : Real.exp (-x) * M ≤ 2 * M / x ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hexp (le_of_lt hM_pos)
      have hr : 2 / x ^ 2 * M = 2 * M / x ^ 2 := by ring
      linarith
    have h2 : 2 * M / x ^ 2 ≤ 2 / ((13 / 200 : ℝ) ^ 2 * 140 * 5796) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hx_pos) (by norm_num)]
      have hM_le_M2 : M ≤ M ^ 2 := by nlinarith [hM_ge_one]
      nlinarith [hx2_ge, hM_le_M2]
    linarith [l2_const_22_bdry]
  -- 4. AM-GM tail term `< 1 / 200`
  have hamgm : (n : ℝ) * Real.exp (-(((11 / 100 : ℝ) / M ^ 2) * t₀ * m / 2)) < 1 / 200 := by
    set x : ℝ := (11 / 2400 : ℝ) * (m / (M * R))
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have harg : -(((11 / 100 : ℝ) / M ^ 2) * t₀ * m / 2) = -(x / 6) + -(5 * x / 6) := by
      dsimp only [x, t₀]; field_simp [ne_of_gt hM_pos, ne_of_gt hR_pos]; all_goals ring
    rw [harg, Real.exp_add]
    have hMR_le : M * R ≤ R ^ 2 := by nlinarith [hM_le_R, hR_pos]
    have hm_div_MR : m / R ^ 2 ≤ m / (M * R) :=
      div_le_div_of_nonneg_left (le_of_lt hm_pos) hMR_pos hMR_le
    have hpart1 : Real.exp (-(x / 6)) ≤ 2 / (x / 6) ^ 2 := by
      have h := exp_neg_le_factorial_div_pow (by positivity : 0 < x / 6) 2
      rwa [l2_fac2] at h
    have hpart2 : Real.exp (-(5 * x / 6)) ≤ (3 / 8 : ℝ) ^ 21 := by
      have h21 : (21 : ℝ) ≤ 5 * x / 6 := by
        dsimp only [x]
        have h1 : 5796 ≤ m / (M * R) := le_trans hm_div_R2 hm_div_MR
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 11 / 2400)
        linarith
      calc Real.exp (-(5 * x / 6))
          ≤ Real.exp (-((21 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
        _ ≤ (3 / 8 : ℝ) ^ 21 := exp_neg_nat_le_three_eighths_pow 21
    have hprod1 : (n : ℝ) * Real.exp (-(x / 6)) ≤ 4 * (14400 / 11 : ℝ) ^ 2 / 140 := by
      have h1 : (n : ℝ) * Real.exp (-(x / 6)) ≤ (2 * m) * (2 / (x / 6) ^ 2) :=
        mul_le_mul hn_le_2m hpart1 (le_of_lt (Real.exp_pos _)) (by positivity)
      have h2 : (2 * m) * (2 / (x / 6) ^ 2) = 4 * (14400 / 11 : ℝ) ^ 2 * ((M * R) ^ 2 / m) := by
        dsimp only [x]
        field_simp [ne_of_gt hm_pos, ne_of_gt hMR_pos]
        all_goals ring
      have h3 : (M * R) ^ 2 / m ≤ 1 / 140 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]
        have hsq : (M * R) ^ 2 ≤ R ^ 4 := by
          calc (M * R) ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ (le_of_lt hMR_pos) hMR_le 2
            _ = R ^ 4 := by ring
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * (14400 / 11 : ℝ) ^ 2)
      linarith
    have hprod2 : (n : ℝ) * (Real.exp (-(x / 6)) * Real.exp (-(5 * x / 6))) ≤
        (4 * (14400 / 11 : ℝ) ^ 2 / 140) * (3 / 8 : ℝ) ^ 21 := by
      have h := mul_le_mul hprod1 hpart2 (le_of_lt (Real.exp_pos _)) (by positivity)
      have hl : (n : ℝ) * Real.exp (-(x / 6)) * Real.exp (-(5 * x / 6)) =
          (n : ℝ) * (Real.exp (-(x / 6)) * Real.exp (-(5 * x / 6))) := by ring
      linarith
    exact lt_of_le_of_lt hprod2 l2_const_22_amgm
  linarith only [hsplit, hmain, hweier, hbdry, hamgm]

/-! ### Part 5: Unconditional Wave-10 Lock 2 & Zero-Lock-2-Hypothesis Main Theorem 1 -/

/-- **Unconditional Wave-10 Lock 2 (Vector Form)** (`V_cut = 55 / 100`, `N_L2 = 140 * R ^ 4 + 60001`):
    For any non-extremal unit-disk inverse-critical-point vector `w : Fin (n - 1) → ℂ`
    attaining norm `1`, with non-zero mean `z_* := meanW (n - 1) w`, `R := 1 / ‖z_*‖`,
    `R ^ 2 * varAbs (n - 1) w ≤ 55 / 100`, and `140 * R ^ 4 + 60001 ≤ n`,
      `∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖`. -/
set_option maxHeartbeats 1600000 in
theorem lock2_wave10_unconditional_w {n : ℕ} (w : Fin (n - 1) → ℂ)
    (hw_le : ∀ k : Fin (n - 1), ‖w k‖ ≤ 1)
    (hw_att : ∃ k₀ : Fin (n - 1), ‖w k₀‖ = 1)
    (hnonext : 0 < varAbs (n - 1) w)
    (hmean_ne : meanW (n - 1) w ≠ 0)
    (hvar : (1 / ‖meanW (n - 1) w‖) ^ 2 * varAbs (n - 1) w ≤ 55 / 100)
    (hn : 140 * (1 / ‖meanW (n - 1) w‖) ^ 4 + 60001 ≤ (n : ℝ)) :
    ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n w j‖ := by
  classical
  -- Step 0: Rotate `w` so that `u k₀ = 1` (preserving all norms, `‖meanW‖`, `varAbs`, and `dualSmaleQuotient`)
  obtain ⟨k₀, hk₀_norm⟩ := hw_att
  have hwk₀_ne : w k₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  set rot : ℂ := (w k₀)⁻¹
  have hrot_ne : rot ≠ 0 := inv_ne_zero hwk₀_ne
  have hrot_norm : ‖rot‖ = 1 := by dsimp only [rot]; rw [norm_inv, hk₀_norm, inv_one]
  set u : Fin (n - 1) → ℂ := fun k => rot * w k
  have hu_le : ∀ k : Fin (n - 1), ‖u k‖ ≤ 1 := by
    intro k; dsimp only [u]; rw [norm_mul, hrot_norm, one_mul]; exact hw_le k
  have huk₀ : u k₀ = 1 := by dsimp only [u, rot]; exact inv_mul_cancel₀ hwk₀_ne
  have hmean_u : meanW (n - 1) u = rot * meanW (n - 1) w := meanW_scale (n - 1) w rot
  have hmean_u_norm : ‖meanW (n - 1) u‖ = ‖meanW (n - 1) w‖ := by
    rw [hmean_u, norm_mul, hrot_norm, one_mul]
  have hz_ne : meanW (n - 1) u ≠ 0 := by
    rw [hmean_u]; exact mul_ne_zero hrot_ne hmean_ne
  have hvar_u : varAbs (n - 1) u = varAbs (n - 1) w := by
    rw [varAbs_scale (n - 1) w rot, hrot_norm, one_pow, one_mul]
  have hq_eq : ∀ j : Fin (n - 1), dualSmaleQuotient n u j = dualSmaleQuotient n w j :=
    fun j => dualSmaleQuotient_scale w j hrot_ne
  -- Reduce to finding `j` for `u`
  suffices h : ∃ j : Fin (n - 1), 1 < ‖(n : ℂ) * dualSmaleQuotient n u j‖ by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, by rwa [hq_eq j] at hj⟩
  set z_star : ℂ := meanW (n - 1) u
  set R : ℝ := 1 / ‖z_star‖
  set V : ℝ := R ^ 2 * varAbs (n - 1) u
  have hvar_u' : V ≤ 55 / 100 := by dsimp only [V, R, z_star]; rw [hmean_u_norm, hvar_u]; exact hvar
  have hn' : 140 * R ^ 4 + 60001 ≤ (n : ℝ) := by dsimp only [R, z_star]; rw [hmean_u_norm]; exact hn
  have hnonext_u : 0 < varAbs (n - 1) u := by rw [hvar_u]; exact hnonext
  -- Branch 1 vs. Branch 2 on `(1 / z_star).re`
  by_cases hbr1 : (88 / 100 : ℝ) ≤ ((1 : ℂ) / z_star).re
  · by_cases hR105 : R ≤ 105 / 100
    · exact lock2_branch1a_unconditional_w u k₀ hu_le huk₀ hz_ne hnonext_u hR105 hbr1 hvar_u' hn'
    · exact lock2_branch1b_unconditional_w u k₀ hu_le huk₀ hz_ne (not_le.mp hR105) hbr1 hvar_u' hn'
  · have hbr2 : ((1 : ℂ) / z_star).re < 88 / 100 := not_le.mp hbr1
    -- Branch 2 setup: `w̃ k = u k / z_star`, Chebyshev-free set `S`, modulus maximizer `j_* ∈ S`
    have hz_pos : 0 < ‖z_star‖ := norm_pos_iff.mpr hz_ne
    have hR_pos : 0 < R := div_pos zero_lt_one hz_pos
    have hn_gt : (60001 : ℝ) < (n : ℝ) := by
      have : 0 < 140 * R ^ 4 := by positivity
      linarith
    have hn_ge_60001 : 60001 ≤ n := by
      by_contra hlt
      have hcast : (n : ℝ) < 60001 := by exact_mod_cast (not_le.mp hlt)
      linarith
    have hm_nat : 1 ≤ n - 1 := by omega
    set m : ℝ := ((n - 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
    have hm_ne_r : m ≠ 0 := ne_of_gt hm_pos
    have hm_ne_c : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz_le_one : ‖z_star‖ ≤ 1 := norm_meanW_le_one hm_nat u hu_le
    have hR_ge : 1 ≤ R := by dsimp only [R]; rw [le_div_iff₀ hz_pos]; linarith
    set wt : Fin (n - 1) → ℂ := fun k => z_star⁻¹ * u k
    have hwt_mean : meanW (n - 1) wt = 1 := by
      rw [meanW_scale (n - 1) u z_star⁻¹, inv_mul_cancel₀ hz_ne]
    have hwt_var : varAbs (n - 1) wt = V := by
      rw [varAbs_scale (n - 1) u z_star⁻¹, norm_inv]
      dsimp only [V, R]; rw [one_div]
    have hwt_le : ∀ k : Fin (n - 1), ‖wt k‖ ≤ R := by
      intro k; dsimp only [wt, R]
      rw [norm_mul, norm_inv, one_div]
      calc ‖z_star‖⁻¹ * ‖u k‖ ≤ ‖z_star‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (hu_le k) (inv_nonneg.mpr (le_of_lt hz_pos))
        _ = ‖z_star‖⁻¹ := mul_one _
    have hwt_k0 : wt k₀ = (1 : ℂ) / z_star := by
      dsimp only [wt]; rw [huk₀, mul_one, one_div]
    have hwt_k0_norm : ‖wt k₀‖ = R := by
      rw [hwt_k0, norm_div, norm_one]
    have hwt_k0_re : (wt k₀).re < 88 / 100 := by rw [hwt_k0]; exact hbr2
    -- Chebyshev-free non-empty set `S = {k | 83/100 ≤ (wt k).re}`
    set S : Finset (Fin (n - 1)) :=
      Finset.univ.filter (fun k : Fin (n - 1) => (83 / 100 : ℝ) ≤ (wt k).re)
    set Sc : Finset (Fin (n - 1)) :=
      Finset.univ.filter (fun k : Fin (n - 1) => ¬ ((83 / 100 : ℝ) ≤ (wt k).re))
    have hS_ne : S.Nonempty := by
      have havg : (1 / m) * (∑ k : Fin (n - 1), (wt k).re) = 1 := by
        have h := meanW_re (n - 1) wt
        rw [hwt_mean, Complex.one_re] at h
        dsimp only [m]
        have heq : (1 / ((n - 1 : ℕ) : ℝ)) * ∑ k : Fin (n - 1), (wt k).re =
            (∑ k : Fin (n - 1), (wt k).re) / ((n - 1 : ℕ) : ℝ) := by ring
        rw [heq]
        exact h.symm
      obtain ⟨k, hk⟩ := chebyshev_free_nonempty_set hm_nat (by norm_num : (83 / 100 : ℝ) < 1)
        (fun k => (wt k).re) havg
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_of_lt hk⟩⟩
    obtain ⟨j_star, hj_mem, hj_max⟩ := l2_exists_max_on S (fun k => ‖wt k‖) hS_ne
    set c : ℂ := wt j_star
    set M : ℝ := ‖c‖
    have hc_re : (83 / 100 : ℝ) ≤ c.re := (Finset.mem_filter.mp hj_mem).2
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 83 / 100)
      (le_trans hc_re (Complex.re_le_norm c))
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hM_pos
    have hM_le_R : M ≤ R := hwt_le j_star
    -- Conditional mean & variance on `S` and `variance_modulus_miracle`
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
    have hScard_ne_r : (S.card : ℝ) ≠ 0 := ne_of_gt hScard_pos
    have hScard_ne_c : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hS_ne))
    set p : ℝ := (S.card : ℝ) / m
    set q : ℝ := (Sc.card : ℝ) / m
    have hp_pos : 0 < p := div_pos hScard_pos hm_pos
    have hq_nn : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
    have hcard_sum : (S.card : ℝ) + (Sc.card : ℝ) = m := by
      have h := l2_sum_filter_add_not Finset.univ
        (fun k : Fin (n - 1) => (83 / 100 : ℝ) ≤ (wt k).re) (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      rw [← add_div, hcard_sum, div_self hm_ne_r]
    have hp_le_one : p ≤ 1 := by linarith
    set a_c : ℂ := (∑ k ∈ S, wt k) / ((n - 1 : ℕ) : ℂ)
    set b_c : ℂ := (∑ k ∈ Sc, wt k) / ((n - 1 : ℕ) : ℂ)
    have hab : a_c + b_c = 1 := by
      dsimp only [a_c, b_c]
      rw [← add_div, l2_sum_filter_add_not Finset.univ
        (fun k : Fin (n - 1) => (83 / 100 : ℝ) ≤ (wt k).re) wt]
      exact hwt_mean
    have hbre : b_c.re ≤ (83 / 100 : ℝ) * q := by
      dsimp only [b_c, q, m]
      have hcast : ((n - 1 : ℕ) : ℂ) = (((n - 1 : ℕ) : ℝ) : ℂ) := (Complex.ofReal_natCast (n - 1)).symm
      rw [hcast, Complex.div_ofReal_re, Complex.re_sum]
      have hsum_le : ∑ k ∈ Sc, (wt k).re ≤ (Sc.card : ℝ) * (83 / 100 : ℝ) := by
        calc ∑ k ∈ Sc, (wt k).re
            ≤ ∑ _k ∈ Sc, (83 / 100 : ℝ) := by
              apply Finset.sum_le_sum; intro k hk
              exact le_of_lt (not_le.mp (Finset.mem_filter.mp hk).2)
          _ = (Sc.card : ℝ) * (83 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hm_pos)
      have hr : (Sc.card : ℝ) * (83 / 100 : ℝ) / m = (83 / 100 : ℝ) * ((Sc.card : ℝ) / m) := by ring
      dsimp only [m] at hdiv hr
      linarith only [hdiv, hr]
    set μ_S : ℂ := (∑ k ∈ S, wt k) / (S.card : ℂ)
    set V_S : ℝ := (∑ k ∈ S, ‖wt k - μ_S‖ ^ 2) / (S.card : ℝ)
    have hVS_nn : 0 ≤ V_S := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hScard_pos)
    have ha_eq : a_c = (p : ℂ) * μ_S := by
      dsimp only [a_c, μ_S, p, m]
      simp only [Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hm_ne_c, hScard_ne_c]
    have ha_bound : ‖a_c‖ ^ 2 ≤ p ^ 2 * (M ^ 2 - V_S) := by
      rw [ha_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hp_pos),
        mul_pow]
      have hpa := l2_parallel_axis_finset S hS_ne wt 0
      dsimp only at hpa
      simp only [sub_zero] at hpa
      have hmom_le : (∑ k ∈ S, ‖wt k‖ ^ 2) / (S.card : ℝ) ≤ M ^ 2 := by
        rw [div_le_iff₀ hScard_pos]
        calc ∑ k ∈ S, ‖wt k‖ ^ 2
            ≤ ∑ _k ∈ S, M ^ 2 := Finset.sum_le_sum
              (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hj_max k hk) 2)
          _ = (S.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = M ^ 2 * (S.card : ℝ) := mul_comm _ _
      have hμ_le : ‖μ_S‖ ^ 2 ≤ M ^ 2 - V_S := by
        dsimp only [V_S, μ_S]; linarith
      exact mul_le_mul_of_nonneg_left hμ_le (sq_nonneg p)
    have hmir := (variance_modulus_miracle hp_pos hq_nn hpq (by norm_num : (83 / 100 : ℝ) < 1)
      hab hbre ha_bound).2
    have hmir' : V_S + (34 / 100 : ℝ) * q / p ≤ M ^ 2 - 1 := by linarith
    have hM_ge : 1 ≤ M := by
      have hqp_nn : 0 ≤ (34 / 100 : ℝ) * q / p := by positivity
      have hM2_ge : 1 ≤ M ^ 2 := by linarith
      nlinarith [hM_pos]
    -- Prove `V ≤ ((R + 1) ^ 2 / (34 / 100)) * (M ^ 2 - 1)`
    have hV_miracle : V ≤ ((R + 1) ^ 2 / (34 / 100 : ℝ)) * (M ^ 2 - 1) := by
      have hV_eq_sum : V =
          (∑ k ∈ S, ‖wt k - 1‖ ^ 2) / m + (∑ k ∈ Sc, ‖wt k - 1‖ ^ 2) / m := by
        rw [← hwt_var]
        unfold varAbs
        rw [hwt_mean, ← add_div, l2_sum_filter_add_not Finset.univ
          (fun k : Fin (n - 1) => (83 / 100 : ℝ) ≤ (wt k).re) (fun k => ‖wt k - 1‖ ^ 2)]
      have hSc_sum : (∑ k ∈ Sc, ‖wt k - 1‖ ^ 2) / m ≤ q * (R + 1) ^ 2 := by
        have h1 : ∑ k ∈ Sc, ‖wt k - 1‖ ^ 2 ≤ (Sc.card : ℝ) * (R + 1) ^ 2 := by
          calc ∑ k ∈ Sc, ‖wt k - 1‖ ^ 2
              ≤ ∑ _k ∈ Sc, (R + 1) ^ 2 := by
                apply Finset.sum_le_sum; intro k _
                have ht : ‖wt k - 1‖ ≤ R + 1 := by
                  calc ‖wt k - 1‖ ≤ ‖wt k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                    _ ≤ R + 1 := by rw [norm_one]; linarith [hwt_le k]
                exact pow_le_pow_left₀ (norm_nonneg _) ht 2
            _ = (Sc.card : ℝ) * (R + 1) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
        have hr : (Sc.card : ℝ) * (R + 1) ^ 2 / m = q * (R + 1) ^ 2 := by dsimp only [q]; ring
        linarith only [hdiv, hr]
      have hS_sum : (∑ k ∈ S, ‖wt k - 1‖ ^ 2) / m = p * V_S + p * ‖μ_S - 1‖ ^ 2 := by
        have hpa := l2_parallel_axis_finset S hS_ne wt 1
        dsimp only at hpa
        have hmul := congrArg (fun x => p * x) hpa
        have hl : p * ((∑ k ∈ S, ‖wt k - 1‖ ^ 2) / (S.card : ℝ)) = (∑ k ∈ S, ‖wt k - 1‖ ^ 2) / m := by
          dsimp only [p]; field_simp [hScard_ne_r, hm_ne_r]
        dsimp only [V_S, μ_S] at hmul ⊢
        linarith
      have hp_μ_norm : ‖(p : ℂ) * (μ_S - 1)‖ ≤ q * (R + 1) := by
        have hid : (p : ℂ) * (μ_S - 1) = (q : ℂ) - b_c := by
          have hpq_c : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
          calc (p : ℂ) * (μ_S - 1) = a_c - (p : ℂ) := by rw [ha_eq]; ring
            _ = (1 - b_c) - (1 - (q : ℂ)) := by linear_combination hab - hpq_c
            _ = (q : ℂ) - b_c := by ring
        have hqb : (q : ℂ) - b_c = (∑ k ∈ Sc, (1 - wt k)) / ((n - 1 : ℕ) : ℂ) := by
          dsimp only [b_c, q, m]
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div]
          simp only [Complex.ofReal_div, Complex.ofReal_natCast]
        rw [hid, hqb, norm_div, Complex.norm_natCast]
        have h1 : ‖∑ k ∈ Sc, (1 - wt k)‖ ≤ (Sc.card : ℝ) * (R + 1) := by
          calc ‖∑ k ∈ Sc, (1 - wt k)‖
              ≤ ∑ k ∈ Sc, ‖1 - wt k‖ := norm_sum_le Sc _
            _ ≤ ∑ _k ∈ Sc, (R + 1) := by
                apply Finset.sum_le_sum; intro k _
                calc ‖1 - wt k‖ ≤ ‖(1 : ℂ)‖ + ‖wt k‖ := norm_sub_le _ _
                  _ ≤ R + 1 := by rw [norm_one]; linarith [hwt_le k]
            _ = (Sc.card : ℝ) * (R + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
        have hr : (Sc.card : ℝ) * (R + 1) / m = q * (R + 1) := by dsimp only [q]; ring
        dsimp only [q, m] at hdiv hr ⊢
        linarith only [hdiv, hr]
      have hp_μ_sq : p * ‖μ_S - 1‖ ^ 2 ≤ (q ^ 2 / p) * (R + 1) ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hp_μ_norm 2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hp_pos),
          mul_pow, mul_pow] at hsq
        have hdiv := div_le_div_of_nonneg_right hsq (le_of_lt hp_pos)
        have hl : p ^ 2 * ‖μ_S - 1‖ ^ 2 / p = p * ‖μ_S - 1‖ ^ 2 := by
          field_simp [ne_of_gt hp_pos]
        have hr : q ^ 2 * (R + 1) ^ 2 / p = (q ^ 2 / p) * (R + 1) ^ 2 := by ring
        linarith only [hdiv, hl, hr]
      have hV_comb : V ≤ p * V_S + (q / p) * (R + 1) ^ 2 := by
        have hqp : (q ^ 2 / p) * (R + 1) ^ 2 + q * (R + 1) ^ 2 = (q / p) * (R + 1) ^ 2 := by
          have h1 : q ^ 2 / p + q = (q / p) * (p + q) := by
            field_simp [ne_of_gt hp_pos]; all_goals ring
          rw [hpq, mul_one] at h1
          linear_combination (R + 1) ^ 2 * h1
        linarith only [hV_eq_sum, hS_sum, hSc_sum, hp_μ_sq, hqp]
      have hR1_ge : (1 : ℝ) ≤ (R + 1) ^ 2 / (34 / 100 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 34 / 100)]
        nlinarith only [hR_ge]
      have hstep1 : p * V_S ≤ ((R + 1) ^ 2 / (34 / 100 : ℝ)) * V_S := by
        have h1 : p * V_S ≤ 1 * V_S := mul_le_mul_of_nonneg_right hp_le_one hVS_nn
        have h2 : 1 * V_S ≤ ((R + 1) ^ 2 / (34 / 100 : ℝ)) * V_S :=
          mul_le_mul_of_nonneg_right hR1_ge hVS_nn
        linarith only [h1, h2]
      have hstep2 : (q / p) * (R + 1) ^ 2 =
          ((R + 1) ^ 2 / (34 / 100 : ℝ)) * ((34 / 100 : ℝ) * q / p) := by ring
      have hstep3 := mul_le_mul_of_nonneg_left hmir' (by positivity : 0 ≤ (R + 1) ^ 2 / (34 / 100 : ℝ))
      rw [mul_add] at hstep3
      linarith only [hV_comb, hstep1, hstep2, hstep3]
    -- Rescale `v k := c⁻¹ * wt k` (so `v j_* = 1`, `dualSmaleQuotient n v j_* = dualSmaleQuotient n u j_*`)
    set v : Fin (n - 1) → ℂ := fun k => c⁻¹ * wt k
    have hvj : v j_star = 1 := by dsimp only [v, c]; exact inv_mul_cancel₀ hc_ne
    have hv_le : ∀ k : Fin (n - 1), ‖v k‖ ≤ R / M := by
      intro k; dsimp only [v, M]
      rw [norm_mul, norm_inv]
      have heq : ‖c‖⁻¹ * ‖wt k‖ = ‖wt k‖ / ‖c‖ := by rw [← one_div]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (hwt_le k) (le_of_lt hM_pos)
    have hmean_v : meanW (n - 1) v = (1 : ℂ) / c := by
      rw [meanW_scale (n - 1) wt c⁻¹, hwt_mean, mul_one, one_div]
    have hmean_v_norm : ‖meanW (n - 1) v‖ = 1 / M := by
      rw [hmean_v, norm_div, norm_one]
    have hmean_v_re : (83 / 100 : ℝ) / M ^ 2 ≤ (meanW (n - 1) v).re := by
      rw [hmean_v, l2_re_inv_eq hc_ne]
      exact div_le_div_of_nonneg_right hc_re (sq_nonneg M)
    have hvar_v : varAbs (n - 1) v = V / M ^ 2 := by
      rw [varAbs_scale (n - 1) wt c⁻¹, hwt_var, norm_inv, inv_pow, ← one_div]
      ring
    have hqv_eq : dualSmaleQuotient n v j_star = dualSmaleQuotient n u j_star := by
      have hfun : v = fun k => (c⁻¹ * z_star⁻¹) * u k := by
        ext k; dsimp only [v, wt]; ring
      rw [hfun]
      exact dualSmaleQuotient_scale u j_star (mul_ne_zero (inv_ne_zero hc_ne) (inv_ne_zero hz_ne))
    have hV_nn : 0 ≤ V := mul_nonneg (sq_nonneg R) (varAbs_nonneg (n - 1) u)
    refine ⟨j_star, ?_⟩
    rw [← hqv_eq]
    by_cases hM105 : M ≤ 105 / 100
    · -- Subbranch 2.1: prove `1 / (52 * m) ≤ M ^ 2 - 1`
      have hM2_gap : 1 / (52 * m) ≤ M ^ 2 - 1 := by
        by_cases hk0S : k₀ ∈ S
        · have hR_le_M : R ≤ M := by
            rw [← hwt_k0_norm]; exact hj_max k₀ hk0S
          have hR_le105 : R ≤ 105 / 100 := le_trans hR_le_M hM105
          have hdiff_gt : (24 / 100 : ℝ) < ‖wt k₀ - 1‖ ^ 2 := by
            have hexp : ‖wt k₀ - 1‖ ^ 2 = ‖wt k₀‖ ^ 2 - 2 * (wt k₀).re + 1 := by
              simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
                Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
              ring
            rw [hexp, hwt_k0_norm]
            have hR2 : 1 ≤ R ^ 2 := l2_one_le_pow hR_ge 2
            linarith [hwt_k0_re]
          have hV_ge : (24 / 100 : ℝ) / m ≤ V := by
            rw [← hwt_var]
            unfold varAbs
            rw [hwt_mean]
            have hsum_ge : ‖wt k₀ - 1‖ ^ 2 ≤ ∑ k : Fin (n - 1), ‖wt k - 1‖ ^ 2 :=
              Finset.single_le_sum (f := fun k => ‖wt k - 1‖ ^ 2)
                (fun k _ => sq_nonneg ‖wt k - 1‖) (Finset.mem_univ k₀)
            exact div_le_div_of_nonneg_right (le_trans (le_of_lt hdiff_gt) hsum_ge) (le_of_lt hm_pos)
          have hR1_sq : (R + 1) ^ 2 ≤ (205 / 100 : ℝ) ^ 2 := by nlinarith only [hR_ge, hR_le105]
          have h1 : (24 / 100 : ℝ) / m ≤ ((205 / 100 : ℝ) ^ 2 / (34 / 100 : ℝ)) * (M ^ 2 - 1) := by
            have hM2_nn : 0 ≤ M ^ 2 - 1 := by nlinarith only [hM_ge]
            have ha := div_le_div_of_nonneg_right hR1_sq (by norm_num : (0 : ℝ) ≤ 34 / 100)
            have hb := mul_le_mul_of_nonneg_right ha hM2_nn
            linarith only [hV_ge, hV_miracle, hb]
          have h2 : (34 / 100 : ℝ) / (205 / 100 : ℝ) ^ 2 * ((24 / 100 : ℝ) / m) ≤ M ^ 2 - 1 := by
            have hmul := mul_le_mul_of_nonneg_left h1
              (by norm_num : (0 : ℝ) ≤ (34 / 100 : ℝ) / (205 / 100 : ℝ) ^ 2)
            have hr : (34 / 100 : ℝ) / (205 / 100 : ℝ) ^ 2 *
                (((205 / 100 : ℝ) ^ 2 / (34 / 100 : ℝ)) * (M ^ 2 - 1)) = M ^ 2 - 1 := by ring
            linarith only [hmul, hr]
          have hnum : (1 / 52 : ℝ) ≤ (34 / 100 : ℝ) / (205 / 100 : ℝ) ^ 2 * (24 / 100 : ℝ) := by
            norm_num
          have h3 := div_le_div_of_nonneg_right hnum (le_of_lt hm_pos)
          have hl : (1 / 52 : ℝ) / m = 1 / (52 * m) := by ring
          have hr : (34 / 100 : ℝ) / (205 / 100 : ℝ) ^ 2 * (24 / 100 : ℝ) / m =
              (34 / 100 : ℝ) / (205 / 100 : ℝ) ^ 2 * ((24 / 100 : ℝ) / m) := by ring
          linarith only [h2, h3, hl, hr]
        · have hk0Sc : k₀ ∈ Sc := by
            dsimp only [Sc]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, fun hre => hk0S ?_⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hre⟩
          have hSc_pos : 1 ≤ Sc.card := Finset.card_pos.mpr ⟨k₀, hk0Sc⟩
          have hq_ge : 1 / m ≤ q := by
            dsimp only [q]
            have h1 : (1 : ℝ) ≤ (Sc.card : ℝ) := by exact_mod_cast hSc_pos
            exact div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
          have hqp_ge : q ≤ q / p := by
            rw [le_div_iff₀ hp_pos]
            nlinarith [hp_le_one, hq_nn]
          have h1 : (34 / 100 : ℝ) * (1 / m) ≤ (34 / 100 : ℝ) * q / p := by
            have ha : (34 / 100 : ℝ) * q / p = (34 / 100 : ℝ) * (q / p) := by ring
            rw [ha]
            exact mul_le_mul_of_nonneg_left (le_trans hq_ge hqp_ge) (by norm_num)
          have h2 : 1 / (52 * m) ≤ (34 / 100 : ℝ) * (1 / m) := by
            have hr : (34 / 100 : ℝ) * (1 / m) = (34 / 100 : ℝ) / m := by ring
            have hl : 1 / (52 * m) = (1 / 52 : ℝ) / m := by ring
            rw [hl, hr]
            exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hm_pos)
          linarith only [hVS_nn, hmir', h1, h2]
      exact lock2_branch2_sub1_unconditional_w v j_star hvj hR_ge hM_ge hM105 hV_nn hvar_u'
        hv_le hmean_v_norm hmean_v_re hvar_v hV_miracle hM2_gap hn'
    · exact lock2_branch2_sub2_unconditional_w v j_star hvj (not_le.mp hM105) hM_le_R
        hV_nn hvar_u' hv_le hmean_v_norm hmean_v_re hvar_v hn'

private lemma l2_le_finMax : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin (m + 1)), f k ≤ finMax f
  | 0, f, k => by
    have hk : k = 0 := Fin.eq_zero k
    rw [hk]; exact le_rfl
  | _ + 1, f, k => by
    refine Fin.lastCases ?_ ?_ k
    · exact le_max_right _ _
    · intro i
      exact le_trans (l2_le_finMax (fun j => f j.castSucc) i) (le_max_left _ _)

private lemma l2_le_finMaxOfPos {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (k : Fin m) :
    f k ≤ finMaxOfPos hm f := by
  unfold finMaxOfPos
  have h := l2_le_finMax (fun j : Fin (m - 1 + 1) => f ⟨j.1, by omega⟩) ⟨k.1, by omega⟩
  simpa using h

/-- **100% Unconditional Wave-10 Lock 2 for Any Actual Mathlib `P : Polynomial ℂ`**
    (`V_cut = 55 / 100`, `N_L2 = 140 * R₀ ^ 4 + 60001`, ZERO analytic hypotheses!):
    For any normalized non-extremal Dual Smale polynomial `P : Polynomial ℂ` with `1 ≤ R₀`,
    `1 / R₀ < ‖meanW (n - 1) (invCrit ζ)‖`,
    `(1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 * varAbs (n - 1) (invCrit ζ) ≤ 55 / 100`,
    and `140 * R₀ ^ 4 + 60001 ≤ n`, we have `1 < dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock2_wave10_unconditional_poly
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ} {R₀ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hR₀_ge : 1 ≤ R₀)
    (hmean : 1 / R₀ < ‖meanW (n - 1) (invCrit ζ)‖)
    (hvar : (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 2 * varAbs (n - 1) (invCrit ζ) ≤ 55 / 100)
    (hn : 140 * R₀ ^ 4 + 60001 ≤ (n : ℝ)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hm_pos : 0 < ‖meanW (n - 1) (invCrit ζ)‖ := lt_trans (div_pos zero_lt_one hR₀_pos) hmean
  have hmean_ne : meanW (n - 1) (invCrit ζ) ≠ 0 := norm_pos_iff.mp hm_pos
  have hR_lt_R₀ : 1 / ‖meanW (n - 1) (invCrit ζ)‖ < R₀ := by
    rw [div_lt_iff₀ hm_pos]
    have h := mul_lt_mul_of_pos_right hmean hR₀_pos
    rw [one_div_mul_cancel (ne_of_gt hR₀_pos)] at h
    linarith
  have hR_pos : 0 < 1 / ‖meanW (n - 1) (invCrit ζ)‖ := div_pos zero_lt_one hm_pos
  have hR4_le : (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 4 ≤ R₀ ^ 4 :=
    pow_le_pow_left₀ (le_of_lt hR_pos) (le_of_lt hR_lt_R₀) 4
  have hn_R : 140 * (1 / ‖meanW (n - 1) (invCrit ζ)‖) ^ 4 + 60001 ≤ (n : ℝ) := by linarith
  obtain ⟨j, hj⟩ := lock2_wave10_unconditional_w (invCrit ζ) hP.invCrit_le_one
    hP.invCrit_attains_one hnonext hmean_ne hvar hn_R
  rw [dualSmaleMaxPoly_eq_max_quotient hP]
  exact lt_of_lt_of_le hj (l2_le_finMaxOfPos (by have := hP.hn; omega)
    (fun k : Fin (n - 1) => ‖(n : ℂ) * dualSmaleQuotient n (invCrit ζ) k‖) j)

/-- **Unconditional Discharge of `Lock2EffectiveAnalyticHyp`**:
    Completely eliminates `Lock2EffectiveAnalyticHyp` at `V_cut = 55 / 100` and
    `N_L2 = nLock2Wave10 R₀ = 140 * R₀ ^ 4 + 60001` inside the Lean 4 kernel. -/
theorem lock2EffectiveAnalyticHyp_unconditional
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ} {R₀ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hR₀_ge : 1 ≤ R₀) :
    Lock2EffectiveAnalyticHyp P n hP.hn ζ R₀ (55 / 100) (nLock2Wave10 R₀) :=
  ⟨fun hmean hvar hn => lock2_wave10_unconditional_poly hP hnonext hR₀_ge hmean hvar hn⟩

private lemma l2_lock2Hyp_of_pos
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ} {R₀ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hR₀_pos : 0 < R₀) :
    Lock2EffectiveAnalyticHyp P n hP.hn ζ R₀ (55 / 100) (nLock2Wave10 R₀) := by
  refine ⟨fun hmean hvar hn => ?_⟩
  have hmean_le : ‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 :=
    norm_meanW_le_one (by have := hP.hn; omega) (invCrit ζ) hP.invCrit_le_one
  have hR₀_ge : 1 ≤ R₀ := by
    have h1 : 1 / R₀ < 1 := lt_of_lt_of_le hmean hmean_le
    have h2 := (div_lt_iff₀ hR₀_pos).mp h1
    linarith
  exact lock2_wave10_unconditional_poly hP hnonext hR₀_ge hmean hvar hn

/-- **Effective Main Theorem 1 for Real `P : Polynomial ℂ` with 100% Unconditional Lock 2**:
    No `Lock2EffectiveAnalyticHyp` argument! Discharges Lock 2 unconditionally via
    `lock2_wave10_unconditional_poly` and Lock 3 via `lock3_rouche_strict_gt_one_poly`. -/
theorem main_theorem_1_effective_unconditional_lock2_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ η c_star Δ_lo N_ref : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : N0_wave10 δ η c_star Δ_lo N_ref ≤ (n : ℝ))
    (hL3 : Lock3RoucheAnalyticInput P n hP.hn ζ δ η K)
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 δ η) (55 / 100)
      (nLock1AlgWave10 (r0Wave9 δ η) Δ_lo)
      (nLock1ExpWave10 (r0Wave9 δ η) c_star Δ_lo N_ref)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  have hR₀_pos : 0 < r0Wave9 δ η := by
    unfold r0Wave9 roucheC0
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (1 / η) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  exact main_theorem_1_effective_poly hP hδ_pos hη_pos hη hn_ge hL3
    (l2_lock2Hyp_of_pos hP hnonext hR₀_pos) hL1

/-- **Concrete `(δ, η) = (1/2, 1/2)` Effective Main Theorem 1 at `n ≥ 78500000000`
    with 100% Unconditional Lock 2** (NO `Lock2EffectiveAnalyticHyp` argument!): -/
theorem main_theorem_1_half_half_unconditional_lock2_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hη : (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge : (78500000000 : ℝ) ≤ (n : ℝ))
    (hL3 : Lock3RoucheAnalyticInput P n hP.hn ζ (1 / 2) (1 / 2) K)
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Wave9 (1 / 2) (1 / 2)) (55 / 100)
      (nLock1AlgWave10 (r0Wave9 (1 / 2) (1 / 2)) deltaLoWave10HalfHalf)
      (nLock1ExpWave10 (r0Wave9 (1 / 2) (1 / 2)) cStarWave10HalfHalf
        deltaLoWave10HalfHalf 78500000000)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  main_theorem_1_effective_unconditional_lock2_poly hP hnonext (by norm_num) (by norm_num) hη
    (le_trans effective_N0_half_half_le_7_85e10.1 hn_ge) hL3 hL1

/-- **Effective Main Theorem 1 for Real `P : Polynomial ℂ` with Unconditional Lock 2
    and Single-Hypothesis Lemniscate Lock 3**:
    - Lock 2 (`V ≤ 55 / 100`) is **100% UNCONDITIONAL** inside Lean 4 (`lock2_wave10_unconditional_poly`);
    - Lock 3 (`‖meanW‖ ≤ 1 / r0Main4 δ η`) depends **ONLY on `LemniscateConnectedAndCapacity`**
      (with the entire Principal Univalence Lower Bound proved unconditionally in Module 27);
    - **ONLY Lock 1** (`Lock1EffectiveAnalyticHyp`) remains an analytic hypothesis! -/
theorem main_theorem_1_from_lemniscate_and_unconditional_lock2_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ η N_L1_alg N_L1_exp : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hn_ge :
      max (nLock3Main4 δ η)
        (max (nLock2Wave10 (r0Main4 δ η)) (max N_L1_alg N_L1_exp)) ≤ (n : ℝ))
    (hLem : LemniscateConnectedAndCapacity P n hP.hn ζ)
    (hL1 : Lock1EffectiveAnalyticHyp P n hP.hn ζ (r0Main4 δ η) (55 / 100) N_L1_alg N_L1_exp) :
    1 < dualSmaleMaxPoly P n hP.hn ζ := by
  have hR₀_pos : 0 < r0Main4 δ η := by
    unfold r0Main4
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (1 / η) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  exact main_theorem_1_from_lemniscate_lock3_poly hP hδ_pos hη_pos hK hη hn_ge hLem
    (l2_lock2Hyp_of_pos hP hnonext hR₀_pos) hL1

end DualSmaleAsymptotic
