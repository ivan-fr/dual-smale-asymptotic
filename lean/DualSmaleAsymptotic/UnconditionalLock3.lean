/-
  DualSmaleAsymptotic/UnconditionalLock3.lean

  Module 30 — Unconditional Lean 4 Kernel Proof of `LemniscateConnectedAndCapacity`,
  Main Theorem 4, and Full Lock 3 Closure for Every Normalized Dual Smale Polynomial
  `P : Polynomial ℂ` (`ℂ[X]`).

  Mathematical Architecture (proved unconditionally inside the Lean 4 kernel):
    1. Super-Critical Sublevel Connectedness (`sublevel_preconnected_unconditional`):
       - Coercivity and properness / closed-map property of `P.eval : ℂ → ℂ`
         (`Polynomial.tendsto_norm_atTop`, `Polynomial.isClosedMap_eval`) and finite fibers.
       - Local homeomorphism of `P.eval` on `V = {z : ℂ | maxCritVal < ‖P.eval z‖}` via
         `Polynomial.hasStrictDerivAt` and the 1D inverse function theorem, giving
         `IsCoveringMap (A.restrictPreimage P.eval)` on `A = {w : ℂ | maxCritVal < ‖w‖}`.
       - Path-connectedness of `V`: every connected component of `V` is unbounded by the
         maximum modulus principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`) and
         therefore meets the connected exterior `{z : ℂ | R_big < ‖z‖} ⊆ V`.
       - Connectedness of the collar `E = {z : ℂ | maxCritVal < ‖P.eval z‖ ∧ ‖P.eval z‖ < r}`
         via covering-map homotopy lifting (`IsCoveringMap.liftHomotopy`) of radial
         contraction in `A` and endpoint rigidity (`IsCoveringMap.const_of_comp`).
       - Connectedness of `U = {z : ℂ | ‖P.eval z‖ < r}`: every connected component of `U`
         is open, nonempty, and bounded, so its frontier is nonempty, lies on `‖P.eval z‖ = r`,
         and hence the component intersects `E`.
    2. Chebyshev Minimax & Lemniscate Capacity Bound (`capacity_le_unconditional`):
       - Trigonometric evaluation `chebyshev_T_eval_cos`:
           `(Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) = Real.cos (n * θ)`.
       - Elementary proof of Chebyshev's minimax theorem on `[0, L]` (`chebyshev_minimax_Icc`):
         every monic real polynomial of degree `n ≥ 1` attains `|Q.eval t| ≥ 2 * (L / 4) ^ n`
         at some `t ∈ Set.Icc 0 L`, proved by sign alternation at the `n + 1` Chebyshev extrema
         and the intermediate value theorem.
       - Exact leading-coefficient identity for normalized Dual Smale polynomials:
           `‖P.leadingCoeff‖ = (1 / n) * ∏ k, ‖invCrit ζ k‖`.
       - Radial projection `Q_rad(t) = ∏ (t - ‖α_j‖)` using `IsAlgClosed.splits` over `ℂ`,
         combined with `sublevel_preconnected_unconditional` and `chebyshev_minimax_Icc`,
         yielding `(maxCritNorm / (n * maxCritVal)) * ∏ k, (‖invCrit ζ k‖ * maxCritNorm) ≤ 4 ^ n`.
    3. Unconditional Lock 3 Exports:
       - `lemniscateConnectedAndCapacity_unconditional`
       - `lock3_main_theorem4_unconditional_poly_sharp`
       - `lock3_main_theorem4_unconditional_poly`
       - `lock3_strict_gt_one_unconditional_poly`
       - `main_theorem_1_unconditional_lock2_lock3_poly`
-/

import DualSmaleAsymptotic.PrincipalUnivalenceLock3
import DualSmaleAsymptotic.UnconditionalLock2
import DualSmaleAsymptotic.EffectiveLock1Reduction
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

open scoped BigOperators Topology
open Filter

namespace DualSmaleAsymptotic

/-! ### Part 1: Super-Critical Sublevel Connectedness (`sublevel_preconnected_unconditional`) -/

private lemma ul3_finMax_exists_eq :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ), ∃ k : Fin (m + 1), finMax f = f k
  | 0, f => ⟨0, rfl⟩
  | m + 1, f => by
    rcases le_total (finMax (fun i => f i.castSucc)) (f (Fin.last (m + 1))) with hle | hge
    · refine ⟨Fin.last (m + 1), ?_⟩
      change max (finMax (fun i => f i.castSucc)) (f (Fin.last (m + 1))) = f (Fin.last (m + 1))
      exact max_eq_right hle
    · obtain ⟨i, hi⟩ := ul3_finMax_exists_eq (fun j : Fin (m + 1) => f j.castSucc)
      refine ⟨i.castSucc, ?_⟩
      change max (finMax (fun i => f i.castSucc)) (f (Fin.last (m + 1))) = f i.castSucc
      rw [max_eq_left hge, hi]

private lemma ul3_finMaxOfPos_exists_eq {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) :
    ∃ k : Fin m, finMaxOfPos hm f = f k := by
  unfold finMaxOfPos
  obtain ⟨j, hj⟩ := ul3_finMax_exists_eq (fun k : Fin (m - 1 + 1) => f ⟨k.1, by omega⟩)
  exact ⟨⟨j.1, by omega⟩, hj⟩

private lemma ul3_maxCritVal_nonneg (P : Polynomial ℂ) (n : ℕ) (hn : 2 ≤ n)
    (ζ : Fin (n - 1) → ℂ) :
    0 ≤ maxCritVal P n hn ζ :=
  le_trans (norm_nonneg _)
    (norm_eval_crit_le_maxCritVal P n hn ζ ⟨0, by omega⟩)

private lemma ul3_poly_ne_zero {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    P ≠ 0 := by
  intro h0
  have hdeg := hP.deg_eq
  rw [h0, Polynomial.natDegree_zero] at hdeg
  have := hP.hn
  omega

private lemma ul3_poly_degree_pos {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    0 < P.degree := by
  rw [Polynomial.degree_eq_natDegree (ul3_poly_ne_zero hP), hP.deg_eq]
  have := hP.hn
  exact_mod_cast (by omega : 0 < n)

private lemma ul3_poly_coercive {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → M < ‖P.eval z‖ := by
  have htend :
      Tendsto (fun z : ℂ => ‖P.eval z‖) (comap norm atTop) atTop :=
    P.tendsto_norm_atTop (ul3_poly_degree_pos hP) tendsto_comap
  obtain ⟨s, hs, hsub⟩ := mem_comap.mp (htend (Ioi_mem_atTop M))
  obtain ⟨R₀, hR₀⟩ := mem_atTop_sets.mp hs
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz => ?_⟩
  exact hsub (hR₀ ‖z‖ (le_trans (le_max_left _ _) (le_of_lt hz)))

private lemma ul3_poly_fiber_finite {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (w : ℂ) :
    (P.eval ⁻¹' {w}).Finite := by
  classical
  have hdeg : 0 < P.degree := ul3_poly_degree_pos hP
  have hsub : P.eval ⁻¹' {w} ⊆ ((P - Polynomial.C w).roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots_sub_C hdeg).mpr hz
  exact ((P - Polynomial.C w).roots.toFinset.finite_toSet).subset hsub

private lemma ul3_deriv_ne_zero_of_gt_maxCritVal {P : Polynomial ℂ} {n : ℕ}
    {ζ : Fin (n - 1) → ℂ} (hP : IsNormalizedDualSmalePoly P n ζ)
    {z : ℂ} (hz : maxCritVal P n hP.hn ζ < ‖P.eval z‖) :
    (Polynomial.derivative P).eval z ≠ 0 := by
  intro hzero
  rw [hP.deriv_eq_prod, Polynomial.eval_prod] at hzero
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hzero
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hk
  have hz_eq : z = ζ k := by
    have hmul := congrArg (fun u : ℂ => ζ k * u) hk
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (hP.crit_ne_zero k), one_mul] at hmul
    exact hmul.symm
  have hle : ‖P.eval z‖ ≤ maxCritVal P n hP.hn ζ := by
    rw [hz_eq]
    exact norm_eval_crit_le_maxCritVal P n hP.hn ζ k
  linarith

private lemma ul3_isPreconnected_norm_gt (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {z : ℂ | R < ‖z‖} := by
  let φ : ℝ × ℝ → ℂ := fun p =>
    ((R + Real.exp p.1 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hcont : Continuous φ := by
    dsimp only [φ]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add (Real.continuous_exp.comp continuous_fst))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hrange : Set.range φ = {z : ℂ | R < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      show R < ‖φ (x, y)‖
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hR (le_of_lt (Real.exp_pos x))),
        norm_complex_exp_eq]
      have hre : ((y : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      linarith [Real.exp_pos x]
    · intro hz
      have hz' : R < ‖z‖ := hz
      refine ⟨(Real.log (‖z‖ - R), Complex.arg z), ?_⟩
      dsimp only [φ]
      rw [Real.exp_log (sub_pos.mpr hz'), show R + (‖z‖ - R) = ‖z‖ by ring]
      exact Complex.norm_mul_exp_arg_mul_I z
  rw [← hrange]
  exact isPreconnected_range hcont

private lemma ul3_locallyPathConnectedSpace_complex : LocallyPathConnectedSpace ℂ :=
  LocallyPathConnectedSpace.of_bases
    (fun _ => Metric.nhds_basis_ball)
    (fun z r hr => (convex_ball z r).isPathConnected (Metric.nonempty_ball.mpr hr))

set_option maxHeartbeats 600000 in
/-- **Unconditional Super-Critical Sublevel Connectedness**:
    For every normalized Dual Smale polynomial `P : Polynomial ℂ` and every threshold
    `r > maxCritVal P n hP.hn ζ`, the open sublevel set `{z : ℂ | ‖P.eval z‖ < r}`
    is preconnected. -/
theorem sublevel_preconnected_unconditional
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    {r : ℝ} (hr : maxCritVal P n hP.hn ζ < r) :
    IsPreconnected {z : ℂ | ‖P.eval z‖ < r} := by
  have : LocallyPathConnectedSpace ℂ := ul3_locallyPathConnectedSpace_complex
  set r₀ : ℝ := maxCritVal P n hP.hn ζ
  have hr₀_nn : 0 ≤ r₀ := ul3_maxCritVal_nonneg P n hP.hn ζ
  set A : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  set V : Set ℂ := P.eval ⁻¹' A
  set E : Set ℂ := {z : ℂ | r₀ < ‖P.eval z‖ ∧ ‖P.eval z‖ < r}
  set U : Set ℂ := {z : ℂ | ‖P.eval z‖ < r}
  have hA_open : IsOpen A := isOpen_lt continuous_const continuous_norm
  have hV_open : IsOpen V := hA_open.preimage P.continuous
  have hU_open : IsOpen U := isOpen_lt P.continuous.norm continuous_const
  -- Step 1: `P.eval` restricts to a covering map over `A`.
  have hloc : IsLocalHomeomorphOn P.eval V := by
    intro z hz
    have hne : (Polynomial.derivative P).eval z ≠ 0 :=
      ul3_deriv_ne_zero_of_gt_maxCritVal hP hz
    have hf := (P.hasStrictDerivAt z).hasStrictFDerivAt_equiv hne
    exact ⟨hf.toOpenPartialHomeomorph P.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
  have hcovOn : IsCoveringMapOn P.eval A :=
    P.isClosedMap_eval.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun w _ => ul3_poly_fiber_finite hP w) hloc
  have hcov : IsCoveringMap (A.restrictPreimage P.eval) :=
    hcovOn.isCoveringMap_restrictPreimage
  -- Step 2: `V` is connected and therefore path-connected.
  obtain ⟨R_big, hR_big_pos, hR_big⟩ := ul3_poly_coercive hP r₀
  set S : Set ℂ := {z : ℂ | R_big < ‖z‖}
  have hSV : S ⊆ V := fun z hz => hR_big z hz
  have hS_pre : IsPreconnected S := ul3_isPreconnected_norm_gt R_big (le_of_lt hR_big_pos)
  set z_inf : ℂ := ((R_big + 1 : ℝ) : ℂ)
  have hz_inf_S : z_inf ∈ S := by
    show R_big < ‖((R_big + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hz_inf_V : z_inf ∈ V := hSV hz_inf_S
  have hV_eq_comp : V = connectedComponentIn V z_inf := by
    apply Set.Subset.antisymm _ (connectedComponentIn_subset V z_inf)
    intro z hz
    set W : Set ℂ := connectedComponentIn V z
    have hW_open : IsOpen W := hV_open.connectedComponentIn
    have hzW : z ∈ W := mem_connectedComponentIn hz
    have hW_unbdd : ∃ w ∈ W, R_big < ‖w‖ := by
      by_contra hno
      have hW_le : ∀ w ∈ W, ‖w‖ ≤ R_big := fun w hw =>
        le_of_not_gt (fun hgt => hno ⟨w, hw, hgt⟩)
      have hW_bdd : Bornology.IsBounded W :=
        isBounded_iff_forall_norm_le.mpr ⟨R_big, hW_le⟩
      have hfront : ∀ u ∈ frontier W, ‖P.eval u‖ ≤ r₀ := by
        intro u hu
        by_contra hgt
        have huV : u ∈ V := lt_of_not_ge hgt
        have hopen_u : IsOpen (connectedComponentIn V u) := hV_open.connectedComponentIn
        obtain ⟨v, hv_u, hvW⟩ :=
          mem_closure_iff.mp (frontier_subset_closure hu) (connectedComponentIn V u) hopen_u
            (mem_connectedComponentIn huV)
        have heq1 : connectedComponentIn V u = connectedComponentIn V v :=
          connectedComponentIn_eq hv_u
        have heq2 : W = connectedComponentIn V v := connectedComponentIn_eq hvW
        have huW : u ∈ W := by
          rw [heq2, ← heq1]
          exact mem_connectedComponentIn huV
        have hu_int : u ∈ interior W := by
          rw [hW_open.interior_eq]
          exact huW
        exact hu.2 hu_int
      have hle :=
        Complex.norm_le_of_forall_mem_frontier_norm_le hW_bdd
          P.differentiable.diffContOnCl hfront (subset_closure hzW)
      have hgt : r₀ < ‖P.eval z‖ := hz
      linarith
    obtain ⟨w, hwW, hwS⟩ := hW_unbdd
    have hS_sub : S ⊆ connectedComponentIn V w := hS_pre.subset_connectedComponentIn hwS hSV
    have hz_inf_w : z_inf ∈ connectedComponentIn V w := hS_sub hz_inf_S
    have heq_zw : connectedComponentIn V z = connectedComponentIn V w :=
      connectedComponentIn_eq hwW
    have hz_inf_z : z_inf ∈ connectedComponentIn V z := by
      rw [heq_zw]
      exact hz_inf_w
    have heq_zinf : connectedComponentIn V z = connectedComponentIn V z_inf :=
      connectedComponentIn_eq hz_inf_z
    rw [← heq_zinf]
    exact hzW
  have hV_conn : IsConnected V := by
    refine ⟨⟨z_inf, hz_inf_V⟩, ?_⟩
    rw [hV_eq_comp]
    exact isPreconnected_connectedComponentIn
  have hV_pc : IsPathConnected V := hV_open.isConnected_iff_isPathConnected.mp hV_conn
  -- Step 3: The open collar `E = {z | r₀ < ‖P(z)‖ < r}` is preconnected via homotopy lifting.
  have hE_pre : IsPreconnected E := by
    rcases E.eq_empty_or_nonempty with hE_empty | hE_ne
    · rw [hE_empty]
      exact isPreconnected_empty
    · refine (isPathConnected_iff.mpr ⟨hE_ne, ?_⟩).isConnected.isPreconnected
      intro z₁ hz₁ z₂ hz₂
      obtain ⟨γ, hγ_mem⟩ := hV_pc.joinedIn z₁ hz₁.1 z₂ hz₂.1
      set m₁ : ℝ := max (max r₀ ‖P.eval z₁‖) ‖P.eval z₂‖
      set r' : ℝ := (m₁ + r) / 2
      have hm₁_lt_r : m₁ < r := max_lt (max_lt hr hz₁.2) hz₂.2
      have hr₀_lt_r' : r₀ < r' := by
        have h1 : r₀ ≤ m₁ := le_trans (le_max_left _ _) (le_max_left _ _)
        dsimp only [r']; linarith
      have hr'_lt_r : r' < r := by dsimp only [r']; linarith
      have hz₁_lt_r' : ‖P.eval z₁‖ < r' := by
        have h1 : ‖P.eval z₁‖ ≤ m₁ := le_trans (le_max_right _ _) (le_max_left _ _)
        dsimp only [r']; linarith
      have hz₂_lt_r' : ‖P.eval z₂‖ < r' := by
        have h1 : ‖P.eval z₂‖ ≤ m₁ := le_max_right _ _
        dsimp only [r']; linarith
      let w : unitInterval → ℂ := fun t => P.eval (γ t)
      have hw_gt : ∀ t : unitInterval, r₀ < ‖w t‖ := fun t => hγ_mem t
      have hw_pos : ∀ t : unitInterval, 0 < ‖w t‖ := fun t => lt_of_le_of_lt hr₀_nn (hw_gt t)
      have hw_ne : ∀ t : unitInterval, ‖w t‖ ≠ 0 := fun t => ne_of_gt (hw_pos t)
      let num : unitInterval × unitInterval → ℝ := fun p =>
        (1 - (p.1 : ℝ)) * ‖w p.2‖ + (p.1 : ℝ) * min ‖w p.2‖ r'
      let scale : unitInterval × unitInterval → ℝ := fun p => num p / ‖w p.2‖
      let H_val : unitInterval × unitInterval → ℂ := fun p => (scale p : ℂ) * w p.2
      have hnum_gt : ∀ p : unitInterval × unitInterval, r₀ < num p := by
        intro p
        have hmin_gt : r₀ < min ‖w p.2‖ r' := lt_min (hw_gt p.2) hr₀_lt_r'
        have hmin_le : min ‖w p.2‖ r' ≤ ‖w p.2‖ := min_le_left _ _
        have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        dsimp only [num]
        nlinarith
      have hH_norm : ∀ p : unitInterval × unitInterval, ‖H_val p‖ = num p := by
        intro p
        have hnum_pos : 0 < num p := lt_of_le_of_lt hr₀_nn (hnum_gt p)
        have hscale_nn : 0 ≤ scale p := div_nonneg (le_of_lt hnum_pos) (le_of_lt (hw_pos p.2))
        dsimp only [H_val, scale]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale_nn,
          div_mul_cancel₀ _ (hw_ne p.2)]
      have hH_mem : ∀ p : unitInterval × unitInterval, H_val p ∈ A := by
        intro p
        show r₀ < ‖H_val p‖
        rw [hH_norm p]
        exact hnum_gt p
      have hw_cont : Continuous w := P.continuous.comp γ.continuous
      have hw_norm_cont : Continuous (fun p : unitInterval × unitInterval => ‖w p.2‖) :=
        hw_cont.norm.comp continuous_snd
      have hs_cont : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hnum_cont : Continuous num :=
        ((continuous_const.sub hs_cont).mul hw_norm_cont).add
          (hs_cont.mul (hw_norm_cont.min continuous_const))
      have hscale_cont : Continuous scale := hnum_cont.div hw_norm_cont (fun p => hw_ne p.2)
      have hH_val_cont : Continuous H_val :=
        (Complex.continuous_ofReal.comp hscale_cont).mul (hw_cont.comp continuous_snd)
      let H : C(unitInterval × unitInterval, ↥A) :=
        ⟨fun p => ⟨H_val p, hH_mem p⟩, hH_val_cont.subtype_mk hH_mem⟩
      let f : C(unitInterval, ↥V) :=
        ⟨fun t => ⟨γ t, hγ_mem t⟩, γ.continuous.subtype_mk hγ_mem⟩
      have hH_0 : ∀ t : unitInterval, H (0, t) = A.restrictPreimage P.eval (f t) := by
        intro t
        apply Subtype.ext
        change H_val (0, t) = P.eval (γ t)
        dsimp only [H_val, scale, num]
        have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
        rw [h0, sub_zero, one_mul, zero_mul, add_zero, div_self (hw_ne t), Complex.ofReal_one,
          one_mul]
      let G : C(unitInterval × unitInterval, ↥V) := hcov.liftHomotopy H f hH_0
      have hG_lifts : (A.restrictPreimage P.eval) ∘ G = H := hcov.liftHomotopy_lifts H f hH_0
      have hG_zero : ∀ t : unitInterval, G (0, t) = f t := hcov.liftHomotopy_zero H f hH_0
      have hH_left : ∀ s : unitInterval, H_val (s, 0) = P.eval z₁ := by
        intro s
        have hw0 : w 0 = P.eval z₁ := by dsimp only [w]; rw [γ.source]
        have hmin0 : min ‖w 0‖ r' = ‖w 0‖ := min_eq_left (by rw [hw0]; exact le_of_lt hz₁_lt_r')
        dsimp only [H_val, scale, num]
        rw [hmin0]
        have hsum : (1 - (s : ℝ)) * ‖w 0‖ + (s : ℝ) * ‖w 0‖ = ‖w 0‖ := by ring
        rw [hsum, div_self (hw_ne 0), Complex.ofReal_one, one_mul, hw0]
      have hH_right : ∀ s : unitInterval, H_val (s, 1) = P.eval z₂ := by
        intro s
        have hw1 : w 1 = P.eval z₂ := by dsimp only [w]; rw [γ.target]
        have hmin1 : min ‖w 1‖ r' = ‖w 1‖ := min_eq_left (by rw [hw1]; exact le_of_lt hz₂_lt_r')
        dsimp only [H_val, scale, num]
        rw [hmin1]
        have hsum : (1 - (s : ℝ)) * ‖w 1‖ + (s : ℝ) * ‖w 1‖ = ‖w 1‖ := by ring
        rw [hsum, div_self (hw_ne 1), Complex.ofReal_one, one_mul, hw1]
      have hG10 : G (1, 0) = f 0 := by
        have hconst := hcov.const_of_comp
          (g := fun s : unitInterval => G (s, 0))
          (G.continuous.comp (continuous_id.prodMk continuous_const))
          (fun s s' => by
            apply Subtype.ext
            have hs : (A.restrictPreimage P.eval (G (s, 0))).1 = (H (s, 0)).1 :=
              congrArg Subtype.val (congrFun hG_lifts (s, 0))
            have hs' : (A.restrictPreimage P.eval (G (s', 0))).1 = (H (s', 0)).1 :=
              congrArg Subtype.val (congrFun hG_lifts (s', 0))
            rw [hs, hs']
            exact (hH_left s).trans (hH_left s').symm)
          1 0
        exact hconst.trans (hG_zero 0)
      have hG11 : G (1, 1) = f 1 := by
        have hconst := hcov.const_of_comp
          (g := fun s : unitInterval => G (s, 1))
          (G.continuous.comp (continuous_id.prodMk continuous_const))
          (fun s s' => by
            apply Subtype.ext
            have hs : (A.restrictPreimage P.eval (G (s, 1))).1 = (H (s, 1)).1 :=
              congrArg Subtype.val (congrFun hG_lifts (s, 1))
            have hs' : (A.restrictPreimage P.eval (G (s', 1))).1 = (H (s', 1)).1 :=
              congrArg Subtype.val (congrFun hG_lifts (s', 1))
            rw [hs, hs']
            exact (hH_right s).trans (hH_right s').symm)
          1 0
        exact hconst.trans (hG_zero 1)
      let γ_E : Path z₁ z₂ :=
        { toFun := fun t => (G (1, t)).1
          continuous_toFun :=
            continuous_subtype_val.comp (G.continuous.comp (continuous_const.prodMk continuous_id))
          source' := by
            have h := congrArg Subtype.val hG10
            exact h.trans γ.source
          target' := by
            have h := congrArg Subtype.val hG11
            exact h.trans γ.target }
      refine ⟨γ_E, fun t => ?_⟩
      have heval : P.eval (γ_E t) = H_val (1, t) :=
        congrArg Subtype.val (congrFun hG_lifts (1, t))
      have hnorm : ‖P.eval (γ_E t)‖ = min ‖w t‖ r' := by
        rw [heval, hH_norm (1, t)]
        dsimp only [num]
        have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
        rw [h1, sub_self, zero_mul, zero_add, one_mul]
      refine ⟨?_, ?_⟩
      · rw [hnorm]
        exact lt_min (hw_gt t) hr₀_lt_r'
      · rw [hnorm]
        exact lt_of_le_of_lt (min_le_right _ _) hr'_lt_r
  -- Step 4: Every connected component of `U` meets `E`, hence `U` is preconnected.
  obtain ⟨R_U, _, hR_U⟩ := ul3_poly_coercive hP r
  have hU_bdd : Bornology.IsBounded U := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R_U, fun z hz => ?_⟩
    by_contra hgt
    have hgt' : R_U < ‖z‖ := lt_of_not_ge hgt
    have hz' : ‖P.eval z‖ < r := hz
    linarith [hR_U z hgt']
  have hcomp_meets_E : ∀ z₀ ∈ U, (connectedComponentIn U z₀ ∩ E).Nonempty := by
    intro z₀ hz₀
    set C : Set ℂ := connectedComponentIn U z₀
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have hz₀C : z₀ ∈ C := mem_connectedComponentIn hz₀
    have hC_sub : C ⊆ U := connectedComponentIn_subset U z₀
    have hC_bdd : Bornology.IsBounded C := hU_bdd.subset hC_sub
    have hfront_ne : (frontier C).Nonempty := by
      by_contra hfront_empty
      have hfeq : frontier C = ∅ := Set.not_nonempty_iff_eq_empty.mp hfront_empty
      have hC_closed : IsClosed C := frontier_subset_iff_isClosed.mp (by rw [hfeq]; exact Set.empty_subset C)
      have hclopen : IsClopen C := ⟨hC_closed, hC_open⟩
      rcases isClopen_iff.mp hclopen with hC0 | hCuniv
      · rw [hC0] at hz₀C
        exact hz₀C
      · obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hC_bdd
        set z_out : ℂ := ((max B 0 + 1 : ℝ) : ℂ)
        have hle := hB z_out (by rw [hCuniv]; trivial)
        have hnorm_out : ‖z_out‖ = max B 0 + 1 := by
          dsimp only [z_out]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [le_max_right B 0])]
        linarith [le_max_left B 0]
    obtain ⟨z_b, hz_b⟩ := hfront_ne
    have hz_b_le : ‖P.eval z_b‖ ≤ r := by
      have hcl : IsClosed {z : ℂ | ‖P.eval z‖ ≤ r} :=
        isClosed_le P.continuous.norm continuous_const
      have hsub_cl : C ⊆ {z : ℂ | ‖P.eval z‖ ≤ r} :=
        fun z hz => show ‖P.eval z‖ ≤ r from le_of_lt (hC_sub hz)
      exact hcl.closure_subset_iff.mpr hsub_cl (frontier_subset_closure hz_b)
    have hz_b_not_lt : ¬ ‖P.eval z_b‖ < r := by
      intro hlt
      have hz_b_U : z_b ∈ U := hlt
      have hopen_b : IsOpen (connectedComponentIn U z_b) := hU_open.connectedComponentIn
      obtain ⟨v, hv_b, hvC⟩ :=
        mem_closure_iff.mp (frontier_subset_closure hz_b) (connectedComponentIn U z_b) hopen_b
          (mem_connectedComponentIn hz_b_U)
      have heq1 : connectedComponentIn U z_b = connectedComponentIn U v :=
        connectedComponentIn_eq hv_b
      have heq2 : C = connectedComponentIn U v := connectedComponentIn_eq hvC
      have hz_b_C : z_b ∈ C := by
        rw [heq2, ← heq1]
        exact mem_connectedComponentIn hz_b_U
      have hz_b_int : z_b ∈ interior C := by
        rw [hC_open.interior_eq]
        exact hz_b_C
      exact hz_b.2 hz_b_int
    have hz_b_eq : ‖P.eval z_b‖ = r := le_antisymm hz_b_le (le_of_not_gt hz_b_not_lt)
    have hz_b_V : z_b ∈ V := by
      show r₀ < ‖P.eval z_b‖
      rw [hz_b_eq]
      exact hr
    obtain ⟨z_e, hz_e_V, hz_e_C⟩ :=
      mem_closure_iff.mp (frontier_subset_closure hz_b) V hV_open hz_b_V
    exact ⟨z_e, hz_e_C, hz_e_V, hC_sub hz_e_C⟩
  have h0U : (0 : ℂ) ∈ U := by
    show ‖P.eval 0‖ < r
    rw [hP.eval_zero, norm_zero]
    exact lt_of_le_of_lt hr₀_nn hr
  have hEU : E ⊆ U := fun _ hz => hz.2
  have hU_eq : U = connectedComponentIn U 0 := by
    apply Set.Subset.antisymm _ (connectedComponentIn_subset U 0)
    intro z hz
    obtain ⟨e₀, he₀_C0, he₀_E⟩ := hcomp_meets_E 0 h0U
    obtain ⟨e₁, he₁_Cz, he₁_E⟩ := hcomp_meets_E z hz
    have hE_sub : E ⊆ connectedComponentIn U e₀ :=
      hE_pre.subset_connectedComponentIn he₀_E hEU
    have he₁_in : e₁ ∈ connectedComponentIn U e₀ := hE_sub he₁_E
    have h1 : connectedComponentIn U 0 = connectedComponentIn U e₀ :=
      connectedComponentIn_eq he₀_C0
    have h2 : connectedComponentIn U e₀ = connectedComponentIn U e₁ :=
      connectedComponentIn_eq he₁_in
    have h3 : connectedComponentIn U z = connectedComponentIn U e₁ :=
      connectedComponentIn_eq he₁_Cz
    rw [h1, h2, ← h3]
    exact mem_connectedComponentIn hz
  rw [hU_eq]
  exact isPreconnected_connectedComponentIn

/-! ### Part 2: Chebyshev Minimax Theorem & Lemniscate Capacity Bound -/

/-- Trigonometric evaluation identity for Chebyshev polynomials of the first kind:
    `(Polynomial.Chebyshev.T ℝ n).eval (Real.cos θ) = Real.cos (n * θ)`. -/
theorem chebyshev_T_eval_cos (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [Polynomial.Chebyshev.T_zero]
    | 1 =>
      simp [Polynomial.Chebyshev.T_one]
    | k + 2 =>
      have hcastZ : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hcastZ1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcastZ, Polynomial.Chebyshev.T_add_two ℝ (k : ℤ), ← hcastZ1]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h2 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      have h0 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by
        simp only [Nat.cast_add, Nat.cast_one]; ring
      rw [h2, h0, Real.cos_add, Real.cos_sub]
      ring

set_option maxHeartbeats 400000 in
/-- **Chebyshev's Minimax Theorem on `[0, L]`**:
    Every monic real polynomial `Q : Polynomial ℝ` of degree `n ≥ 1` satisfies
    `2 * (L / 4) ^ n ≤ |Q.eval t|` at some `t ∈ Set.Icc 0 L`. -/
theorem chebyshev_minimax_Icc {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L)
    (Q : Polynomial ℝ) (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = n) :
    ∃ t ∈ Set.Icc (0 : ℝ) L, 2 * (L / 4) ^ n ≤ |Q.eval t| := by
  classical
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  set c : ℝ := 2 * (L / 4) ^ n
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  set lin : Polynomial ℝ := Polynomial.C (2 / L) * Polynomial.X - 1
  have h2L_ne : (2 / L : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hlin_deg : lin.natDegree = 1 := by
    dsimp only [lin]
    rw [show (1 : Polynomial ℝ) = Polynomial.C (1 : ℝ) from Polynomial.C_1.symm,
      Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul h2L_ne, Polynomial.natDegree_X]
  have hlin_lc : lin.leadingCoeff = 2 / L := by
    rw [Polynomial.leadingCoeff, hlin_deg]
    dsimp only [lin]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_one]
    simp
  set T_star : Polynomial ℝ :=
    Polynomial.C c * (Polynomial.Chebyshev.T ℝ (n : ℤ)).comp lin
  have hT_comp_deg : ((Polynomial.Chebyshev.T ℝ (n : ℤ)).comp lin).natDegree = n := by
    rw [Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T, hlin_deg, mul_one,
      Int.natAbs_natCast]
  have hT_deg : T_star.natDegree = n := by
    dsimp only [T_star]
    rw [Polynomial.natDegree_C_mul hc_ne, hT_comp_deg]
  have hT_monic : T_star.Monic := by
    show T_star.leadingCoeff = 1
    dsimp only [T_star]
    rw [Polynomial.leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc_ne),
      Polynomial.leadingCoeff_comp (by omega : lin.natDegree ≠ 0),
      Polynomial.Chebyshev.leadingCoeff_T, Polynomial.Chebyshev.natDegree_T,
      Int.natAbs_natCast, hlin_lc]
    dsimp only [c]
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      have hn1 : (n - 1) + 1 = n := by omega
      conv_rhs => rw [← hn1, pow_succ']
    have hprod : (L / 4) * (2 / L) = 1 / 2 := by
      calc (L / 4) * (2 / L) = (L / L) * (2 / 4) := by ring
        _ = 1 * (2 / 4) := by rw [div_self hL_ne]
        _ = 1 / 2 := by norm_num
    calc 2 * (L / 4) ^ n * (2 ^ (n - 1) * (2 / L) ^ n)
        = (2 * (2 : ℝ) ^ (n - 1)) * ((L / 4) ^ n * (2 / L) ^ n) := by ring
      _ = (2 : ℝ) ^ n * ((L / 4) * (2 / L)) ^ n := by rw [h2pow, ← mul_pow]
      _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by rw [hprod]
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  by_contra hcontra
  have hQ_lt : ∀ x ∈ Set.Icc (0 : ℝ) L, |Q.eval x| < c := fun x hx =>
    lt_of_not_ge (fun hge => hcontra ⟨x, hx, hge⟩)
  set D : Polynomial ℝ := T_star - Q
  let t : ℕ → ℝ := fun k => (L / 2) * (1 + Real.cos ((k : ℝ) * Real.pi / (n : ℝ)))
  have ht_mem : ∀ k : ℕ, t k ∈ Set.Icc (0 : ℝ) L := fun k => by
    have hlo : -1 ≤ Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := Real.neg_one_le_cos _
    have hhi : Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ≤ 1 := Real.cos_le_one _
    dsimp only [t]
    constructor <;> nlinarith
  have ht_anti : ∀ a b : ℕ, a ≤ b → b ≤ n → t b ≤ t a := by
    intro a b hab hbn
    have ha_nn : 0 ≤ (a : ℝ) * Real.pi / (n : ℝ) := by
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have := Real.pi_pos
      positivity
    have hb_le : (b : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn_pos]
      have hbn' : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbn
      nlinarith [Real.pi_pos]
    have hab' : (a : ℝ) * Real.pi / (n : ℝ) ≤ (b : ℝ) * Real.pi / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (le_of_lt Real.pi_pos)
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi ha_nn hb_le hab'
    dsimp only [t]
    nlinarith
  have ht_strictAnti : ∀ k : Fin n, t (k.1 + 1) < t k.1 := by
    intro k
    have hθ₁_nn : 0 ≤ (k.1 : ℝ) * Real.pi / (n : ℝ) := by
      have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
      have := Real.pi_pos
      positivity
    have hθ₂_le : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn_pos]
      have hk1 : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith [Real.pi_pos]
    have hθ_lt : (k.1 : ℝ) * Real.pi / (n : ℝ) < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      apply div_lt_div_of_pos_right _ hn_pos
      have hk_lt : (k.1 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self k.1)
      exact mul_lt_mul_of_pos_right hk_lt Real.pi_pos
    have hcos :
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) <
          Real.cos ((k.1 : ℝ) * Real.pi / (n : ℝ)) :=
      Real.strictAntiOn_cos
        ⟨hθ₁_nn, le_trans (le_of_lt hθ_lt) hθ₂_le⟩
        ⟨le_trans hθ₁_nn (le_of_lt hθ_lt), hθ₂_le⟩
        hθ_lt
    dsimp only [t]
    nlinarith
  have hT_eval : ∀ k : ℕ, T_star.eval (t k) = (-1 : ℝ) ^ k * c := by
    intro k
    have hlin_eval : lin.eval (t k) = Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by
      dsimp only [lin, t]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      calc (2 / L) * ((L / 2) * (1 + Real.cos ((k : ℝ) * Real.pi / (n : ℝ)))) - 1
          = (L / L) * (1 + Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) - 1 := by ring
        _ = 1 * (1 + Real.cos ((k : ℝ) * Real.pi / (n : ℝ))) - 1 := by rw [div_self hL_ne]
        _ = Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) := by ring
    dsimp only [T_star]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hlin_eval,
      chebyshev_T_eval_cos]
    have hang : (n : ℝ) * ((k : ℝ) * Real.pi / (n : ℝ)) = (k : ℝ) * Real.pi :=
      mul_div_cancel₀ _ hn_ne
    rw [hang, Real.cos_nat_mul_pi k]
    ring
  have hD_even_pos : ∀ k : ℕ, Even k → 0 < D.eval (t k) := by
    intro k hk
    have hq := (abs_lt.mp (hQ_lt (t k) (ht_mem k))).2
    dsimp only [D]
    rw [Polynomial.eval_sub, hT_eval k, hk.neg_one_pow, one_mul]
    linarith
  have hD_odd_neg : ∀ k : ℕ, Odd k → D.eval (t k) < 0 := by
    intro k hk
    have hq := (abs_lt.mp (hQ_lt (t k) (ht_mem k))).1
    dsimp only [D]
    rw [Polynomial.eval_sub, hT_eval k, hk.neg_one_pow]
    linarith
  have hD_ne : D ≠ 0 := by
    intro h0
    have hpos := hD_even_pos 0 ⟨0, rfl⟩
    rw [h0, Polynomial.eval_zero] at hpos
    linarith
  have hD_deg_lt : D.natDegree < n := by
    have hle : D.natDegree ≤ n := by
      calc D.natDegree
          ≤ max T_star.natDegree Q.natDegree := Polynomial.natDegree_sub_le T_star Q
        _ = n := by rw [hT_deg, hQ_deg, max_self]
    have hne : D.natDegree ≠ n := by
      intro heq
      have hlc : D.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq]
        dsimp only [D]
        have hT_cn : T_star.coeff n = 1 := by
          rw [← hT_deg]
          exact hT_monic.leadingCoeff
        have hQ_cn : Q.coeff n = 1 := by
          rw [← hQ_deg]
          exact hQ_monic.leadingCoeff
        rw [Polynomial.coeff_sub, hT_cn, hQ_cn, sub_self]
      exact (Polynomial.leadingCoeff_ne_zero.mpr hD_ne) hlc
    omega
  have hex_root : ∀ k : Fin n, ∃ r ∈ Set.Ioo (t (k.1 + 1)) (t k.1), D.eval r = 0 := by
    intro k
    have hab : t (k.1 + 1) ≤ t k.1 := le_of_lt (ht_strictAnti k)
    rcases Nat.even_or_odd k.1 with hev | hodd
    · have hodd1 : Odd (k.1 + 1) := hev.add_one
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (D.eval (t (k.1 + 1))) (D.eval (t k.1)) :=
        ⟨hD_odd_neg (k.1 + 1) hodd1, hD_even_pos k.1 hev⟩
      exact intermediate_value_Ioo hab D.continuous.continuousOn h0_mem
    · have hev1 : Even (k.1 + 1) := hodd.add_one
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (D.eval (t k.1)) (D.eval (t (k.1 + 1))) :=
        ⟨hD_odd_neg k.1 hodd, hD_even_pos (k.1 + 1) hev1⟩
      exact intermediate_value_Ioo' hab D.continuous.continuousOn h0_mem
  let r_root : Fin n → ℝ := fun k => Classical.choose (hex_root k)
  have hr_mem : ∀ k : Fin n, r_root k ∈ Set.Ioo (t (k.1 + 1)) (t k.1) :=
    fun k => (Classical.choose_spec (hex_root k)).1
  have hr_eval : ∀ k : Fin n, D.eval (r_root k) = 0 :=
    fun k => (Classical.choose_spec (hex_root k)).2
  have hr_inj : Function.Injective r_root := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : t j.1 ≤ t (i.1 + 1) := ht_anti (i.1 + 1) j.1 (by omega) (by omega)
      have hri := (hr_mem i).1
      have hrj := (hr_mem j).2
      linarith
    · have h1 : t i.1 ≤ t (j.1 + 1) := ht_anti (j.1 + 1) i.1 (by omega) (by omega)
      have hri := (hr_mem i).2
      have hrj := (hr_mem j).1
      linarith
  have hsub : Finset.univ.image r_root ⊆ D.roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne]
    exact hr_eval k
  have hcard : n ≤ D.natDegree := by
    calc n = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = (Finset.univ.image r_root).card := (Finset.card_image_of_injective _ hr_inj).symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ D.roots.card := Multiset.toFinset_card_le D.roots
      _ ≤ D.natDegree := Polynomial.card_roots' D
  omega

private lemma ul3_coeff_prod_one_sub_C_mul_X {ι : Type*} (s : Finset ι) (w : ι → ℂ) :
    (∏ k ∈ s, (1 - Polynomial.C (w k) * Polynomial.X)).natDegree ≤ s.card ∧
    (∏ k ∈ s, (1 - Polynomial.C (w k) * Polynomial.X)).coeff s.card = ∏ k ∈ s, (-w k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ⟨hp_deg, hp_coeff⟩
    set p : Polynomial ℂ := ∏ k ∈ s, (1 - Polynomial.C (w k) * Polynomial.X)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hfac_deg : (1 - Polynomial.C (w a) * Polynomial.X).natDegree ≤ 1 := by
      calc (1 - Polynomial.C (w a) * Polynomial.X).natDegree
          ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.C (w a) * Polynomial.X).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ max 0 1 := by
            apply max_le_max
            · rw [Polynomial.natDegree_one]
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X])
        _ = 1 := by norm_num
    refine ⟨?_, ?_⟩
    · calc ((1 - Polynomial.C (w a) * Polynomial.X) * p).natDegree
          ≤ (1 - Polynomial.C (w a) * Polynomial.X).natDegree + p.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + s.card := Nat.add_le_add hfac_deg hp_deg
        _ = s.card + 1 := Nat.add_comm 1 s.card
    · have hsplit :
          (1 - Polynomial.C (w a) * Polynomial.X) * p =
            p - Polynomial.C (w a) * (Polynomial.X * p) := by ring
      rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp_deg), hp_coeff]
      ring

/-- Exact leading-coefficient modulus identity for a normalized Dual Smale polynomial:
    `‖P.leadingCoeff‖ = (1 / n) * ∏ k, ‖invCrit ζ k‖`. -/
theorem norm_leadingCoeff_eq_inv_n_mul_prod_invCrit
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    ‖P.leadingCoeff‖ = (1 / (n : ℝ)) * ∏ k : Fin (n - 1), ‖invCrit ζ k‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hP.hn; omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hcard : (Finset.univ : Finset (Fin (n - 1))).card = n - 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have h1 : (Polynomial.derivative P).coeff (n - 1) = P.leadingCoeff * (n : ℂ) := by
    rw [Polynomial.coeff_derivative]
    have hsucc : (n - 1) + 1 = n := by have := hP.hn; omega
    have hcoeff : P.coeff n = P.leadingCoeff := by
      rw [← hP.deg_eq]
      rfl
    have hcast : (((n - 1 : ℕ) : ℂ) + 1) = (n : ℂ) := by
      have : ((n - 1 + 1 : ℕ) : ℂ) = (n : ℂ) := by rw [hsucc]
      simpa only [Nat.cast_add, Nat.cast_one] using this
    rw [hsucc, hcoeff, hcast]
  have h2 :
      (Polynomial.derivative P).coeff (n - 1) = ∏ k : Fin (n - 1), (-invCrit ζ k) := by
    rw [hP.deriv_eq_prod]
    have h := (ul3_coeff_prod_one_sub_C_mul_X Finset.univ (invCrit ζ)).2
    rw [hcard] at h
    exact h
  have heq : P.leadingCoeff * (n : ℂ) = ∏ k : Fin (n - 1), (-invCrit ζ k) := h1.symm.trans h2
  have hnorm : ‖P.leadingCoeff‖ * (n : ℝ) = ∏ k : Fin (n - 1), ‖invCrit ζ k‖ := by
    have h := congrArg norm heq
    rw [norm_mul, Complex.norm_natCast, norm_prod] at h
    have hprod :
        ∏ k : Fin (n - 1), ‖-invCrit ζ k‖ = ∏ k : Fin (n - 1), ‖invCrit ζ k‖ := by
      apply Finset.prod_congr rfl
      intro k _
      exact norm_neg _
    rw [hprod] at h
    exact h
  calc ‖P.leadingCoeff‖
      = (‖P.leadingCoeff‖ * (n : ℝ)) / (n : ℝ) := (mul_div_cancel_right₀ _ hn_ne).symm
    _ = (∏ k : Fin (n - 1), ‖invCrit ζ k‖) / (n : ℝ) := by rw [hnorm]
    _ = (1 / (n : ℝ)) * ∏ k : Fin (n - 1), ‖invCrit ζ k‖ := by ring

private lemma ul3_monic_and_natDegree_multiset_prod_X_sub_C (s : Multiset ℝ) :
    (s.map fun r : ℝ => Polynomial.X - Polynomial.C r).prod.Monic ∧
    (s.map fun r : ℝ => Polynomial.X - Polynomial.C r).prod.natDegree = s.card := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ⟨hm, hd⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have ha : (Polynomial.X - Polynomial.C a : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C a
    have ha_deg : (Polynomial.X - Polynomial.C a : Polynomial ℝ).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C a
    refine ⟨ha.mul hm, ?_⟩
    rw [Polynomial.natDegree_mul ha.ne_zero hm.ne_zero, ha_deg, hd]
    omega

private lemma ul3_abs_multiset_prod_sub_norm_le (s : Multiset ℂ) (z : ℂ) :
    |(s.map fun α : ℂ => ‖z‖ - ‖α‖).prod| ≤ ‖(s.map fun α : ℂ => z - α).prod‖ := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a s ih
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      abs_mul, norm_mul]
    exact mul_le_mul (abs_norm_sub_norm_le z a) ih (abs_nonneg _) (norm_nonneg _)

/-- **Unconditional Lemniscate Capacity Bound**:
    For every normalized Dual Smale polynomial `P : Polynomial ℂ`,
      `(maxCritNorm / (n * maxCritVal)) * ∏ k, (‖invCrit ζ k‖ * maxCritNorm) ≤ 4 ^ n`. -/
theorem capacity_le_unconditional
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    (maxCritNorm n hP.hn ζ / ((n : ℝ) * maxCritVal P n hP.hn ζ)) *
      ∏ k : Fin (n - 1), (‖invCrit ζ k‖ * maxCritNorm n hP.hn ζ) ≤ (4 : ℝ) ^ n := by
  set L : ℝ := maxCritNorm n hP.hn ζ
  set r₀ : ℝ := maxCritVal P n hP.hn ζ
  have hL_pos : 0 < L := maxCritNorm_pos hP
  have huniv :=
    principal_univalence_maxCritVal_ge hP (fun r hr => sublevel_preconnected_unconditional hP hr)
  have hr₀_pos : 0 < r₀ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (principalDiskRadius_pos hP.hn ζ)) huniv.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hP.hn; omega)
  -- Step 1: Construct the radial projection polynomial `Q_rad`.
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard_roots : P.roots.card = n := by
    rw [← hsplit.natDegree_eq_card_roots, hP.deg_eq]
  set sR : Multiset ℝ := P.roots.map norm
  set Q_rad : Polynomial ℝ := (sR.map fun t : ℝ => Polynomial.X - Polynomial.C t).prod
  have hQ_info := ul3_monic_and_natDegree_multiset_prod_X_sub_C sR
  have hQ_monic : Q_rad.Monic := hQ_info.1
  have hQ_deg : Q_rad.natDegree = n := by
    rw [hQ_info.2]
    dsimp only [sR]
    rw [Multiset.card_map, hcard_roots]
  have hQ_le_eval : ∀ z : ℂ, ‖P.leadingCoeff‖ * |Q_rad.eval ‖z‖| ≤ ‖P.eval z‖ := by
    intro z
    have hQ_eval : Q_rad.eval ‖z‖ = (P.roots.map fun α : ℂ => ‖z‖ - ‖α‖).prod := by
      dsimp only [Q_rad, sR]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro α _
      simp
    rw [hQ_eval, hsplit.eval_eq_prod_roots z, norm_mul]
    exact mul_le_mul_of_nonneg_left (ul3_abs_multiset_prod_sub_norm_le P.roots z) (norm_nonneg _)
  -- Step 2: Apply `sublevel_preconnected_unconditional` and `chebyshev_minimax_Icc` for all `r > r₀`.
  obtain ⟨k_max, hk_max⟩ :=
    ul3_finMaxOfPos_exists_eq (by have := hP.hn; omega : 1 ≤ n - 1)
      (fun k : Fin (n - 1) => ‖ζ k‖)
  have hL_eq : L = ‖ζ k_max‖ := hk_max
  have hbound_lt : ∀ r : ℝ, r₀ < r → ‖P.leadingCoeff‖ * (2 * (L / 4) ^ n) < r := by
    intro r hr
    set U : Set ℂ := {z : ℂ | ‖P.eval z‖ < r}
    have hU_pre : IsPreconnected U := sublevel_preconnected_unconditional hP hr
    have h0U : (0 : ℂ) ∈ U := by
      show ‖P.eval 0‖ < r
      rw [hP.eval_zero, norm_zero]
      exact lt_trans hr₀_pos hr
    have hkU : ζ k_max ∈ U := by
      show ‖P.eval (ζ k_max)‖ < r
      exact lt_of_le_of_lt (norm_eval_crit_le_maxCritVal P n hP.hn ζ k_max) hr
    have hIcc_sub : Set.Icc (0 : ℝ) L ⊆ norm '' U := by
      have himg : IsPreconnected (norm '' U) := hU_pre.image norm continuous_norm.continuousOn
      have h0_img : (0 : ℝ) ∈ norm '' U := ⟨0, h0U, norm_zero⟩
      have hL_img : L ∈ norm '' U := ⟨ζ k_max, hkU, hL_eq.symm⟩
      exact himg.Icc_subset h0_img hL_img
    obtain ⟨t, ht_Icc, ht_ge⟩ :=
      chebyshev_minimax_Icc (by have := hP.hn; omega) hL_pos Q_rad hQ_monic hQ_deg
    obtain ⟨z, hzU, hz_norm⟩ := hIcc_sub ht_Icc
    calc ‖P.leadingCoeff‖ * (2 * (L / 4) ^ n)
        ≤ ‖P.leadingCoeff‖ * |Q_rad.eval t| :=
          mul_le_mul_of_nonneg_left ht_ge (norm_nonneg _)
      _ = ‖P.leadingCoeff‖ * |Q_rad.eval ‖z‖| := by rw [hz_norm]
      _ ≤ ‖P.eval z‖ := hQ_le_eval z
      _ < r := hzU
  have hbound_le : ‖P.leadingCoeff‖ * (2 * (L / 4) ^ n) ≤ r₀ := by
    by_contra hgt
    have hgt' : r₀ < ‖P.leadingCoeff‖ * (2 * (L / 4) ^ n) := lt_of_not_ge hgt
    set r_mid : ℝ := (r₀ + ‖P.leadingCoeff‖ * (2 * (L / 4) ^ n)) / 2
    have hr_mid_gt : r₀ < r_mid := by dsimp only [r_mid]; linarith
    have hlt := hbound_lt r_mid hr_mid_gt
    dsimp only [r_mid] at hlt
    linarith
  -- Step 3: Substitute `‖P.leadingCoeff‖` and rearrange into the capacity inequality.
  have hlc := norm_leadingCoeff_eq_inv_n_mul_prod_invCrit hP
  have hprod_factor :
      ∏ k : Fin (n - 1), (‖invCrit ζ k‖ * L) =
        (∏ k : Fin (n - 1), ‖invCrit ζ k‖) * L ^ (n - 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL_pow : L * L ^ (n - 1) = L ^ n := by
    have hn1 : (n - 1) + 1 = n := by have := hP.hn; omega
    conv_rhs => rw [← hn1, pow_succ']
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h4n_ne : (4 : ℝ) ^ n ≠ 0 := ne_of_gt h4n_pos
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlhs_eq :
      (L / ((n : ℝ) * r₀)) * ∏ k : Fin (n - 1), (‖invCrit ζ k‖ * L) =
        (‖P.leadingCoeff‖ * (2 * (L / 4) ^ n)) * ((4 : ℝ) ^ n / (2 * r₀)) := by
    rw [hprod_factor, hlc, div_pow]
    have hL_assoc :
        (L / ((n : ℝ) * r₀)) * ((∏ k : Fin (n - 1), ‖invCrit ζ k‖) * L ^ (n - 1)) =
          ((∏ k : Fin (n - 1), ‖invCrit ζ k‖) * (L * L ^ (n - 1))) / ((n : ℝ) * r₀) := by
      ring
    rw [hL_assoc, hL_pow]
    field_simp [hn_ne, hr₀_ne, h4n_ne]
    all_goals ring
  have hhalf :
      (‖P.leadingCoeff‖ * (2 * (L / 4) ^ n)) * ((4 : ℝ) ^ n / (2 * r₀)) ≤ (4 : ℝ) ^ n / 2 := by
    have hfac_nn : 0 ≤ (4 : ℝ) ^ n / (2 * r₀) := by positivity
    calc (‖P.leadingCoeff‖ * (2 * (L / 4) ^ n)) * ((4 : ℝ) ^ n / (2 * r₀))
        ≤ r₀ * ((4 : ℝ) ^ n / (2 * r₀)) := mul_le_mul_of_nonneg_right hbound_le hfac_nn
      _ = (4 : ℝ) ^ n / 2 := by
          field_simp [hr₀_ne]
          all_goals ring
  rw [hlhs_eq]
  linarith

/-! ### Part 3: Unconditional Lock 3 & Main Theorem 1 Exports -/

/-- **Unconditional Discharge of `LemniscateConnectedAndCapacity`**:
    Every normalized Dual Smale polynomial `P : Polynomial ℂ` unconditionally satisfies both
    super-critical sublevel connectedness and the lemniscate capacity bound. -/
theorem lemniscateConnectedAndCapacity_unconditional
    {P : Polynomial ℂ} {n : ℕ} {ζ : Fin (n - 1) → ℂ}
    (hP : IsNormalizedDualSmalePoly P n ζ) :
    LemniscateConnectedAndCapacity P n hP.hn ζ :=
  ⟨fun _ hr => sublevel_preconnected_unconditional hP hr, capacity_le_unconditional hP⟩

/-- **Unconditional Sharp Main Theorem 4 (Lock 3) for `P : Polynomial ℂ`**:
    With zero analytic hypotheses, every normalized Dual Smale polynomial `P : Polynomial ℂ`
    satisfies
      `4 ^ (-n / (K + 1)) * ((δ * n / (10 * (n - 1))) * principalUnivalenceScale n (invCrit ζ)) ^ (K / (K + 1))
        ≤ dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_main_theorem4_unconditional_poly_sharp
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (hδ_nn : 0 ≤ δ)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      ((δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
        principalUnivalenceScale n (invCrit ζ)) ^ ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
      dualSmaleMaxPoly P n hP.hn ζ :=
  lock3_main_theorem4_from_lemniscate_poly_sharp hP hδ_nn
    (lemniscateConnectedAndCapacity_unconditional hP) hK

/-- **Unconditional Main Theorem 4 (Lock 3) for `P : Polynomial ℂ`**:
    With zero analytic hypotheses, every normalized Dual Smale polynomial `P : Polynomial ℂ`
    satisfies
      `4 ^ (-n / (K + 1)) * ((δ * n / (10 * (n - 1))) * min (‖meanW‖⁻¹) √(6 (n - 1))) ^ (K / (K + 1))
        ≤ dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_main_theorem4_unconditional_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ) (hδ_nn : 0 ≤ δ)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K) :
    (4 : ℝ) ^ (-(n : ℝ) / ((K + 1 : ℕ) : ℝ)) *
      ((δ * (n : ℝ) / (10 * ((n - 1 : ℕ) : ℝ))) *
        min (‖meanW (n - 1) (invCrit ζ)‖⁻¹) (Real.sqrt (6 * ((n - 1 : ℕ) : ℝ)))) ^
        ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤
      dualSmaleMaxPoly P n hP.hn ζ :=
  lock3_main_theorem4_from_lemniscate_poly hP hδ_nn
    (lemniscateConnectedAndCapacity_unconditional hP) hK

/-- **Unconditional Lock 3 Closure (`1 < dualSmaleMaxPoly P`)**:
    With zero analytic hypotheses, under non-origin-collapsing `η * (n - 1) ≤ K`,
    small empirical mean `‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Main4 δ η`, and
    `nLock3Main4 δ η ≤ n`, every normalized Dual Smale polynomial `P : Polynomial ℂ`
    satisfies `1 < dualSmaleMaxPoly P n hP.hn ζ`. -/
theorem lock3_strict_gt_one_unconditional_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ η : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hmean : ‖meanW (n - 1) (invCrit ζ)‖ ≤ 1 / r0Main4 δ η)
    (hn_ge : nLock3Main4 δ η ≤ (n : ℝ)) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  lock3_strict_gt_one_from_lemniscate_poly hP hδ_pos hη_pos
    (lemniscateConnectedAndCapacity_unconditional hP) hK hη hmean hn_ge

/-- **Main Theorem 1 for `P : Polynomial ℂ` with Unconditional Lock 2 and Unconditional Lock 3**:
    For any normalized non-extremal Dual Smale polynomial `P : Polynomial ℂ` with
    `η * (n - 1) ≤ #{k : δ ≤ ‖(ζ k)⁻¹‖}` and `n` above the combined effective threshold:
      - Lock 2 (`V ≤ 55 / 100`) is proved unconditionally in Lean 4 (Module 28);
      - Lock 3 (`‖meanW‖ ≤ 1 / r0Main4 δ η`) is proved unconditionally in Lean 4 (this module);
      - Lock 1 (`1 / r0Main4 δ η < ‖meanW‖`, `55 / 100 < V`) takes `Lock1PotentialAndTailInput`
        as its sole remaining analytic input. -/
theorem main_theorem_1_unconditional_lock2_lock3_poly
    {P : Polynomial ℂ} {n K : ℕ} {ζ : Fin (n - 1) → ℂ} {δ η c_star Δ_tilde N_ref : ℝ}
    (hP : IsNormalizedDualSmalePoly P n ζ)
    (hnonext : 0 < varAbs (n - 1) (invCrit ζ))
    (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (hK : (Finset.univ.filter (fun k : Fin (n - 1) => δ ≤ ‖invCrit ζ k‖)).card = K)
    (hη : η * ((n - 1 : ℕ) : ℝ) ≤ (K : ℝ))
    (hc_pos : 0 < c_star) (hΔ_pos : 0 < Δ_tilde)
    (hΔ_small : r0Main4 δ η ^ 2 * Δ_tilde ≤ 1 / 500)
    (hNref_antitone : 2 / ((999 / 1000 : ℝ) * c_star) ≤ N_ref)
    (hNref_exp : nLock1ExpWave10 (r0Main4 δ η) c_star Δ_tilde N_ref ≤ N_ref)
    (hn_ge :
      max (nLock3Main4 δ η)
        (max (nLock2Wave10 (r0Main4 δ η))
          (max (nLock1AlgWave10 (r0Main4 δ η) Δ_tilde) N_ref)) ≤ (n : ℝ))
    (hL1 : Lock1PotentialAndTailInput P n hP.hn ζ (r0Main4 δ η) c_star Δ_tilde) :
    1 < dualSmaleMaxPoly P n hP.hn ζ :=
  main_theorem_1_noncircular_lemniscate_poly hP hnonext hδ_pos hη_pos hK hη
    hc_pos hΔ_pos hΔ_small hNref_antitone hNref_exp hn_ge
    (lemniscateConnectedAndCapacity_unconditional hP) hL1

end DualSmaleAsymptotic
