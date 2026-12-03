/-
  DualSmaleAsymptotic/CesaroFejerHalfDisk.lean

  Exact combinatorial identities and boundary positivity for the All-n, All-K
  Coinciding Half-Disk Theorem (Theorem 6.4(4)):
    1. Exact Single & Double Hockey-Stick Identities:
         for all `N K j : ℕ` with `2 ≤ K` and `j ≤ N`,
           `Nat.choose (N + K - j) K =
              ∑ M ∈ Finset.Icc j N, Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j)`.
    2. Exact Weight Sum Identity (for `2 ≤ K`):
           `∑ M ∈ Finset.range (N + 1), Nat.choose (N - M + K - 2) (K - 2) * (M + 1) =
              Nat.choose (N + K) K`.
    3. Exact Fejér Polynomial Representation of `oneOutlierF (M + 2) u` and Exact
       Cesàro–Fejér Convex Combination Representation of `coincidingQ0 K N u`.
    4. All-n, All-K Coinciding Half-Disk Theorem (Theorem 6.4(4)):
         for every `K ≥ 1`, `N ≥ 1`, and every `u ∈ ∂B(1/2, 1/2) \ {0, 1}`,
           `1 < (coincidingQ0 K N u).re`.
-/

import DualSmaleAsymptotic.OriginCornerAlgebra
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators
open Complex

namespace DualSmaleAsymptotic

/-! ### Part 1: Exact Hockey-Stick & Weight Sum Identities -/

/-- Reversed single hockey-stick identity:
    `choose (d + k + 1) (k + 1) = ∑ m ∈ range (d + 1), choose (d - m + k) k`. -/
lemma single_hockey_stick_rev :
    ∀ (d k : ℕ), Nat.choose (d + k + 1) (k + 1) =
      ∑ m ∈ Finset.range (d + 1), Nat.choose (d - m + k) k := by
  intro d
  induction d with
  | zero =>
    intro k
    simp [Nat.choose_self]
  | succ d ih =>
    intro k
    rw [Finset.sum_range_succ']
    have hcongr : ∑ m ∈ Finset.range (d + 1), Nat.choose (d + 1 - (m + 1) + k) k =
        ∑ m ∈ Finset.range (d + 1), Nat.choose (d - m + k) k := by
      apply Finset.sum_congr rfl
      intro m _
      congr 1
      omega
    rw [hcongr, ← ih k]
    have harg1 : d + 1 + k + 1 = (d + k + 1) + 1 := by omega
    have harg2 : d + 1 - 0 + k = d + k + 1 := by omega
    rw [harg1, harg2, Nat.choose_succ_succ]
    omega

/-- Reversed double hockey-stick identity:
    `choose (d + k + 2) (k + 2) = ∑ m ∈ range (d + 1), choose (d - m + k) k * (m + 1)`. -/
lemma double_hockey_stick_rev :
    ∀ (d k : ℕ), Nat.choose (d + k + 2) (k + 2) =
      ∑ m ∈ Finset.range (d + 1), Nat.choose (d - m + k) k * (m + 1) := by
  intro d
  induction d with
  | zero =>
    intro k
    simp [Nat.choose_self]
  | succ d ih =>
    intro k
    rw [Finset.sum_range_succ']
    have hcongr : ∑ m ∈ Finset.range (d + 1), Nat.choose (d + 1 - (m + 1) + k) k * (m + 1 + 1) =
        ∑ m ∈ Finset.range (d + 1),
          (Nat.choose (d - m + k) k * (m + 1) + Nat.choose (d - m + k) k) := by
      apply Finset.sum_congr rfl
      intro m _
      have hsub : d + 1 - (m + 1) + k = d - m + k := by omega
      rw [hsub]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← ih k, ← single_hockey_stick_rev d k]
    have harg0 : d + 1 - 0 + k = d + k + 1 := by omega
    have harg1 : d + 1 + k + 2 = (d + k + 2) + 1 := by omega
    have hstep1 : Nat.choose (d + k + 1) (k + 1) + Nat.choose (d + k + 1) k =
        Nat.choose (d + k + 2) (k + 1) := by
      rw [show d + k + 2 = (d + k + 1) + 1 by omega, Nat.choose_succ_succ]
      omega
    have hstep2 : Nat.choose (d + k + 2) (k + 2) + Nat.choose (d + k + 2) (k + 1) =
        Nat.choose ((d + k + 2) + 1) (k + 2) := by
      rw [Nat.choose_succ_succ]
      omega
    rw [harg0, harg1, mul_one]
    omega

/-- **Exact Hockey-Stick Identity** (Theorem 6.4(4)):
    For all `N K j : ℕ` with `2 ≤ K` and `j ≤ N`,
      `Nat.choose (N + K - j) K =
         ∑ M ∈ Finset.Icc j N, Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j)`. -/
theorem hockey_stick_identity (N K j : ℕ) (hK : 2 ≤ K) (hj : j ≤ N) :
    Nat.choose (N + K - j) K =
      ∑ M ∈ Finset.Icc j N, Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j) := by
  have hbase := double_hockey_stick_rev (N - j) (K - 2)
  have hlhs1 : N - j + (K - 2) + 2 = N + K - j := by omega
  have hlhs2 : K - 2 + 2 = K := by omega
  rw [hlhs1, hlhs2] at hbase
  rw [hbase]
  refine Finset.sum_bij (fun m _ => m + j) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc]
    omega
  · intro m₁ _ m₂ _ heq
    omega
  · intro M hM
    rw [Finset.mem_Icc] at hM
    exact ⟨M - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m hm
    rw [Finset.mem_range] at hm
    have ha : N - j - m + (K - 2) = N - (m + j) + K - 2 := by omega
    have hb : m + 1 = m + j + 1 - j := by omega
    rw [ha, hb]

/-- **Exact Weight Sum Identity** (for `2 ≤ K`):
    `∑ M ∈ Finset.range (N + 1), Nat.choose (N - M + K - 2) (K - 2) * (M + 1) = Nat.choose (N + K) K`. -/
theorem cesaro_weight_sum_identity (N K : ℕ) (hK : 2 ≤ K) :
    ∑ M ∈ Finset.range (N + 1), Nat.choose (N - M + K - 2) (K - 2) * (M + 1) =
      Nat.choose (N + K) K := by
  have h := hockey_stick_identity N K 0 hK (Nat.zero_le N)
  have hset : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext M
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hset] at h
  simpa using h.symm

/-! ### Part 2: Coinciding Quotient & Cesàro–Fejér Convex Combination -/

/-- Normalized coinciding-outlier quotient polynomial `n * Q_0(K, N; 1 - u)` as a function of
    `u = 1 - z`:
      `coincidingQ0 K N u = ∑ j ∈ range (N + 1), (choose (N + K - j) K / choose (N + K) K) * u ^ j`. -/
noncomputable def coincidingQ0 (K N : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1),
    (((Nat.choose (N + K - j) K : ℝ) / (Nat.choose (N + K) K : ℝ)) : ℂ) * u ^ j

/-- Cesàro–Fejér convex combination weight `w_{K,N}(M) = choose(N - M + K - 2, K - 2) * (M + 1) / choose(N + K, K)`. -/
noncomputable def cesaroWeight (K N M : ℕ) : ℝ :=
  ((Nat.choose (N - M + K - 2) (K - 2) * (M + 1) : ℕ) : ℝ) / (Nat.choose (N + K) K : ℝ)

lemma cesaroWeight_pos {K N M : ℕ} (hK : 2 ≤ K) (hMN : M ≤ N) :
    0 < cesaroWeight K N M := by
  unfold cesaroWeight
  have hnum : 0 < Nat.choose (N - M + K - 2) (K - 2) * (M + 1) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.succ_pos M)
  have hden : 0 < Nat.choose (N + K) K := Nat.choose_pos (by omega)
  exact div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)

lemma cesaroWeight_sum_eq_one {K N : ℕ} (hK : 2 ≤ K) :
    ∑ M ∈ Finset.range (N + 1), cesaroWeight K N M = 1 := by
  unfold cesaroWeight
  rw [← Finset.sum_div]
  have hcast : ∑ M ∈ Finset.range (N + 1),
      ((Nat.choose (N - M + K - 2) (K - 2) * (M + 1) : ℕ) : ℝ) =
      ((∑ M ∈ Finset.range (N + 1),
        Nat.choose (N - M + K - 2) (K - 2) * (M + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  rw [hcast, cesaro_weight_sum_identity N K hK]
  have hden_ne : (Nat.choose (N + K) K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  exact div_self hden_ne

/-- Polynomial identity relating the Fejér sum to `oneOutlierF (M + 2) u`:
    `(1 - u) ^ 2 * ∑ j ∈ range (M + 1), (M + 1 - j) * u ^ j = (M + 2) * (1 - u) - 1 + u ^ (M + 2)`. -/
private lemma fejer_poly_mul_sq (M : ℕ) (u : ℂ) :
    (1 - u) ^ 2 * ∑ j ∈ Finset.range (M + 1), ((M + 1 - j : ℕ) : ℂ) * u ^ j =
      ((M + 2 : ℕ) : ℂ) * (1 - u) - 1 + u ^ (M + 2) := by
  induction M with
  | zero =>
    simp
    ring
  | succ M ih =>
    have hsplit : ∑ j ∈ Finset.range (M + 2), ((M + 2 - j : ℕ) : ℂ) * u ^ j =
        (∑ j ∈ Finset.range (M + 1), ((M + 1 - j : ℕ) : ℂ) * u ^ j) +
        ∑ j ∈ Finset.range (M + 2), u ^ j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j => u ^ j)]
      have hdiff : ∑ j ∈ Finset.range (M + 1), ((M + 2 - j : ℕ) : ℂ) * u ^ j =
          (∑ j ∈ Finset.range (M + 1), ((M + 1 - j : ℕ) : ℂ) * u ^ j) +
          ∑ j ∈ Finset.range (M + 1), u ^ j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hnat : M + 2 - j = (M + 1 - j) + 1 := by omega
        rw [hnat, Nat.cast_add, Nat.cast_one]
        ring
      rw [hdiff]
      have hlast : M + 2 - (M + 1) = 1 := by omega
      rw [hlast, Nat.cast_one, one_mul]
      ring
    have hgeom : (1 - u) * ∑ j ∈ Finset.range (M + 2), u ^ j = 1 - u ^ (M + 2) := by
      have hg := geom_sum_mul u (M + 2)
      have hneg : (1 - u) * ∑ j ∈ Finset.range (M + 2), u ^ j =
          -((∑ j ∈ Finset.range (M + 2), u ^ j) * (u - 1)) := by ring
      rw [hneg, hg]
      ring
    rw [hsplit, mul_add, ih]
    have hterm2 : (1 - u) ^ 2 * ∑ j ∈ Finset.range (M + 2), u ^ j = (1 - u) * (1 - u ^ (M + 2)) := by
      calc (1 - u) ^ 2 * ∑ j ∈ Finset.range (M + 2), u ^ j
          = (1 - u) * ((1 - u) * ∑ j ∈ Finset.range (M + 2), u ^ j) := by ring
        _ = (1 - u) * (1 - u ^ (M + 2)) := by rw [hgeom]
    rw [hterm2, show M + 1 + 2 = (M + 2) + 1 by omega, pow_succ]
    push_cast
    ring

/-- Exact Fejér polynomial formula for `oneOutlierF (M + 2) u` (`u ≠ 1`):
    `oneOutlierF (M + 2) u = ∑ j ∈ range (M + 1), ((M + 1 - j) / (M + 1)) * u ^ j`. -/
theorem oneOutlierF_eq_fejer_poly (M : ℕ) {u : ℂ} (hu1 : u ≠ 1) :
    oneOutlierF (M + 2) u =
      ∑ j ∈ Finset.range (M + 1),
        ((((M + 1 - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) : ℂ) * u ^ j := by
  have hm_ne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have h1u_ne : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hu1.symm)
  have hden_ne : ((M + 1 : ℕ) : ℂ) * (1 - u) ^ 2 ≠ 0 := mul_ne_zero hm_ne h1u_ne
  unfold oneOutlierF
  have hsub : M + 2 - 1 = M + 1 := by omega
  rw [hsub]
  rw [div_eq_iff hden_ne]
  have hrhs : (∑ j ∈ Finset.range (M + 1),
        ((((M + 1 - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) : ℂ) * u ^ j) *
      (((M + 1 : ℕ) : ℂ) * (1 - u) ^ 2) =
      (1 - u) ^ 2 * ∑ j ∈ Finset.range (M + 1), ((M + 1 - j : ℕ) : ℂ) * u ^ j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hmul : (((M + 1 - j : ℕ) : ℂ) / ((M + 1 : ℕ) : ℂ) * u ^ j) *
        (((M + 1 : ℕ) : ℂ) * (1 - u) ^ 2) =
        (((M + 1 - j : ℕ) : ℂ) / ((M + 1 : ℕ) : ℂ) * ((M + 1 : ℕ) : ℂ)) *
          ((1 - u) ^ 2 * u ^ j) := by ring
    rw [hmul, div_mul_cancel₀ _ hm_ne]
    ring
  rw [hrhs, fejer_poly_mul_sq]

/-- For `M = 0`, `oneOutlierF 2 u = 1` whenever `u ≠ 1`. -/
lemma oneOutlierF_two_eq_one {u : ℂ} (hu1 : u ≠ 1) : oneOutlierF 2 u = 1 := by
  rw [oneOutlierF_eq_fejer_poly 0 hu1]
  simp

/-- For `K = 1`, `coincidingQ0 1 N u = oneOutlierF (N + 2) u` whenever `u ≠ 1`. -/
theorem coincidingQ0_one_eq_oneOutlierF (N : ℕ) {u : ℂ} (hu1 : u ≠ 1) :
    coincidingQ0 1 N u = oneOutlierF (N + 2) u := by
  rw [oneOutlierF_eq_fejer_poly N hu1]
  unfold coincidingQ0
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.choose_one_right, Nat.choose_one_right]

/-- Triangle sum interchange:
    `∑ M ∈ range (N + 1), ∑ j ∈ range (M + 1), f M j = ∑ j ∈ range (N + 1), ∑ M ∈ Icc j N, f M j`. -/
private lemma sum_range_triangle_comm {β : Type*} [AddCommMonoid β] (N : ℕ) (f : ℕ → ℕ → β) :
    ∑ M ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (M + 1), f M j =
      ∑ j ∈ Finset.range (N + 1), ∑ M ∈ Finset.Icc j N, f M j := by
  have h1 : ∀ M ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (M + 1), f M j =
      ∑ j ∈ Finset.range (N + 1), if j ≤ M then f M j else 0 := by
    intro M hM
    rw [Finset.mem_range] at hM
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h2 : ∀ j ∈ Finset.range (N + 1),
      ∑ M ∈ Finset.range (N + 1), (if j ≤ M then f M j else 0) =
      ∑ M ∈ Finset.Icc j N, f M j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter]
    congr 1
    ext M
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl h2

/-- **Exact Cesàro–Fejér Convex Combination Identity** (Theorem 6.4(4), `K ≥ 2`):
    For all `K ≥ 2`, `N : ℕ`, and `u ≠ 1`,
      `coincidingQ0 K N u = ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * oneOutlierF (M + 2) u`. -/
theorem coincidingQ0_eq_cesaro_convex_comb {K : ℕ} (hK : 2 ≤ K) (N : ℕ) {u : ℂ} (hu1 : u ≠ 1) :
    coincidingQ0 K N u =
      ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * oneOutlierF (M + 2) u := by
  symm
  have hstep1 : ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * oneOutlierF (M + 2) u =
      ∑ M ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (M + 1),
        (((Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j) : ℕ) : ℝ) /
          (Nat.choose (N + K) K : ℝ) : ℂ) * u ^ j := by
    apply Finset.sum_congr rfl
    intro M _
    rw [oneOutlierF_eq_fejer_poly M hu1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold cesaroWeight
    have hreal :
        (((Nat.choose (N - M + K - 2) (K - 2) * (M + 1) : ℕ) : ℝ) / (Nat.choose (N + K) K : ℝ)) *
          (((M + 1 - j : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
        ((Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j) : ℕ) : ℝ) /
          (Nat.choose (N + K) K : ℝ) := by
      push_cast
      have h1 :
          ((Nat.choose (N - M + K - 2) (K - 2) : ℝ) * ((M : ℝ) + 1) /
              (Nat.choose (N + K) K : ℝ)) *
            (((M + 1 - j : ℕ) : ℝ) / ((M : ℝ) + 1)) =
          ((Nat.choose (N - M + K - 2) (K - 2) : ℝ) * ((M + 1 - j : ℕ) : ℝ) /
              (Nat.choose (N + K) K : ℝ)) *
            (((M : ℝ) + 1) / ((M : ℝ) + 1)) := by ring
      have hm_ne_r : (M : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
      rw [h1, div_self hm_ne_r, mul_one]
    rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
  rw [hstep1, sum_range_triangle_comm]
  unfold coincidingQ0
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.sum_mul]
  congr 1
  have hreal_sum :
      ∑ M ∈ Finset.Icc j N,
        ((Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j) : ℕ) : ℝ) /
          (Nat.choose (N + K) K : ℝ) =
      (Nat.choose (N + K - j) K : ℝ) / (Nat.choose (N + K) K : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum, ← hockey_stick_identity N K j hK (by omega)]
  have hcast :
      ∑ M ∈ Finset.Icc j N,
        ((((Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j) : ℕ) : ℝ) /
          (Nat.choose (N + K) K : ℝ)) : ℂ) =
      ((∑ M ∈ Finset.Icc j N,
        ((Nat.choose (N - M + K - 2) (K - 2) * (M + 1 - j) : ℕ) : ℝ) /
          (Nat.choose (N + K) K : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [hcast, hreal_sum]

/-! ### Part 3: All-n, All-K Coinciding Half-Disk Theorem (Theorem 6.4(4)) -/

/-- **All-`n`, All-`K` Coinciding Half-Disk Boundary Theorem** (Theorem 6.4(4)):
    For every `K ≥ 1`, `N ≥ 1`, and every `u ∈ ∂B(1/2, 1/2) \ {0, 1}`,
      `1 < (coincidingQ0 K N u).re`. -/
theorem coincidingQ0_re_gt_one_on_circle {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) {u : ℂ}
    (hcirc : ‖u - (1 / 2 : ℂ)‖ = 1 / 2) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    1 < (coincidingQ0 K N u).re := by
  by_cases hK1 : K = 1
  · subst hK1
    rw [coincidingQ0_one_eq_oneOutlierF N hu1]
    have hpos := oneOutlierF_re_sub_one_pos_on_circle (by omega : 3 ≤ N + 2) hcirc hu0 hu1
    rw [Complex.sub_re, Complex.one_re] at hpos
    linarith
  · have hK2 : 2 ≤ K := by omega
    have hcomb := coincidingQ0_eq_cesaro_convex_comb hK2 N hu1
    have hsub : coincidingQ0 K N u - 1 =
        ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * (oneOutlierF (M + 2) u - 1) := by
      have hw1 : ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, cesaroWeight_sum_eq_one hK2, Complex.ofReal_one]
      rw [hcomb]
      calc (∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * oneOutlierF (M + 2) u) - 1
          = (∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * oneOutlierF (M + 2) u) -
            ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * 1 := by
              simp_rw [mul_one]; rw [hw1]
        _ = ∑ M ∈ Finset.range (N + 1),
              ((cesaroWeight K N M : ℂ) * oneOutlierF (M + 2) u - (cesaroWeight K N M : ℂ) * 1) := by
              rw [← Finset.sum_sub_distrib]
        _ = ∑ M ∈ Finset.range (N + 1), (cesaroWeight K N M : ℂ) * (oneOutlierF (M + 2) u - 1) := by
              apply Finset.sum_congr rfl; intro M _; ring
    have hre_sub : (coincidingQ0 K N u - 1).re =
        ∑ M ∈ Finset.range (N + 1), cesaroWeight K N M * (oneOutlierF (M + 2) u - 1).re := by
      rw [hsub, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro M _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hterm_nn : ∀ M ∈ Finset.range (N + 1),
        0 ≤ cesaroWeight K N M * (oneOutlierF (M + 2) u - 1).re := by
      intro M hM
      rw [Finset.mem_range] at hM
      have hw_pos : 0 < cesaroWeight K N M := cesaroWeight_pos hK2 (by omega)
      by_cases hM0 : M = 0
      · subst hM0
        rw [oneOutlierF_two_eq_one hu1, sub_self, Complex.zero_re, mul_zero]
      · have hpos := oneOutlierF_re_sub_one_pos_on_circle (by omega : 3 ≤ M + 2) hcirc hu0 hu1
        exact le_of_lt (mul_pos hw_pos hpos)
    have h1_mem : 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have h1_pos : 0 < cesaroWeight K N 1 * (oneOutlierF 3 u - 1).re :=
      mul_pos (cesaroWeight_pos hK2 (by omega))
        (oneOutlierF_re_sub_one_pos_on_circle (by omega : 3 ≤ 3) hcirc hu0 hu1)
    have hsum_ge := Finset.single_le_sum hterm_nn h1_mem
    have hpos : 0 < (coincidingQ0 K N u - 1).re := by linarith
    rw [Complex.sub_re, Complex.one_re] at hpos
    linarith

end DualSmaleAsymptotic
