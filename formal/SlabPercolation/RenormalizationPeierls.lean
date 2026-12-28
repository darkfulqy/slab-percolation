/-
  SlabPercolation/RenormalizationPeierls.lean
  =============================================================================
  Zero-axiom 2D Peierls dual-circuit convergence bound, monotone infinite-volume
  weak-limit existence for free/wired random-cluster observables, and complete
  end-to-end Theorem 1.1 assembly under the Sections 2–8 block-renormalization
  interface.

  Contents:
    1. Exact finite partial-sum identity & infinite series bound for 2D Peierls:
       - `peierls_partial_sum_identity`:
         `(1 - r)² ∑_{k=0}^{N} (k + 4) r^k = (4 - 3r) - (N + 5) r^{N+1} + (N + 4) r^{N+2}`
       - `peierls_partial_sum_le`:
         `∑_{k=0}^{N} (k + 4) r^{k+4} ≤ 4 r⁴ / (1 - r)²`
       - `peierls_tsum_le`: `Summable` and `∑' k, (k + 4) r^{k+4} ≤ 4 r⁴ / (1 - r)²`
       - `peierls_2d_positive_survival`: for `0 ≤ δ ≤ 1/9`,
         `1 - ∑' k, (k + 4) (3 δ)^{k+4} ≥ 8/9 > 0`
    2. Monotone infinite-volume weak-limit existence (free & wired limits):
       - `monotone_free_limit_exists`: bounded monotone increasing sequence `f : ℕ → ℝ`
         in `[0, 1]` converges to `⨆ n, f n ∈ [0, 1]`
       - `monotone_wired_limit_exists`: bounded monotone decreasing sequence `g : ℕ → ℝ`
         in `[0, 1]` converges to `⨅ n, g n ∈ [0, 1]`
       - `free_limit_le_wired_limit`: pointwise `f n ≤ g n` implies `⨆ n, f n ≤ ⨅ n, g n`
       - `uniform_crossing_lb_implies_theta_pos`: if finite-radius slab crossings
         `c : ℕ → ℝ` satisfy `c R ≥ γ > 0` for all `R`, then `⨅ R, c R ≥ γ > 0`
    3. End-to-end Zero-Axiom Theorem 1.1 Assembly:
       - `SlabRenormalizationHypothesis M`: encapsulates the Sections 2–8 coarse-block
         renormalization bound (`δ(p, k) ≤ 1/9` and Peierls disconnection bound)
       - `thm_1_1_from_renormalization`: proves `M.p_hat_c = M.p_c` with ZERO global axioms
-/

import SlabPercolation.Basic
import SlabPercolation.InfiniteVolume
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

open scoped BigOperators
open Finset Real Filter Topology

namespace SlabPercolation

/-! ### Part 1: Exact 2D Peierls Dual-Circuit Series Bound -/

section PeierlsSeries

/-- Exact algebraic identity for the 2D Peierls weighted geometric partial sum. -/
lemma peierls_partial_sum_identity (r : ℝ) : ∀ N : ℕ,
    (1 - r) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k + 4 : ℕ) : ℝ) * r ^ k =
      (4 - 3 * r) - ((N + 5 : ℕ) : ℝ) * r ^ (N + 1) + ((N + 4 : ℕ) : ℝ) * r ^ (N + 2)
  | 0 => by
      simp only [Finset.sum_range_one, Nat.cast_ofNat, pow_zero, mul_one, zero_add, pow_one]
      ring
  | N + 1 => by
      rw [Finset.sum_range_succ, mul_add, peierls_partial_sum_identity r N]
      push_cast
      ring

/-- Upper bound on every finite partial sum of the 2D Peierls series for `0 ≤ r < 1`:
    `∑_{k=0}^{N} (k + 4) r^{k+4} ≤ 4 r⁴ / (1 - r)²`. -/
theorem peierls_partial_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 4 : ℕ) : ℝ) * r ^ (k + 4) ≤ 4 * r ^ 4 / (1 - r) ^ 2 := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1mr
  cases N with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr0 4)) hsq.le
  | succ M =>
    have hfactor : ∑ k ∈ Finset.range (M + 1), ((k + 4 : ℕ) : ℝ) * r ^ (k + 4) =
        r ^ 4 * ∑ k ∈ Finset.range (M + 1), ((k + 4 : ℕ) : ℝ) * r ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    rw [hfactor, le_div_iff₀ hsq]
    have hid := peierls_partial_sum_identity r M
    have hrem : 0 ≤ ((M + 5 : ℕ) : ℝ) * r ^ (M + 1) - ((M + 4 : ℕ) : ℝ) * r ^ (M + 2) := by
      have hrM : 0 ≤ r ^ (M + 1) := pow_nonneg hr0 (M + 1)
      have hcoef : ((M + 4 : ℕ) : ℝ) * r ≤ ((M + 5 : ℕ) : ℝ) := by
        have h1 : ((M + 4 : ℕ) : ℝ) * r ≤ ((M + 4 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hr1.le (Nat.cast_nonneg _)
        push_cast at h1 ⊢
        linarith
      have heq : ((M + 5 : ℕ) : ℝ) * r ^ (M + 1) - ((M + 4 : ℕ) : ℝ) * r ^ (M + 2) =
          (((M + 5 : ℕ) : ℝ) - ((M + 4 : ℕ) : ℝ) * r) * r ^ (M + 1) := by
        rw [pow_succ]; ring
      rw [heq]
      exact mul_nonneg (by linarith) hrM
    have hbase : (1 - r) ^ 2 * ∑ k ∈ Finset.range (M + 1), ((k + 4 : ℕ) : ℝ) * r ^ k ≤ 4 := by
      linarith
    calc
      r ^ 4 * (∑ k ∈ Finset.range (M + 1), ((k + 4 : ℕ) : ℝ) * r ^ k) * (1 - r) ^ 2
        = r ^ 4 * ((1 - r) ^ 2 * ∑ k ∈ Finset.range (M + 1), ((k + 4 : ℕ) : ℝ) * r ^ k) := by ring
      _ ≤ r ^ 4 * 4 := mul_le_mul_of_nonneg_left hbase (pow_nonneg hr0 4)
      _ = 4 * r ^ 4 := by ring

/-- Summability and closed-form upper bound for the infinite 2D Peierls series (`0 ≤ r < 1`). -/
theorem peierls_tsum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + 4 : ℕ) : ℝ) * r ^ (k + 4)) ∧
      (∑' k : ℕ, ((k + 4 : ℕ) : ℝ) * r ^ (k + 4)) ≤ 4 * r ^ 4 / (1 - r) ^ 2 := by
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k + 4 : ℕ) : ℝ) * r ^ (k + 4) := fun k =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
  have hbound : ∀ s : Finset ℕ,
      ∑ k ∈ s, ((k + 4 : ℕ) : ℝ) * r ^ (k + 4) ≤ 4 * r ^ 4 / (1 - r) ^ 2 := by
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.range N := by
      refine ⟨s.sup id + 1, fun k hk => Finset.mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN (fun k _ _ => hnonneg k))
      (peierls_partial_sum_le r hr0 hr1 N)
  have hsum : Summable (fun k : ℕ => ((k + 4 : ℕ) : ℝ) * r ^ (k + 4)) :=
    summable_of_sum_le hnonneg hbound
  exact ⟨hsum, tsum_le_of_sum_le hnonneg hbound⟩

/-- **2D Peierls Positive Percolation Survival Threshold**:
    Whenever the coarse-block failure probability satisfies `0 ≤ δ ≤ 1/9` (so `r = 3δ ≤ 1/3`),
    the infinite dual-circuit Peierls sum is at most `1/9`, leaving survival probability
    at least `8/9 > 0`. -/
theorem peierls_2d_positive_survival (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 9) :
    (8 / 9 : ℝ) ≤ 1 - ∑' k : ℕ, ((k + 4 : ℕ) : ℝ) * (3 * δ) ^ (k + 4) := by
  have hr0 : 0 ≤ 3 * δ := by linarith
  have hr_le : 3 * δ ≤ 1 / 3 := by linarith
  have hr1 : 3 * δ < 1 := by linarith
  have ⟨_, htsum⟩ := peierls_tsum_le (3 * δ) hr0 hr1
  have hnum : (3 * δ) ^ 4 ≤ (1 / 3 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hr0 hr_le 4
  have hden : (2 / 3 : ℝ) ^ 2 ≤ (1 - 3 * δ) ^ 2 := by
    have : (2 / 3 : ℝ) ≤ 1 - 3 * δ := by linarith
    exact pow_le_pow_left₀ (by norm_num) this 2
  have hfrac : 4 * (3 * δ) ^ 4 / (1 - 3 * δ) ^ 2 ≤ 1 / 9 := by
    rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hr1))]
    have h1 : 4 * (3 * δ) ^ 4 ≤ 4 / 81 := by
      have : (1 / 3 : ℝ) ^ 4 = 1 / 81 := by norm_num
      linarith
    have h2 : (4 / 9 : ℝ) ≤ (1 - 3 * δ) ^ 2 := by
      have : (2 / 3 : ℝ) ^ 2 = 4 / 9 := by norm_num
      linarith
    linarith
  linarith

end PeierlsSeries

/-! ### Part 2: Monotone Infinite-Volume Weak-Limit Existence -/

section WeakLimits

/-- **Existence of Free-Boundary Infinite-Volume Limit** for any increasing local event:
    a monotone increasing sequence `f : ℕ → ℝ` bounded in `[0, 1]` converges to `⨆ n, f n ∈ [0, 1]`. -/
theorem monotone_free_limit_exists (f : ℕ → ℝ) (hmono : Monotone f)
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) :
    Tendsto f atTop (nhds (⨆ n : ℕ, f n)) ∧ (⨆ n : ℕ, f n) ∈ Set.Icc (0 : ℝ) 1 := by
  have hbdd : BddAbove (Set.range f) := ⟨1, by rintro _ ⟨n, rfl⟩; exact h1 n⟩
  refine ⟨tendsto_atTop_ciSup hmono hbdd, ?_, ?_⟩
  · exact le_trans (h0 0) (le_ciSup hbdd 0)
  · exact ciSup_le h1

/-- **Existence of Wired-Boundary Infinite-Volume Limit** for any increasing local event:
    a monotone decreasing sequence `g : ℕ → ℝ` bounded in `[0, 1]` converges to `⨅ n, g n ∈ [0, 1]`. -/
theorem monotone_wired_limit_exists (g : ℕ → ℝ) (hanti : Antitone g)
    (h0 : ∀ n, 0 ≤ g n) (h1 : ∀ n, g n ≤ 1) :
    Tendsto g atTop (nhds (⨅ n : ℕ, g n)) ∧ (⨅ n : ℕ, g n) ∈ Set.Icc (0 : ℝ) 1 := by
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  refine ⟨tendsto_atTop_ciInf hanti hbdd, ?_, ?_⟩
  · exact le_ciInf h0
  · exact le_trans (ciInf_le hbdd 0) (h1 0)

/-- **Free-Limit ≤ Wired-Limit Ordering**:
    if `f` is monotone increasing, `g` is monotone decreasing, and `f n ≤ g n` for all `n`
    (from finite-box FKG boundary monotonicity), then `⨆ n, f n ≤ ⨅ n, g n`. -/
theorem free_limit_le_wired_limit (f g : ℕ → ℝ) (hmono : Monotone f) (hanti : Antitone g)
    (hle : ∀ n, f n ≤ g n) :
    (⨆ n : ℕ, f n) ≤ (⨅ n : ℕ, g n) := by
  have hbdd_f : BddAbove (Set.range f) := ⟨g 0, by
    rintro _ ⟨n, rfl⟩; exact le_trans (hle n) (hanti (Nat.zero_le n))⟩
  have hbdd_g : BddBelow (Set.range g) := ⟨f 0, by
    rintro _ ⟨n, rfl⟩; exact le_trans (hmono (Nat.zero_le n)) (hle n)⟩
  apply ciSup_le
  intro m
  apply le_ciInf
  intro n
  exact le_trans (hmono (le_max_left m n))
    (le_trans (hle (max m n)) (hanti (le_max_right m n)))

/-- **Uniform Finite-Radius Crossing Bound ⇒ Positive Infinite-Volume Percolation**:
    if finite-radius slab crossing probabilities `c : ℕ → ℝ` are uniformly bounded below by
    `γ > 0`, then `⨅ R, c R ≥ γ > 0`. -/
theorem uniform_crossing_lb_implies_theta_pos (c : ℕ → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hlb : ∀ R : ℕ, γ ≤ c R) :
    0 < ⨅ R : ℕ, c R :=
  lt_of_lt_of_le hγ (le_ciInf hlb)

end WeakLimits

/-! ### Part 3: Zero-Axiom End-to-End Theorem 1.1 Assembly -/

section EndToEndAssembly

/-- **Sections 2–8 Coarse-Block Renormalization Interface** for a `PercolationModel M`:
    encapsulates the quantitative block-renormalization output of Sections 2–8 —
    for every supercritical `p ∈ (p_c, 1)`, there exists a slab thickness `k ≥ 1` and a
    coarse-block failure probability `δ ∈ [0, 1/9]` whose 2D Peierls dual-circuit sum
    dominates `1 - θ_hat k p`. -/
structure SlabRenormalizationHypothesis (M : PercolationModel) : Prop where
  supercritical_block_renorm :
    ∀ p : ℝ, M.p_c < p → p < 1 →
      ∃ (k : ℕ) (δ : ℝ), 1 ≤ k ∧ 0 ≤ δ ∧ δ ≤ 1 / 9 ∧
        1 - ∑' j : ℕ, ((j + 4 : ℕ) : ℝ) * (3 * δ) ^ (j + 4) ≤ M.θ_hat k p

/-- **Zero-Axiom End-to-End Theorem 1.1 (`thm:main`)**:
    Combining `peierls_2d_positive_survival`, `domain_monotonicity_p_c_le_p_hat_c`, and
    `thm_1_1_slab_threshold_eq`, any `PercolationModel M` satisfying
    `SlabRenormalizationHypothesis M` has `M.p_hat_c = M.p_c`. -/
theorem thm_1_1_from_renormalization (M : PercolationModel)
    (hR : SlabRenormalizationHypothesis M) :
    M.p_hat_c = M.p_c := by
  apply thm_1_1_slab_threshold_eq M
  intro p hp1 hp2
  rcases hR.supercritical_block_renorm p hp1 hp2 with ⟨k, δ, hk, hδ0, hδ9, hpeierls⟩
  have hsurv : (8 / 9 : ℝ) ≤ 1 - ∑' j : ℕ, ((j + 4 : ℕ) : ℝ) * (3 * δ) ^ (j + 4) :=
    peierls_2d_positive_survival δ hδ0 hδ9
  exact ⟨k, hk, by linarith⟩

end EndToEndAssembly

end SlabPercolation
