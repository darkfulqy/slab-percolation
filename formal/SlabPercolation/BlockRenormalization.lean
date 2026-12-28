/-
  SlabPercolation/BlockRenormalization.lean
  =============================================================================
  Zero-axiom multi-scale coarse-block geometry on slabs `S_k ⊂ ℤ^d`,
  deterministic coarse-to-microscopic percolation lifting, Section 8 sprinkling
  gluing exponential decay, Section 7 logarithmic vanishing `C (log m)^{-α} → 0`,
  and automatic scale selection proving `SlabRenormalizationHypothesis M` and
  hence Theorem 1.1 (`M.p_hat_c = M.p_c`).

  Contents:
    1. Concrete overlapping coarse blocks `inCoarseBlock d k L z v` inside `S_k ⊂ ℤ^d`
    2. Deterministic coarse-to-microscopic percolation lifting:
       - `coarse_walk_implies_slab_reachable`
       - `coarse_percolation_implies_slab_percolation`
    3. Section 8 sprinkling gluing exponential decay:
       - `geometric_tail_bound`: `∑_{j=0}^∞ ρ^{M + j} = ρ^M / (1 - ρ)`
       - `sprinkling_gluing_exp_decay`: `Tendsto (fun L => C * ρ ^ (M L)) atTop (nhds 0)`
    4. Section 7 logarithmic error vanishing:
       - `tendsto_log_neg_rpow_zero`: `Tendsto (fun m : ℕ => C * (Real.log m) ^ (-α)) atTop (nhds 0)`
    5. Automatic renormalization scale selection & Theorem 1.1 assembly:
       - `renormalization_scale_exists`: `η(L) → 0` and gluing error `→ 0` ⇒ `∃ L ≥ 1, δ(L) ≤ 1/9`
       - `thm_1_1_from_asymptotic_block_estimates`: derives `SlabRenormalizationHypothesis M`
         and `M.p_hat_c = M.p_c` with zero custom axioms
-/

import SlabPercolation.Basic
import SlabPercolation.InfiniteVolume
import SlabPercolation.RenormalizationPeierls
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
open Finset Real Filter Topology

namespace SlabPercolation

/-! ### Part 1: Concrete Overlapping Coarse Blocks in `S_k ⊂ ℤ^d` -/

section CoarseBlockGeometry

/-- Coarse 2D lattice vertex `z = (z₀, z₁) ∈ ℤ × ℤ`. -/
abbrev CoarseVertex := ℤ × ℤ

/-- Nearest-neighbor adjacency on the coarse 2D lattice `ℤ²`. -/
def coarseAdj (z₁ z₂ : CoarseVertex) : Prop :=
  (|z₁.1 - z₂.1| = 1 ∧ z₁.2 = z₂.2) ∨ (z₁.1 = z₂.1 ∧ |z₁.2 - z₂.2| = 1)

/-- The coarse 2D lattice graph `𝕃²`. -/
def coarseGraph : SimpleGraph CoarseVertex where
  Adj := coarseAdj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
    · exact Or.inr ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp at h1
    · simp at h2⟩

/-- Concrete overlapping coarse block `B_L(z) ⊂ S_k ⊂ ℤ^d` of lateral size `2L`
    and transverse thickness `k` (requiring `d ≥ 2`). -/
def inCoarseBlock (d k L : ℕ) (hd : 2 ≤ d) (z : CoarseVertex) (v : LatVertex d) : Prop :=
  z.1 * (L : ℤ) ≤ v ⟨0, by omega⟩ ∧ v ⟨0, by omega⟩ ≤ (z.1 + 2) * (L : ℤ) ∧
  z.2 * (L : ℤ) ≤ v ⟨1, by omega⟩ ∧ v ⟨1, by omega⟩ ≤ (z.2 + 2) * (L : ℤ) ∧
  inSlab d k v

/-- Every vertex in a coarse block `B_L(z)` belongs to the slab `S_k`. -/
lemma inCoarseBlock_inSlab {d k L : ℕ} {hd : 2 ≤ d} {z : CoarseVertex} {v : LatVertex d}
    (hv : inCoarseBlock d k L hd z v) : inSlab d k v :=
  hv.2.2.2.2

/-- A coarse-block gluing structure for a bond configuration `ω` inside `S_k`:
    assigns to each coarse site `z ∈ ℤ²` a `good` predicate and a witness vertex `w z ∈ B_L(z)`
    such that whenever two adjacent coarse sites `z₁, z₂` are both good, their witnesses are
    connected by an open path inside `S_k`. -/
structure CoarseGluing (d k L : ℕ) (hd : 2 ≤ d) (ω : LatVertex d → LatVertex d → Bool) where
  good : CoarseVertex → Prop
  witness : CoarseVertex → LatVertex d
  witness_mem : ∀ z, inCoarseBlock d k L hd z (witness z)
  glue : ∀ z₁ z₂, coarseAdj z₁ z₂ → good z₁ → good z₂ →
    (slabOpenGraph k ω).Reachable (witness z₁) (witness z₂)

/-- The subgraph of `𝕃²` induced by good coarse blocks. -/
def goodCoarseGraph {d k L : ℕ} {hd : 2 ≤ d} {ω : LatVertex d → LatVertex d → Bool}
    (G : CoarseGluing d k L hd ω) : SimpleGraph CoarseVertex where
  Adj z₁ z₂ := coarseAdj z₁ z₂ ∧ G.good z₁ ∧ G.good z₂
  symm := ⟨fun _ _ h => ⟨coarseGraph.symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => coarseGraph.loopless.irrefl _ h.1⟩

/-- **Coarse Walk ⇒ Microscopic Slab Reachability**:
    Any walk in `goodCoarseGraph G` from `z₁` to `z₂` lifts to an open path in `S_k`
    between `G.witness z₁` and `G.witness z₂`. -/
theorem coarse_walk_implies_slab_reachable {d k L : ℕ} {hd : 2 ≤ d}
    {ω : LatVertex d → LatVertex d → Bool} (G : CoarseGluing d k L hd ω)
    {z₁ z₂ : CoarseVertex} (h : (goodCoarseGraph G).Reachable z₁ z₂) :
    (slabOpenGraph k ω).Reachable (G.witness z₁) (G.witness z₂) := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    exact (G.glue a b hadj.1 hadj.2.1 hadj.2.2).trans ih

/-- Distance bound for vertices inside `B_L(z)`: if `max(|z₀|, |z₁|) ≥ R + 2` and `L ≥ 1`,
    then every `v ∈ B_L(z)` has `ℓ^∞` distance at least `R` from the origin. -/
lemma inCoarseBlock_farFromOrigin {d k L R : ℕ} {hd : 2 ≤ d} (hL : 1 ≤ L)
    {z : CoarseVertex} {v : LatVertex d}
    (hv : inCoarseBlock d k L hd z v)
    (hz : ((R + 2 : ℕ) : ℤ) ≤ |z.1| ∨ ((R + 2 : ℕ) : ℤ) ≤ |z.2|) :
    farFromOrigin R v := by
  have hLpos : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  rcases hv with ⟨h0l, h0u, h1l, h1u, _⟩
  rcases hz with hz1 | hz2
  · push_cast at hz1
    refine ⟨⟨0, by omega⟩, ?_⟩
    rcases le_or_gt 0 z.1 with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hz1
      have hvpos : (0 : ℤ) ≤ v ⟨0, by omega⟩ := by nlinarith
      rw [abs_of_nonneg hvpos]
      nlinarith
    · rw [abs_of_neg hneg] at hz1
      have hvneg : v ⟨0, by omega⟩ ≤ 0 := by nlinarith
      rw [abs_of_nonpos hvneg]
      nlinarith
  · push_cast at hz2
    refine ⟨⟨1, by omega⟩, ?_⟩
    rcases le_or_gt 0 z.2 with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hz2
      have hvpos : (0 : ℤ) ≤ v ⟨1, by omega⟩ := by nlinarith
      rw [abs_of_nonneg hvpos]
      nlinarith
    · rw [abs_of_neg hneg] at hz2
      have hvneg : v ⟨1, by omega⟩ ≤ 0 := by nlinarith
      rw [abs_of_nonpos hvneg]
      nlinarith

/-- **Deterministic Coarse-to-Microscopic Percolation Lifting**:
    If the origin of `ℤ^d` is connected in `S_k` to `G.witness (0, 0)`, and the good coarse
    blocks percolate to arbitrarily large coarse radius in `ℤ²`, then `0 ↔ ∞` in `S_k`. -/
theorem coarse_percolation_implies_slab_percolation {d k L : ℕ} {hd : 2 ≤ d} (hL : 1 ≤ L)
    {ω : LatVertex d → LatVertex d → Bool} (G : CoarseGluing d k L hd ω)
    (horigin : (slabOpenGraph k ω).Reachable (latOrigin d) (G.witness (0, 0)))
    (hcoarse : ∀ R : ℕ, ∃ z : CoarseVertex,
      ((R : ℤ) ≤ |z.1| ∨ (R : ℤ) ≤ |z.2|) ∧ (goodCoarseGraph G).Reachable (0, 0) z) :
    PercolatesIn (slabOpenGraph k ω) := by
  intro R
  rcases hcoarse (R + 2) with ⟨z, hz, hreach⟩
  refine ⟨G.witness z, inCoarseBlock_farFromOrigin hL (G.witness_mem z) hz, ?_⟩
  exact horigin.trans (coarse_walk_implies_slab_reachable G hreach)

end CoarseBlockGeometry

/-! ### Part 2: Section 8 Sprinkling Gluing Exponential Decay & Section 7 Log Decay -/

section AsymptoticDecay

/-- Exact geometric tail sum `∑' j, ρ ^ (M + j) = ρ ^ M / (1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem geometric_tail_eq (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) :
    (∑' j : ℕ, ρ ^ (M + j)) = ρ ^ M / (1 - ρ) := by
  have hfactor : (fun j : ℕ => ρ ^ (M + j)) = fun j : ℕ => ρ ^ M * ρ ^ j := by
    funext j; exact pow_add ρ M j
  rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

/-- **Section 8 Sprinkling Gluing Exponential Decay**:
    If `0 ≤ ρ < 1` and the minimal cut size `M(L) → ∞` as `L → ∞`, then the Peierls
    gluing failure upper bound `C * ρ^{M(L)}` vanishes as `L → ∞`. -/
theorem sprinkling_gluing_exp_decay (C ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) :
    Tendsto (fun L : ℕ => C * ρ ^ (M L)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ => ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hcomp : Tendsto (fun L : ℕ => ρ ^ (M L)) atTop (nhds 0) := hpow.comp hM
  simpa using hcomp.const_mul C

/-- **Section 7 Logarithmic Error Vanishing**:
    For any `C : ℝ` and `α > 0`, `C * (Real.log m) ^ (-α) → 0` as `m → ∞`
    (matching the Section 7 bad-block bound `O((log m)^{-1/8})`). -/
theorem tendsto_log_neg_rpow_zero (C α : ℝ) (hα : 0 < α) :
    Tendsto (fun m : ℕ => C * (Real.log (m : ℝ)) ^ (-α)) atTop (nhds 0) := by
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun x : ℝ => x ^ (-α)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hα
  have hcomp : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ (-α)) atTop (nhds 0) :=
    hrpow.comp hlog
  simpa using hcomp.const_mul C

end AsymptoticDecay

/-! ### Part 3: Automatic Renormalization Scale Selection & Theorem 1.1 -/

section ScaleSelection

/-- **Automatic Renormalization Scale Selection**:
    If the finite-scale bad-block probability `η(L) → 0`, the sprinkling gluing constant
    satisfies `0 ≤ ρ < 1` with minimal cut size `M(L) → ∞`, then there exists a concrete
    finite scale `L ≥ 1` where the combined coarse-block failure probability
    `η(L) + 4 * C * ρ^{M(L)}` drops below `1/9` (triggering 2D Peierls survival `≥ 8/9`). -/
theorem renormalization_scale_exists (η : ℕ → ℝ) (C ρ : ℝ) (M : ℕ → ℕ)
    (hη_nonneg : ∀ L, 0 ≤ η L) (hη_lim : Tendsto η atTop (nhds 0))
    (hC_nonneg : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM_lim : Tendsto M atTop atTop) :
    ∃ L : ℕ, 1 ≤ L ∧ 0 ≤ η L + 4 * C * ρ ^ (M L) ∧ η L + 4 * C * ρ ^ (M L) ≤ 1 / 9 := by
  have hglue : Tendsto (fun L : ℕ => (4 * C) * ρ ^ (M L)) atTop (nhds 0) :=
    sprinkling_gluing_exp_decay (4 * C) ρ hρ0 hρ1 M hM_lim
  have hsum : Tendsto (fun L : ℕ => η L + 4 * C * ρ ^ (M L)) atTop (nhds 0) := by
    simpa [mul_assoc] using hη_lim.add hglue
  have hev : ∀ᶠ L : ℕ in atTop, η L + 4 * C * ρ ^ (M L) < 1 / 9 :=
    hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))
  rcases Filter.eventually_atTop.mp hev with ⟨L₀, hL₀⟩
  let L := max L₀ 1
  refine ⟨L, le_max_right L₀ 1, ?_, (hL₀ L (le_max_left L₀ 1)).le⟩
  exact add_nonneg (hη_nonneg L)
    (mul_nonneg (mul_nonneg (by norm_num) hC_nonneg) (pow_nonneg hρ0 _))

/-- **Theorem 1.1 from Asymptotic Block & Sprinkling Estimates** (Zero Custom Axioms):
    If for every supercritical `p ∈ (p_c, 1)` the Sections 2–8 finite-scale estimates provide
    a vanishing bad-block rate `η(L) → 0`, a sprinkling decay base `0 ≤ ρ < 1` with growing
    minimal-cut size `M(L) → ∞`, and slab thickness `k(L) ≥ 1` whose coarse-block Peierls
    survival lower-bounds `M.θ_hat (k L) p`, then `M.p_hat_c = M.p_c`. -/
theorem thm_1_1_from_asymptotic_block_estimates (M : PercolationModel)
    (hasymp : ∀ p : ℝ, M.p_c < p → p < 1 →
      ∃ (k : ℕ → ℕ) (η : ℕ → ℝ) (C ρ : ℝ) (Mcut : ℕ → ℕ),
        (∀ L, 1 ≤ L → 1 ≤ k L) ∧
        (∀ L, 0 ≤ η L) ∧ Tendsto η atTop (nhds 0) ∧
        0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Tendsto Mcut atTop atTop ∧
        (∀ L, 1 ≤ L →
          let δ := η L + 4 * C * ρ ^ (Mcut L)
          δ ≤ 1 / 9 →
          1 - ∑' j : ℕ, ((j + 4 : ℕ) : ℝ) * (3 * δ) ^ (j + 4) ≤ M.θ_hat (k L) p)) :
    M.p_hat_c = M.p_c := by
  apply thm_1_1_from_renormalization M
  refine ⟨fun p hp1 hp2 => ?_⟩
  rcases hasymp p hp1 hp2 with ⟨k, η, C, ρ, Mcut, hk, hη0, hηlim, hC, hρ0, hρ1, hMlim, hpeierls⟩
  rcases renormalization_scale_exists η C ρ Mcut hη0 hηlim hC hρ0 hρ1 hMlim with
    ⟨L, hL1, hδ0, hδ9⟩
  exact ⟨k L, η L + 4 * C * ρ ^ (Mcut L), hk L hL1, hδ0, hδ9, hpeierls L hL1 hδ9⟩

end ScaleSelection

end SlabPercolation
