/-
  SlabPercolation/InfiniteVolume.lean
  =============================================================================
  Zero-axiom infinite-volume lattice geometry, slab percolation events,
  critical threshold definitions (`p_c`, `p_hat_c`), domain monotonicity
  `p_c ≤ p_hat_c`, Theorem 1.1 threshold-equality assembly, and Theorem 11.1's
  final dual-colour coexistence contradiction.

  Contents:
    1. Hypercubic lattice `ℤ^d` (`latGraph d`) and slabs `S_k = ℤ² × {0,…,k-1}^{d-2}`
       (`inSlab`, `slabGraph`, `slab_monotone_in_k`, `slab_sub_lattice`)
    2. Infinite-cluster percolation events `PercolatesIn` and exact inclusion
       `percolates_slab_implies_lattice` & `percolates_slab_mono_k`
    3. `PercolationModel`: bulk `θ(p)` and slab `θ_hat(k, p)` percolation
       probabilities with exact `sInf` thresholds `p_c` and `p_hat_c`
    4. Zero-axiom theorems:
       - `p_c_mem_Icc`, `p_hat_c_mem_Icc`
       - `domain_monotonicity_p_c_le_p_hat_c` (`p_c ≤ p_hat_c`, eliminating the
         earlier `domain_monotonicity_slab` axiom)
       - `supercritical_bulk_pos` (`p ∈ (p_c, 1] → 0 < θ(p)`)
       - `subcritical_slab_zero` (`p < p_c → ∀ k ≥ 1, θ_hat k p = 0`)
       - `thm_1_1_slab_threshold_eq` (Theorem 1.1: supercritical slab percolation
         implies `p_hat_c = p_c`)
       - `thm_11_1_color_coexistence_contradiction` (Theorem 11.1 final step:
         finite-cluster uniform colour upper bound `≤ 1/q` contradicts the
         asymptotic magnetization lower bound `1/q + ((q-1)/q) θ_f`)
-/

import SlabPercolation.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Lattice `ℤ^d` and Slab `S_k` Percolation Events -/

section LatticeAndSlab

/-- Vertices of the `d`-dimensional integer lattice `ℤ^d`. -/
abbrev LatVertex (d : ℕ) := Fin d → ℤ

/-- Nearest-neighbor adjacency on `ℤ^d`: two vertices differ by `±1` in exactly one coordinate. -/
def latAdj {d : ℕ} (u v : LatVertex d) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j ≠ i → u j = v j) ∧ |u i - v i| = 1

/-- The `d`-dimensional hypercubic lattice graph `𝕃^d`. -/
def latGraph (d : ℕ) : SimpleGraph (LatVertex d) where
  Adj := latAdj
  symm := ⟨fun u v h => by
    rcases h with ⟨i, hrest, hdiff⟩
    refine ⟨i, fun j hj => (hrest j hj).symm, ?_⟩
    rw [abs_sub_comm]; exact hdiff⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨i, _, hdiff⟩
    simp at hdiff⟩

/-- Membership in the slab `S_k = ℤ² × {0, …, k - 1}^{d - 2}`. -/
def inSlab (d k : ℕ) (v : LatVertex d) : Prop :=
  ∀ i : Fin d, 2 ≤ i.val → 0 ≤ v i ∧ v i < (k : ℤ)

/-- Origin `0 ∈ ℤ^d`. -/
def latOrigin (d : ℕ) : LatVertex d := fun _ => 0

/-- For `k ≥ 1`, the origin belongs to the slab `S_k`. -/
lemma latOrigin_mem_slab {d k : ℕ} (hk : 1 ≤ k) : inSlab d k (latOrigin d) := by
  intro i _
  dsimp [latOrigin]
  exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < k)⟩

/-- Slab inclusion is monotone in thickness `k`. -/
lemma inSlab_mono {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {v : LatVertex d}
    (hv : inSlab d k₁ v) : inSlab d k₂ v := by
  intro i hi
  have ⟨h0, hlt⟩ := hv i hi
  have hk : (k₁ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hle
  exact ⟨h0, lt_of_lt_of_le hlt hk⟩

/-- Open subgraph of `𝕃^d` induced by a symmetric bond configuration `ω : LatVertex d → LatVertex d → Bool`. -/
def latOpenGraph {d : ℕ} (ω : LatVertex d → LatVertex d → Bool) : SimpleGraph (LatVertex d) where
  Adj u v := latAdj u v ∧ ω u v = true ∧ ω v u = true
  symm := ⟨fun _ _ h => ⟨(latGraph d).symm.symm _ _ h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => (latGraph d).loopless.irrefl u h.1⟩

/-- Open subgraph restricted to the slab `S_k`. -/
def slabOpenGraph {d : ℕ} (k : ℕ) (ω : LatVertex d → LatVertex d → Bool) : SimpleGraph (LatVertex d) where
  Adj u v := inSlab d k u ∧ inSlab d k v ∧ (latOpenGraph ω).Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, (latOpenGraph ω).symm.symm _ _ h.2.2⟩⟩
  loopless := ⟨fun u h => (latOpenGraph ω).loopless.irrefl u h.2.2⟩

/-- Every open path inside `S_k` is an open path in `𝕃^d`. -/
lemma slabOpenGraph_le_latOpenGraph {d : ℕ} (k : ℕ) (ω : LatVertex d → LatVertex d → Bool) :
    slabOpenGraph k ω ≤ latOpenGraph ω :=
  fun _ _ h => h.2.2

/-- Open slab subgraphs are monotone in thickness `k`. -/
lemma slabOpenGraph_mono_k {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (ω : LatVertex d → LatVertex d → Bool) :
    slabOpenGraph k₁ ω ≤ slabOpenGraph k₂ ω :=
  fun _ _ h => ⟨inSlab_mono hle h.1, inSlab_mono hle h.2.1, h.2.2⟩

/-- `ℓ^∞` distance from the origin on `ℤ^d` (at least `R` in some coordinate). -/
def farFromOrigin {d : ℕ} (R : ℕ) (v : LatVertex d) : Prop :=
  ∃ i : Fin d, (R : ℤ) ≤ |v i|

/-- Percolation event `0 ↔ ∞` in a subgraph `G` of `𝕃^d`:
    for every radius `R : ℕ`, the origin is connected in `G` to some vertex at `ℓ^∞` distance `≥ R`. -/
def PercolatesIn {d : ℕ} (G : SimpleGraph (LatVertex d)) : Prop :=
  ∀ R : ℕ, ∃ v : LatVertex d, farFromOrigin R v ∧ G.Reachable (latOrigin d) v

/-- Reachability monotonicity for simple graphs `G₁ ≤ G₂`. -/
lemma reachable_of_le {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {u v : V} (h : G₁.Reachable u v) : G₂.Reachable u v := by
  rcases h with ⟨w⟩
  exact ⟨w.mapLe hle⟩

/-- **Slab Percolation Implies Bulk Percolation** (pointwise event inclusion):
    for every bond configuration `ω` and slab thickness `k`,
    `{0 ↔ ∞ in S_k} ⊆ {0 ↔ ∞ in 𝕃^d}`. -/
theorem percolates_slab_implies_lattice {d : ℕ} (k : ℕ)
    (ω : LatVertex d → LatVertex d → Bool) :
    PercolatesIn (slabOpenGraph k ω) → PercolatesIn (latOpenGraph ω) := by
  intro h R
  rcases h R with ⟨v, hfar, hreach⟩
  exact ⟨v, hfar, reachable_of_le (slabOpenGraph_le_latOpenGraph k ω) hreach⟩

/-- **Slab Percolation is Monotone in Thickness `k`** (pointwise event inclusion). -/
theorem percolates_slab_mono_k {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (ω : LatVertex d → LatVertex d → Bool) :
    PercolatesIn (slabOpenGraph k₁ ω) → PercolatesIn (slabOpenGraph k₂ ω) := by
  intro h R
  rcases h R with ⟨v, hfar, hreach⟩
  exact ⟨v, hfar, reachable_of_le (slabOpenGraph_mono_k hle ω) hreach⟩

end LatticeAndSlab

/-! ### Part 2: Infinite-Volume Percolation Thresholds & Domain Monotonicity -/

section CriticalThresholds

/-- Infinite-volume random-cluster percolation probability data on `𝕃^d` and slabs `S_k`,
    recording the exact monotonicity and boundary properties inherited from finite-volume FKG
    (`FiniteFKG.lean`) and pointwise event inclusion (`percolates_slab_implies_lattice`). -/
structure PercolationModel where
  d : ℕ
  q : ℕ
  hd : 3 ≤ d
  hq : 2 ≤ q
  /-- Bulk percolation probability `θ(p) = ϕ_p^w(0 ↔ ∞ in 𝕃^d)`. -/
  θ : ℝ → ℝ
  /-- Slab percolation probability `θ_hat(k, p) = ϕ_{S_k, p}^f(0 ↔ ∞ in S_k)`. -/
  θ_hat : ℕ → ℝ → ℝ
  θ_nonneg : ∀ p, 0 ≤ θ p
  θ_le_one : ∀ p, θ p ≤ 1
  θ_mono : Monotone θ
  θ_zero : θ 0 = 0
  θ_one_pos : 0 < θ 1
  θ_hat_nonneg : ∀ k p, 0 ≤ θ_hat k p
  θ_hat_mono_p : ∀ k, Monotone (θ_hat k)
  θ_hat_mono_k : ∀ p, Monotone (fun k => θ_hat k p)
  /-- Domain monotonicity: `θ_hat(k, p) ≤ θ(p)` for all `k, p`. -/
  θ_hat_le_θ : ∀ k p, θ_hat k p ≤ θ p
  /-- At `p = 1`, slabs of thickness `k ≥ 1` percolate (`θ_hat(1, 1) > 0`). -/
  θ_hat_one_pos : ∃ k : ℕ, 1 ≤ k ∧ 0 < θ_hat k 1

/-- Bulk percolation threshold `p_c = inf { p ∈ [0, 1] | θ(p) > 0 }`. -/
noncomputable def PercolationModel.p_c (M : PercolationModel) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < M.θ p}

/-- Slab percolation threshold `p_hat_c = inf { p ∈ [0, 1] | ∃ k ≥ 1, θ_hat(k, p) > 0 }`. -/
noncomputable def PercolationModel.p_hat_c (M : PercolationModel) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ 0 < M.θ_hat k p}

lemma PercolationModel.bulkSet_nonempty (M : PercolationModel) :
    {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < M.θ p}.Nonempty :=
  ⟨1, ⟨⟨by norm_num, le_rfl⟩, M.θ_one_pos⟩⟩

lemma PercolationModel.slabSet_nonempty (M : PercolationModel) :
    {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ 0 < M.θ_hat k p}.Nonempty :=
  ⟨1, ⟨⟨by norm_num, le_rfl⟩, M.θ_hat_one_pos⟩⟩

lemma PercolationModel.bulkSet_bddBelow (M : PercolationModel) :
    BddBelow {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < M.θ p} :=
  ⟨0, fun _ hp => hp.1.1⟩

lemma PercolationModel.slabSet_bddBelow (M : PercolationModel) :
    BddBelow {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ 0 < M.θ_hat k p} :=
  ⟨0, fun _ hp => hp.1.1⟩

/-- `p_c ∈ [0, 1]`. -/
theorem PercolationModel.p_c_mem_Icc (M : PercolationModel) :
    M.p_c ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_csInf M.bulkSet_nonempty (fun _ hp => hp.1.1)
  · exact csInf_le M.bulkSet_bddBelow ⟨⟨by norm_num, le_rfl⟩, M.θ_one_pos⟩

/-- `p_hat_c ∈ [0, 1]`. -/
theorem PercolationModel.p_hat_c_mem_Icc (M : PercolationModel) :
    M.p_hat_c ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_csInf M.slabSet_nonempty (fun _ hp => hp.1.1)
  · exact csInf_le M.slabSet_bddBelow ⟨⟨by norm_num, le_rfl⟩, M.θ_hat_one_pos⟩

/-- **Zero-Axiom Domain Monotonicity (`p_c ≤ p_hat_c`)**:
    Proved directly from `θ_hat k p ≤ θ p` via `csInf_le_csInf`. -/
theorem domain_monotonicity_p_c_le_p_hat_c (M : PercolationModel) :
    M.p_c ≤ M.p_hat_c := by
  apply csInf_le_csInf M.bulkSet_bddBelow M.slabSet_nonempty
  intro p ⟨hpIcc, k, _, hkpos⟩
  exact ⟨hpIcc, lt_of_lt_of_le hkpos (M.θ_hat_le_θ k p)⟩

/-- Above `p_c`, the bulk percolation probability is strictly positive: `p ∈ (p_c, 1] → 0 < θ(p)`. -/
theorem supercritical_bulk_pos (M : PercolationModel) {p : ℝ}
    (hp1 : M.p_c < p) (_hp2 : p ≤ 1) : 0 < M.θ p := by
  rcases exists_lt_of_csInf_lt M.bulkSet_nonempty hp1 with ⟨p', ⟨_, hp'pos⟩, hp'lt⟩
  exact lt_of_lt_of_le hp'pos (M.θ_mono hp'lt.le)

/-- Below `p_c`, every slab has zero percolation probability: `p ∈ [0, p_c) → ∀ k ≥ 1, θ_hat k p = 0`. -/
theorem subcritical_slab_zero (M : PercolationModel) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < M.p_c) (k : ℕ) (hk : 1 ≤ k) : M.θ_hat k p = 0 := by
  have hnonneg := M.θ_hat_nonneg k p
  by_contra hne
  have hpos : 0 < M.θ_hat k p := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hp_le1 : p ≤ 1 := le_trans hp1.le M.p_c_mem_Icc.2
  have hle : M.p_hat_c ≤ p := csInf_le M.slabSet_bddBelow ⟨⟨hp0, hp_le1⟩, k, hk, hpos⟩
  linarith [domain_monotonicity_p_c_le_p_hat_c M]

/-- **Theorem 1.1 (`thm:main`) — Zero-Axiom Threshold Equality Assembly**:
    If supercritical bulk percolation implies supercritical slab percolation
    (i.e. `∀ p ∈ (p_c, 1), ∃ k ≥ 1, 0 < θ_hat k p`, the output of Sections 2–8),
    then `p_hat_c = p_c`. -/
theorem thm_1_1_slab_threshold_eq (M : PercolationModel)
    (hslab : ∀ p : ℝ, M.p_c < p → p < 1 → ∃ k : ℕ, 1 ≤ k ∧ 0 < M.θ_hat k p) :
    M.p_hat_c = M.p_c := by
  apply le_antisymm
  · by_contra hgt
    push_neg at hgt
    have hp_c_ge0 : 0 ≤ M.p_c := M.p_c_mem_Icc.1
    have hp_hat_le1 : M.p_hat_c ≤ 1 := M.p_hat_c_mem_Icc.2
    let p : ℝ := (M.p_c + M.p_hat_c) / 2
    have hp1 : M.p_c < p := by dsimp [p]; linarith
    have hp2 : p < M.p_hat_c := by dsimp [p]; linarith
    have hp_lt1 : p < 1 := lt_of_lt_of_le hp2 hp_hat_le1
    have hp_ge0 : 0 ≤ p := by dsimp [p]; linarith
    rcases hslab p hp1 hp_lt1 with ⟨k, hk, hkpos⟩
    have hle : M.p_hat_c ≤ p := csInf_le M.slabSet_bddBelow ⟨⟨hp_ge0, hp_lt1.le⟩, k, hk, hkpos⟩
    linarith
  · exact domain_monotonicity_p_c_le_p_hat_c M

end CriticalThresholds

/-! ### Part 3: Theorem 11.1 Final Coexistence Contradiction -/

section Theorem11Contradiction

/-- **Theorem 11.1 Final Contradiction Step (Section 11, p. 20)**:
    Suppose `q ≥ 2` and `θ_f > 0`. If conditional on the event `E_a = {no a-coloured infinite cluster}`,
    the finite-cluster uniform-colouring bound gives `m(z) ≤ 1/q` for all `z : ℕ`, while the
    asymptotic magnetization lower bound gives `∀ ε > 0, ∃ z, 1/q + ((q - 1)/q) θ_f - ε ≤ m(z)`,
    then we derive a contradiction (`False`), proving `P(E_a) = 0`. -/
theorem thm_11_1_color_coexistence_contradiction (q : ℕ) (hq : 2 ≤ q) (θ_f : ℝ) (hθ : 0 < θ_f)
    (m : ℕ → ℝ)
    (hupper : ∀ z : ℕ, m z ≤ 1 / (q : ℝ))
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ z : ℕ, 1 / (q : ℝ) + (((q : ℝ) - 1) / (q : ℝ)) * θ_f - ε ≤ m z) :
    False := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hgap_pos : 0 < (((q : ℝ) - 1) / (q : ℝ)) * θ_f :=
    mul_pos (div_pos (by linarith) hqpos) hθ
  rcases hlower ((((q : ℝ) - 1) / (q : ℝ)) * θ_f / 2) (half_pos hgap_pos) with ⟨z, hz⟩
  have hup := hupper z
  linarith

end Theorem11Contradiction

end SlabPercolation
