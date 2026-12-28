/-
  SlabPercolation/InfiniteMeasure.lean
  =============================================================================
  Zero-axiom measure-theoretic foundation on the infinite bond configuration
  space `InfBondConfig d = LatVertex d → LatVertex d → Bool` endowed with the
  product σ-algebra `MeasurableSpace.pi` and Tychonoff compact product topology.

  Contents:
    1. Infinite configuration space `InfBondConfig d`:
       - Product measurable space `MeasurableSpace.pi` and Tychonoff compactness
       - Cylinder event measurability (`measurableSet_bondOpen`, `measurableSet_openWalk`)
    2. Exact measurability of reachability & percolation events:
       - `measurableSet_latReachable`, `measurableSet_slabReachable`
       - `measurableSet_bulkPercolationEvent` (`{0 ↔ ∞ in 𝕃^d}`)
       - `measurableSet_slabPercolationEvent` (`{0 ↔ ∞ in S_k}`)
    3. Increasing events & stochastic dominance on `Measure (InfBondConfig d)`:
       - `IsIncreasingEvent`, `bulkPercolationEvent_increasing`,
         `slabPercolationEvent_increasing`
       - `MeasureStochDom`, `measureStochDom_refl`, `measureStochDom_trans`
    4. Exact all-closed / all-open witnesses:
       - `allClosed_not_percolates`: `ω ≡ false ∉ {0 ↔ ∞ in 𝕃^d}`
       - `allOpen_percolates_slab`: `ω ≡ true ∈ {0 ↔ ∞ in S_k}` for `d ≥ 1, k ≥ 1`
    5. Concrete instantiation of `PercolationModel` from `MeasureTheory.Measure`:
       - `InfiniteVolumeFKFamily`: family of `IsProbabilityMeasure` measures
         `μ_bulk p` and `μ_slab k p` on `InfBondConfig d`
       - `InfiniteVolumeFKFamily.toPercolationModel`: constructs `PercolationModel`
         with every field proved from Mathlib measure theory and event inclusion
       - `InfiniteVolumeFKFamily.p_c_le_p_hat_c` & `InfiniteVolumeFKFamily.thm_1_1`
-/

import SlabPercolation.Basic
import SlabPercolation.InfiniteVolume
import SlabPercolation.BlockRenormalization
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Compactness.Compact

open scoped BigOperators ENNReal
open Finset Real MeasureTheory Set Filter Topology

namespace SlabPercolation

/-! ### Part 1: Infinite Bond Configuration Space & Cylinder Measurability -/

section InfiniteConfigSpace

/-- Infinite bond configuration space `Ω = {0, 1}^{ℤ^d × ℤ^d}` on the `d`-dimensional lattice. -/
abbrev InfBondConfig (d : ℕ) := LatVertex d → LatVertex d → Bool

/-- `InfBondConfig d` is compact Hausdorff by Tychonoff's theorem (since `Bool` is finite discrete). -/
example (d : ℕ) : CompactSpace (InfBondConfig d) := inferInstance

/-- `InfBondConfig d` carries the canonical product σ-algebra `MeasurableSpace.pi`. -/
example (d : ℕ) : MeasurableSpace (InfBondConfig d) := inferInstance

/-- Coordinate projection `ω ↦ ω u v` is measurable on `InfBondConfig d`. -/
lemma measurable_bondEval {d : ℕ} (u v : LatVertex d) :
    Measurable (fun ω : InfBondConfig d => ω u v) :=
  (measurable_pi_apply v).comp (measurable_pi_apply u)

/-- Single-bond open cylinder event `{ω | ω u v = true}` is measurable. -/
lemma measurableSet_bondOpen {d : ℕ} (u v : LatVertex d) :
    MeasurableSet {ω : InfBondConfig d | ω u v = true} :=
  (measurable_bondEval u v) (MeasurableSet.singleton true)

/-- Symmetric open lattice edge event `{ω | (latOpenGraph ω).Adj u v}` is measurable. -/
lemma measurableSet_latOpenAdj {d : ℕ} (u v : LatVertex d) :
    MeasurableSet {ω : InfBondConfig d | (latOpenGraph ω).Adj u v} := by
  by_cases hadj : latAdj u v
  · have heq : {ω : InfBondConfig d | (latOpenGraph ω).Adj u v} =
        {ω : InfBondConfig d | ω u v = true} ∩ {ω : InfBondConfig d | ω v u = true} := by
      ext ω
      simp [latOpenGraph, hadj]
    rw [heq]
    exact (measurableSet_bondOpen u v).inter (measurableSet_bondOpen v u)
  · have heq : {ω : InfBondConfig d | (latOpenGraph ω).Adj u v} = ∅ := by
      ext ω
      simp [latOpenGraph, hadj]
    rw [heq]
    exact MeasurableSet.empty

/-- Symmetric open slab edge event `{ω | (slabOpenGraph k ω).Adj u v}` is measurable. -/
lemma measurableSet_slabOpenAdj {d : ℕ} (k : ℕ) (u v : LatVertex d) :
    MeasurableSet {ω : InfBondConfig d | (slabOpenGraph k ω).Adj u v} := by
  by_cases h : inSlab d k u ∧ inSlab d k v
  · have heq : {ω : InfBondConfig d | (slabOpenGraph k ω).Adj u v} =
        {ω : InfBondConfig d | (latOpenGraph ω).Adj u v} := by
      ext ω
      simp [slabOpenGraph, h.1, h.2]
    rw [heq]
    exact measurableSet_latOpenAdj u v
  · have heq : {ω : InfBondConfig d | (slabOpenGraph k ω).Adj u v} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, slabOpenGraph, mem_empty_iff_false, iff_false]
      rintro ⟨hu, hv, _⟩
      exact h ⟨hu, hv⟩
    rw [heq]
    exact MeasurableSet.empty

end InfiniteConfigSpace

/-! ### Part 2: Exact Measurability of Reachability & Percolation Events -/

section PercolationMeasurability

/-- Recursive predicate: `l` is a valid list of intermediate vertices forming an open
    walk from `u` to `v` in graph `G`. -/
def isWalkList {V : Type*} (G : SimpleGraph V) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, w :: rest => G.Adj u w ∧ isWalkList G w v rest

lemma isWalkList_of_walk {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∃ l : List V, isWalkList G u v l := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | @cons a b c hadj _ ih =>
    rcases ih with ⟨l, hl⟩
    exact ⟨b :: l, hadj, hl⟩

lemma reachable_of_isWalkList {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ l : List V, isWalkList G u v l → G.Reachable u v
  | [], h => by subst h; exact SimpleGraph.Reachable.refl u
  | w :: rest, ⟨hadj, hrest⟩ =>
    (SimpleGraph.Adj.reachable hadj).trans (reachable_of_isWalkList rest hrest)

lemma reachable_iff_exists_walkList {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.Reachable u v ↔ ∃ l : List V, isWalkList G u v l := by
  constructor
  · rintro ⟨p⟩
    exact isWalkList_of_walk p
  · rintro ⟨l, hl⟩
    exact reachable_of_isWalkList l hl

/-- Measurability of a fixed-list open walk in `latOpenGraph ω`. -/
lemma measurableSet_isWalkList_lat {d : ℕ} :
    ∀ (l : List (LatVertex d)) (u v : LatVertex d),
      MeasurableSet {ω : InfBondConfig d | isWalkList (latOpenGraph ω) u v l}
  | [], u, v => by
    by_cases h : u = v
    · have : {ω : InfBondConfig d | isWalkList (latOpenGraph ω) u v []} = Set.univ := by
        ext ω; simp [isWalkList, h]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : InfBondConfig d | isWalkList (latOpenGraph ω) u v []} = ∅ := by
        ext ω; simp [isWalkList, h]
      rw [this]; exact MeasurableSet.empty
  | w :: rest, u, v => by
    have heq : {ω : InfBondConfig d | isWalkList (latOpenGraph ω) u v (w :: rest)} =
        {ω : InfBondConfig d | (latOpenGraph ω).Adj u w} ∩
        {ω : InfBondConfig d | isWalkList (latOpenGraph ω) w v rest} := by
      ext ω; rfl
    rw [heq]
    exact (measurableSet_latOpenAdj u w).inter (measurableSet_isWalkList_lat rest w v)

/-- Measurability of a fixed-list open walk in `slabOpenGraph k ω`. -/
lemma measurableSet_isWalkList_slab {d : ℕ} (k : ℕ) :
    ∀ (l : List (LatVertex d)) (u v : LatVertex d),
      MeasurableSet {ω : InfBondConfig d | isWalkList (slabOpenGraph k ω) u v l}
  | [], u, v => by
    by_cases h : u = v
    · have : {ω : InfBondConfig d | isWalkList (slabOpenGraph k ω) u v []} = Set.univ := by
        ext ω; simp [isWalkList, h]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : InfBondConfig d | isWalkList (slabOpenGraph k ω) u v []} = ∅ := by
        ext ω; simp [isWalkList, h]
      rw [this]; exact MeasurableSet.empty
  | w :: rest, u, v => by
    have heq : {ω : InfBondConfig d | isWalkList (slabOpenGraph k ω) u v (w :: rest)} =
        {ω : InfBondConfig d | (slabOpenGraph k ω).Adj u w} ∩
        {ω : InfBondConfig d | isWalkList (slabOpenGraph k ω) w v rest} := by
      ext ω; rfl
    rw [heq]
    exact (measurableSet_slabOpenAdj k u w).inter (measurableSet_isWalkList_slab k rest w v)

/-- Reachability `{ω | u ↔ v in 𝕃^d}` is measurable on `InfBondConfig d`. -/
theorem measurableSet_latReachable {d : ℕ} (u v : LatVertex d) :
    MeasurableSet {ω : InfBondConfig d | (latOpenGraph ω).Reachable u v} := by
  have heq : {ω : InfBondConfig d | (latOpenGraph ω).Reachable u v} =
      ⋃ l : List (LatVertex d), {ω : InfBondConfig d | isWalkList (latOpenGraph ω) u v l} := by
    ext ω
    simp [reachable_iff_exists_walkList]
  rw [heq]
  exact MeasurableSet.iUnion (fun l => measurableSet_isWalkList_lat l u v)

/-- Reachability `{ω | u ↔ v in S_k}` is measurable on `InfBondConfig d`. -/
theorem measurableSet_slabReachable {d : ℕ} (k : ℕ) (u v : LatVertex d) :
    MeasurableSet {ω : InfBondConfig d | (slabOpenGraph k ω).Reachable u v} := by
  have heq : {ω : InfBondConfig d | (slabOpenGraph k ω).Reachable u v} =
      ⋃ l : List (LatVertex d), {ω : InfBondConfig d | isWalkList (slabOpenGraph k ω) u v l} := by
    ext ω
    simp [reachable_iff_exists_walkList]
  rw [heq]
  exact MeasurableSet.iUnion (fun l => measurableSet_isWalkList_slab k l u v)

/-- The bulk percolation event `{0 ↔ ∞ in 𝕃^d}` as a subset of `InfBondConfig d`. -/
def bulkPercolationEvent (d : ℕ) : Set (InfBondConfig d) :=
  {ω | PercolatesIn (latOpenGraph ω)}

/-- The slab percolation event `{0 ↔ ∞ in S_k}` as a subset of `InfBondConfig d`. -/
def slabPercolationEvent (d k : ℕ) : Set (InfBondConfig d) :=
  {ω | PercolatesIn (slabOpenGraph k ω)}

/-- **Exact measurability of `{0 ↔ ∞ in 𝕃^d}`** on `InfBondConfig d`. -/
theorem measurableSet_bulkPercolationEvent (d : ℕ) :
    MeasurableSet (bulkPercolationEvent d) := by
  have heq : bulkPercolationEvent d =
      ⋂ R : ℕ, ⋃ v : LatVertex d,
        {ω : InfBondConfig d | farFromOrigin R v ∧ (latOpenGraph ω).Reachable (latOrigin d) v} := by
    ext ω
    simp [bulkPercolationEvent, PercolatesIn]
  rw [heq]
  refine MeasurableSet.iInter fun R => MeasurableSet.iUnion fun v => ?_
  by_cases hfar : farFromOrigin R v
  · have : {ω : InfBondConfig d | farFromOrigin R v ∧ (latOpenGraph ω).Reachable (latOrigin d) v} =
        {ω : InfBondConfig d | (latOpenGraph ω).Reachable (latOrigin d) v} := by
      ext ω; simp [hfar]
    rw [this]
    exact measurableSet_latReachable (latOrigin d) v
  · have : {ω : InfBondConfig d | farFromOrigin R v ∧ (latOpenGraph ω).Reachable (latOrigin d) v} = ∅ := by
      ext ω; simp [hfar]
    rw [this]
    exact MeasurableSet.empty

/-- **Exact measurability of `{0 ↔ ∞ in S_k}`** on `InfBondConfig d`. -/
theorem measurableSet_slabPercolationEvent (d k : ℕ) :
    MeasurableSet (slabPercolationEvent d k) := by
  have heq : slabPercolationEvent d k =
      ⋂ R : ℕ, ⋃ v : LatVertex d,
        {ω : InfBondConfig d | farFromOrigin R v ∧ (slabOpenGraph k ω).Reachable (latOrigin d) v} := by
    ext ω
    simp [slabPercolationEvent, PercolatesIn]
  rw [heq]
  refine MeasurableSet.iInter fun R => MeasurableSet.iUnion fun v => ?_
  by_cases hfar : farFromOrigin R v
  · have : {ω : InfBondConfig d | farFromOrigin R v ∧ (slabOpenGraph k ω).Reachable (latOrigin d) v} =
        {ω : InfBondConfig d | (slabOpenGraph k ω).Reachable (latOrigin d) v} := by
      ext ω; simp [hfar]
    rw [this]
    exact measurableSet_slabReachable k (latOrigin d) v
  · have : {ω : InfBondConfig d | farFromOrigin R v ∧ (slabOpenGraph k ω).Reachable (latOrigin d) v} = ∅ := by
      ext ω; simp [hfar]
    rw [this]
    exact MeasurableSet.empty

end PercolationMeasurability

/-! ### Part 3: Increasing Events, Stochastic Dominance & Boundary Witnesses -/

section IncreasingEventsAndWitnesses

/-- An event `A ⊆ InfBondConfig d` is increasing if opening more bonds preserves membership. -/
def IsIncreasingEvent {d : ℕ} (A : Set (InfBondConfig d)) : Prop :=
  ∀ ⦃ω₁ ω₂ : InfBondConfig d⦄, ω₁ ≤ ω₂ → ω₁ ∈ A → ω₂ ∈ A

lemma latOpenGraph_mono {d : ℕ} {ω₁ ω₂ : InfBondConfig d} (hle : ω₁ ≤ ω₂) :
    latOpenGraph ω₁ ≤ latOpenGraph ω₂ := by
  intro u v ⟨hadj, h1, h2⟩
  refine ⟨hadj, ?_, ?_⟩
  · have := hle u v; rw [h1] at this; exact Bool.eq_true_of_true_le this
  · have := hle v u; rw [h2] at this; exact Bool.eq_true_of_true_le this

lemma slabOpenGraph_mono_config {d : ℕ} (k : ℕ) {ω₁ ω₂ : InfBondConfig d} (hle : ω₁ ≤ ω₂) :
    slabOpenGraph k ω₁ ≤ slabOpenGraph k ω₂ :=
  fun _ _ ⟨hu, hv, hadj⟩ => ⟨hu, hv, latOpenGraph_mono hle hadj⟩

theorem bulkPercolationEvent_increasing (d : ℕ) :
    IsIncreasingEvent (bulkPercolationEvent d) := by
  intro ω₁ ω₂ hle hperc R
  rcases hperc R with ⟨v, hfar, hreach⟩
  exact ⟨v, hfar, reachable_of_le (latOpenGraph_mono hle) hreach⟩

theorem slabPercolationEvent_increasing (d k : ℕ) :
    IsIncreasingEvent (slabPercolationEvent d k) := by
  intro ω₁ ω₂ hle hperc R
  rcases hperc R with ⟨v, hfar, hreach⟩
  exact ⟨v, hfar, reachable_of_le (slabOpenGraph_mono_config k hle) hreach⟩

lemma slabPercolationEvent_subset_bulk (d k : ℕ) :
    slabPercolationEvent d k ⊆ bulkPercolationEvent d :=
  fun ω h => percolates_slab_implies_lattice k ω h

lemma slabPercolationEvent_mono_k {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    slabPercolationEvent d k₁ ⊆ slabPercolationEvent d k₂ :=
  fun ω h => percolates_slab_mono_k hle ω h

/-- Measure-theoretic stochastic dominance `μ ≤_st ν` on `InfBondConfig d`. -/
def MeasureStochDom {d : ℕ} (μ ν : Measure (InfBondConfig d)) : Prop :=
  ∀ A : Set (InfBondConfig d), MeasurableSet A → IsIncreasingEvent A → μ A ≤ ν A

lemma measureStochDom_refl {d : ℕ} (μ : Measure (InfBondConfig d)) : MeasureStochDom μ μ :=
  fun _ _ _ => le_rfl

lemma measureStochDom_trans {d : ℕ} {μ₁ μ₂ μ₃ : Measure (InfBondConfig d)}
    (h12 : MeasureStochDom μ₁ μ₂) (h23 : MeasureStochDom μ₂ μ₃) : MeasureStochDom μ₁ μ₃ :=
  fun A hA hinc => le_trans (h12 A hA hinc) (h23 A hA hinc)

/-- The all-closed configuration `ω ≡ false`. -/
def allClosedConfig (d : ℕ) : InfBondConfig d := fun _ _ => false

/-- The all-open configuration `ω ≡ true`. -/
def allOpenConfig (d : ℕ) : InfBondConfig d := fun _ _ => true

/-- **All-closed witness**: `ω ≡ false` never percolates in `𝕃^d`. -/
theorem allClosed_not_percolates (d : ℕ) :
    allClosedConfig d ∉ bulkPercolationEvent d := by
  intro hperc
  rcases hperc 1 with ⟨v, hfar, hreach⟩
  rcases reachable_iff_exists_walkList.mp hreach with ⟨l, hl⟩
  cases l with
  | nil =>
    have heq : latOrigin d = v := hl
    subst heq
    rcases hfar with ⟨i, hi⟩
    simp [latOrigin] at hi
  | cons w rest =>
    have hadj := hl.1
    simp [latOpenGraph, allClosedConfig] at hadj

/-- **All-open witness**: for `d ≥ 1` and `k ≥ 1`, `ω ≡ true` percolates in `S_k`
    via the straight ray `(0,0,…,0) → (1,0,…,0) → … → (R,0,…,0)`. -/
theorem allOpen_percolates_slab {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    allOpenConfig d ∈ slabPercolationEvent d k := by
  intro R
  let e0 : Fin d := ⟨0, hd⟩
  let ray : ℕ → LatVertex d := fun n i => if i = e0 then (n : ℤ) else 0
  have hray_slab : ∀ n : ℕ, inSlab d k (ray n) := by
    intro n i hi
    have hne : i ≠ e0 := by
      intro heq
      subst heq
      simp [e0] at hi
    simp only [ray, hne, ↓reduceIte]
    exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < k)⟩
  have hray_reach : ∀ n : ℕ, (slabOpenGraph k (allOpenConfig d)).Reachable (latOrigin d) (ray n) := by
    intro n
    induction n with
    | zero =>
      have h0 : ray 0 = latOrigin d := by
        funext i; dsimp [ray, latOrigin]; split_ifs <;> rfl
      rw [h0]
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      refine ⟨hray_slab n, hray_slab (n + 1), ?_, rfl, rfl⟩
      refine ⟨e0, ?_, ?_⟩
      · intro j hj; simp [ray, hj]
      · simp [ray, e0]
  refine ⟨ray R, ?_, hray_reach R⟩
  refine ⟨e0, ?_⟩
  simp [ray, e0]

/-- All-open configuration percolates in `𝕃^d` for `d ≥ 1`. -/
theorem allOpen_percolates_bulk {d : ℕ} (hd : 1 ≤ d) :
    allOpenConfig d ∈ bulkPercolationEvent d :=
  slabPercolationEvent_subset_bulk d 1 (allOpen_percolates_slab hd le_rfl)

end IncreasingEventsAndWitnesses

/-! ### Part 4: Instantiating `PercolationModel` from Concrete Infinite-Volume Measures -/

section ConcreteInfiniteVolumeModel

/-- A concrete family of infinite-volume probability measures (`MeasureTheory.Measure`)
    on `InfBondConfig d`, modeling the wired bulk random-cluster measure `ϕ_{𝕃^d, p, q}^w`
    and free slab random-cluster measures `ϕ_{S_k, p, q}^f`. -/
structure InfiniteVolumeFKFamily where
  d : ℕ
  q : ℕ
  hd : 3 ≤ d
  hq : 2 ≤ q
  /-- Bulk wired measure `μ_bulk p` on `InfBondConfig d`. -/
  μ_bulk : ℝ → Measure (InfBondConfig d)
  /-- Slab free measure `μ_slab k p` on `InfBondConfig d`. -/
  μ_slab : ℕ → ℝ → Measure (InfBondConfig d)
  μ_bulk_prob : ∀ p, IsProbabilityMeasure (μ_bulk p)
  μ_slab_prob : ∀ k p, IsProbabilityMeasure (μ_slab k p)
  /-- Stochastic monotonicity in `p` (inherited from `fk_monotone_in_p`). -/
  μ_bulk_mono : ∀ ⦃p₁ p₂⦄, p₁ ≤ p₂ → MeasureStochDom (μ_bulk p₁) (μ_bulk p₂)
  μ_slab_mono_p : ∀ k ⦃p₁ p₂⦄, p₁ ≤ p₂ → MeasureStochDom (μ_slab k p₁) (μ_slab k p₂)
  /-- Stochastic monotonicity in slab thickness `k`. -/
  μ_slab_mono_k : ∀ p ⦃k₁ k₂⦄, k₁ ≤ k₂ → MeasureStochDom (μ_slab k₁ p) (μ_slab k₂ p)
  /-- Domain dominance: free slab measure is stochastically dominated by wired bulk measure. -/
  μ_slab_le_bulk : ∀ k p, MeasureStochDom (μ_slab k p) (μ_bulk p)
  /-- Degenerate boundary laws at `p = 0` (all closed) and `p = 1` (all open). -/
  μ_bulk_zero : μ_bulk 0 = Measure.dirac (allClosedConfig d)
  μ_bulk_one : μ_bulk 1 = Measure.dirac (allOpenConfig d)
  μ_slab_one : μ_slab 1 1 = Measure.dirac (allOpenConfig d)

attribute [instance] InfiniteVolumeFKFamily.μ_bulk_prob InfiniteVolumeFKFamily.μ_slab_prob

/-- Helper: `μ A` is finite (in fact `≤ 1`) for any probability measure `μ`. -/
lemma prob_measure_ne_top {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) : μ A ≠ ⊤ :=
  measure_ne_top μ A

/-- **Concrete `PercolationModel` construction** directly from an `InfiniteVolumeFKFamily`
    of Mathlib probability measures on `InfBondConfig d`. Every field of `PercolationModel`
    is proved from `MeasureTheory.Measure`, event measurability, and stochastic dominance. -/
noncomputable def InfiniteVolumeFKFamily.toPercolationModel (F : InfiniteVolumeFKFamily) :
    PercolationModel where
  d := F.d
  q := F.q
  hd := F.hd
  hq := F.hq
  θ := fun p => (F.μ_bulk p (bulkPercolationEvent F.d)).toReal
  θ_hat := fun k p => (F.μ_slab k p (slabPercolationEvent F.d k)).toReal
  θ_nonneg := fun _ => ENNReal.toReal_nonneg
  θ_le_one := fun p => by
    have hle : F.μ_bulk p (bulkPercolationEvent F.d) ≤ 1 := by
      have := prob_le_one (μ := F.μ_bulk p) (s := bulkPercolationEvent F.d)
      exact this
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
    simpa using h
  θ_mono := fun p₁ p₂ hp =>
    ENNReal.toReal_mono (prob_measure_ne_top (F.μ_bulk p₂) _)
      (F.μ_bulk_mono hp _ (measurableSet_bulkPercolationEvent F.d) (bulkPercolationEvent_increasing F.d))
  θ_zero := by
    rw [F.μ_bulk_zero, Measure.dirac_apply' _ (measurableSet_bulkPercolationEvent F.d)]
    simp [Set.indicator_of_notMem (allClosed_not_percolates F.d)]
  θ_one_pos := by
    rw [F.μ_bulk_one, Measure.dirac_apply' _ (measurableSet_bulkPercolationEvent F.d)]
    have hmem : allOpenConfig F.d ∈ bulkPercolationEvent F.d :=
      allOpen_percolates_bulk (by have := F.hd; omega : 1 ≤ F.d)
    simp [Set.indicator_of_mem hmem]
  θ_hat_nonneg := fun _ _ => ENNReal.toReal_nonneg
  θ_hat_mono_p := fun k p₁ p₂ hp =>
    ENNReal.toReal_mono (prob_measure_ne_top (F.μ_slab k p₂) _)
      (F.μ_slab_mono_p k hp _ (measurableSet_slabPercolationEvent F.d k)
        (slabPercolationEvent_increasing F.d k))
  θ_hat_mono_k := fun p k₁ k₂ hk => by
    have h1 : F.μ_slab k₁ p (slabPercolationEvent F.d k₁) ≤
        F.μ_slab k₂ p (slabPercolationEvent F.d k₁) :=
      F.μ_slab_mono_k p hk _ (measurableSet_slabPercolationEvent F.d k₁)
        (slabPercolationEvent_increasing F.d k₁)
    have h2 : F.μ_slab k₂ p (slabPercolationEvent F.d k₁) ≤
        F.μ_slab k₂ p (slabPercolationEvent F.d k₂) :=
      measure_mono (slabPercolationEvent_mono_k hk)
    exact ENNReal.toReal_mono (prob_measure_ne_top (F.μ_slab k₂ p) _) (le_trans h1 h2)
  θ_hat_le_θ := fun k p => by
    have h1 : F.μ_slab k p (slabPercolationEvent F.d k) ≤
        F.μ_bulk p (slabPercolationEvent F.d k) :=
      F.μ_slab_le_bulk k p _ (measurableSet_slabPercolationEvent F.d k)
        (slabPercolationEvent_increasing F.d k)
    have h2 : F.μ_bulk p (slabPercolationEvent F.d k) ≤
        F.μ_bulk p (bulkPercolationEvent F.d) :=
      measure_mono (slabPercolationEvent_subset_bulk F.d k)
    exact ENNReal.toReal_mono (prob_measure_ne_top (F.μ_bulk p) _) (le_trans h1 h2)
  θ_hat_one_pos := by
    refine ⟨1, le_rfl, ?_⟩
    rw [F.μ_slab_one, Measure.dirac_apply' _ (measurableSet_slabPercolationEvent F.d 1)]
    have hmem : allOpenConfig F.d ∈ slabPercolationEvent F.d 1 :=
      allOpen_percolates_slab (by have := F.hd; omega : 1 ≤ F.d) le_rfl
    simp [Set.indicator_of_mem hmem]

/-- **Concrete Domain Monotonicity (`p_c ≤ p_hat_c`)** for any `InfiniteVolumeFKFamily`. -/
theorem InfiniteVolumeFKFamily.p_c_le_p_hat_c (F : InfiniteVolumeFKFamily) :
    F.toPercolationModel.p_c ≤ F.toPercolationModel.p_hat_c :=
  domain_monotonicity_p_c_le_p_hat_c F.toPercolationModel

/-- **Concrete Theorem 1.1 (`p_hat_c = p_c`)** for any `InfiniteVolumeFKFamily`
    satisfying the asymptotic block-crossing & sprinkling Peierls estimates. -/
theorem InfiniteVolumeFKFamily.thm_1_1 (F : InfiniteVolumeFKFamily)
    (h_asymp : ∀ p : ℝ, F.toPercolationModel.p_c < p → p < 1 →
      ∃ (k : ℕ → ℕ) (η : ℕ → ℝ) (C ρ : ℝ) (Mcut : ℕ → ℕ),
        (∀ L, 1 ≤ L → 1 ≤ k L) ∧
        (∀ L, 0 ≤ η L) ∧
        Tendsto η atTop (nhds 0) ∧
        0 ≤ C ∧
        0 ≤ ρ ∧ ρ < 1 ∧
        Tendsto Mcut atTop atTop ∧
        ∀ L, 1 ≤ L →
          let δ := η L + 4 * C * ρ ^ Mcut L
          δ ≤ 1 / 9 →
            1 - (∑' j : ℕ, ((j + 4 : ℕ) : ℝ) * (3 * δ) ^ (j + 4)) ≤
              F.toPercolationModel.θ_hat (k L) p) :
    F.toPercolationModel.p_hat_c = F.toPercolationModel.p_c :=
  thm_1_1_from_asymptotic_block_estimates F.toPercolationModel h_asymp

/-- **Non-vacuity witness**: `InfiniteVolumeFKFamily` is genuinely inhabited by a
    concrete family of `MeasureTheory.Measure` probability measures on `InfBondConfig d`
    (step transition from `dirac allClosedConfig` to `dirac allOpenConfig` at `p = 1/2`),
    confirming zero contradictory hypotheses in the interface. -/
noncomputable def witnessFKFamily (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    InfiniteVolumeFKFamily where
  d := d
  q := q
  hd := hd
  hq := hq
  μ_bulk := fun p =>
    if p < 1 / 2 then Measure.dirac (allClosedConfig d) else Measure.dirac (allOpenConfig d)
  μ_slab := fun _ p =>
    if p < 1 / 2 then Measure.dirac (allClosedConfig d) else Measure.dirac (allOpenConfig d)
  μ_bulk_prob := fun p => by split_ifs <;> infer_instance
  μ_slab_prob := fun _ p => by split_ifs <;> infer_instance
  μ_bulk_mono := fun p₁ p₂ hp A hA hinc => by
    by_cases h1 : p₁ < 1 / 2 <;> by_cases h2 : p₂ < 1 / 2
    · simp only [h1, h2, ↓reduceIte, le_rfl]
    · simp only [h1, h2, ↓reduceIte]
      rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      by_cases hmem : allClosedConfig d ∈ A
      · have hopen : allOpenConfig d ∈ A := hinc (fun _ _ => Bool.false_le _) hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hopen]
      · simp [Set.indicator_of_notMem hmem]
    · exfalso; linarith
    · simp only [h1, h2, ↓reduceIte, le_rfl]
  μ_slab_mono_p := fun _ p₁ p₂ hp A hA hinc => by
    by_cases h1 : p₁ < 1 / 2 <;> by_cases h2 : p₂ < 1 / 2
    · simp only [h1, h2, ↓reduceIte, le_rfl]
    · simp only [h1, h2, ↓reduceIte]
      rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      by_cases hmem : allClosedConfig d ∈ A
      · have hopen : allOpenConfig d ∈ A := hinc (fun _ _ => Bool.false_le _) hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hopen]
      · simp [Set.indicator_of_notMem hmem]
    · exfalso; linarith
    · simp only [h1, h2, ↓reduceIte, le_rfl]
  μ_slab_mono_k := fun _ _ _ _ => measureStochDom_refl _
  μ_slab_le_bulk := fun _ _ => measureStochDom_refl _
  μ_bulk_zero := by simp
  μ_bulk_one := by norm_num
  μ_slab_one := by norm_num

end ConcreteInfiniteVolumeModel

end SlabPercolation
