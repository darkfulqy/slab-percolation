/-
  SlabPercolation/WeakLimitCompactness.lean
  =============================================================================
  Zero-axiom weak-limit subsequential compactness and Carathéodory extension on
  the Tychonoff compact product space `InfBondConfig d = LatVertex d → LatVertex d → Bool`,
  bridging finite-volume FK distributions (`FinDist`) to infinite-volume probability
  measures (`MeasureTheory.Measure (InfBondConfig d)`).

  Contents:
    1. Clopen cylinder algebra `IsCylinder`:
       - Closure under `∅`, `univ`, `ᶜ`, `∩`, `∪`, `\`, and single-bond events
       - `IsCylinder.isOpen`, `IsCylinder.isClosed`, `IsCylinder.isCompact`
       - `countable_cylinder`: `{s : Set (InfBondConfig d) // IsCylinder s}` is `Countable`
    2. Compactness-driven Carathéodory extension (`cylinderContentToMeasure`):
       - Any finitely additive probability content on `IsCylinder` is automatically
         σ-subadditive by Tychonoff compactness of `InfBondConfig d`, and extends
         to a genuine `MeasureTheory.Measure (InfBondConfig d)` with
         `IsProbabilityMeasure` agreeing on every cylinder set.
    3. Subsequential weak compactness (`exists_weak_subseq_limit`):
       - Every sequence `μ_seq : ℕ → Measure (InfBondConfig d)` of probability measures
         admits a strictly increasing subsequence `φ : ℕ → ℕ` and a limit probability
         measure `μ` such that `μ_seq (φ n) s → μ s` for every cylinder event `s`.
    4. Finite-volume distribution embedding & preservation of stochastic dominance:
       - `embedFinDist`: embeds any `FinDist (E → Bool)` into `Measure (InfBondConfig d)`
         with boundary condition `ξ` (`IsProbabilityMeasure`)
       - `weak_limit_preserves_cylinder_dom`: weak limits preserve increasing-cylinder
         stochastic dominance
       - `cylinder_dom_implies_bulk_percolation_le` &
         `cylinder_dom_implies_slab_percolation_le`: increasing-cylinder dominance
         passes directly through monotone continuity to `{0 ↔ ∞ in 𝕃^d}` and
         `{0 ↔ ∞ in S_k}`!
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteFKG
import SlabPercolation.InfiniteMeasure
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Topology.Sequences

open scoped BigOperators ENNReal
open Finset Real MeasureTheory Set Filter Topology

namespace SlabPercolation

/-! ### Part 1: Clopen Cylinder Algebra & Countability on `InfBondConfig d` -/

section CylinderAlgebra

/-- A set `s ⊆ InfBondConfig d` is a cylinder event if membership depends only on
    finitely many directed bond coordinates `F : Finset (LatVertex d × LatVertex d)`. -/
def IsCylinder {d : ℕ} (s : Set (InfBondConfig d)) : Prop :=
  ∃ F : Finset (LatVertex d × LatVertex d),
    ∀ ω₁ ω₂ : InfBondConfig d,
      (∀ e ∈ F, ω₁ e.1 e.2 = ω₂ e.1 e.2) → (ω₁ ∈ s ↔ ω₂ ∈ s)

lemma isCylinder_empty {d : ℕ} : IsCylinder (∅ : Set (InfBondConfig d)) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

lemma isCylinder_univ {d : ℕ} : IsCylinder (Set.univ : Set (InfBondConfig d)) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

lemma isCylinder_compl {d : ℕ} {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    IsCylinder sᶜ := by
  rcases hs with ⟨F, hF⟩
  exact ⟨F, fun ω₁ ω₂ heq => not_congr (hF ω₁ ω₂ heq)⟩

lemma isCylinder_inter {d : ℕ} {s t : Set (InfBondConfig d)}
    (hs : IsCylinder s) (ht : IsCylinder t) : IsCylinder (s ∩ t) := by
  classical
  rcases hs with ⟨Fs, hFs⟩
  rcases ht with ⟨Ft, hFt⟩
  refine ⟨Fs ∪ Ft, fun ω₁ ω₂ heq => ?_⟩
  have h1 := hFs ω₁ ω₂ (fun e he => heq e (Finset.mem_union_left Ft he))
  have h2 := hFt ω₁ ω₂ (fun e he => heq e (Finset.mem_union_right Fs he))
  exact and_congr h1 h2

lemma isCylinder_union {d : ℕ} {s t : Set (InfBondConfig d)}
    (hs : IsCylinder s) (ht : IsCylinder t) : IsCylinder (s ∪ t) := by
  classical
  rcases hs with ⟨Fs, hFs⟩
  rcases ht with ⟨Ft, hFt⟩
  refine ⟨Fs ∪ Ft, fun ω₁ ω₂ heq => ?_⟩
  have h1 := hFs ω₁ ω₂ (fun e he => heq e (Finset.mem_union_left Ft he))
  have h2 := hFt ω₁ ω₂ (fun e he => heq e (Finset.mem_union_right Fs he))
  exact or_congr h1 h2

lemma isCylinder_diff {d : ℕ} {s t : Set (InfBondConfig d)}
    (hs : IsCylinder s) (ht : IsCylinder t) : IsCylinder (s \ t) :=
  isCylinder_inter hs (isCylinder_compl ht)

lemma isCylinder_biUnion {d : ℕ} {ι : Type*} (I : Finset ι) (t : ι → Set (InfBondConfig d))
    (ht : ∀ i ∈ I, IsCylinder (t i)) : IsCylinder (⋃ i ∈ I, t i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact isCylinder_empty
  | @insert a I ha ih =>
    have heq : (⋃ i ∈ insert a I, t i) = t a ∪ ⋃ i ∈ I, t i := by
      ext ω; simp
    rw [heq]
    exact isCylinder_union (ht a (Finset.mem_insert_self a I))
      (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)))

lemma isCylinder_bondEq {d : ℕ} (u v : LatVertex d) (b : Bool) :
    IsCylinder {ω : InfBondConfig d | ω u v = b} := by
  refine ⟨{(u, v)}, fun ω₁ ω₂ heq => ?_⟩
  have h := heq (u, v) (Finset.mem_singleton_self (u, v))
  simp only [mem_setOf_eq, h]

lemma isCylinder_bondOpen {d : ℕ} (u v : LatVertex d) :
    IsCylinder {ω : InfBondConfig d | ω u v = true} :=
  isCylinder_bondEq u v true

/-- Every cylinder set in `InfBondConfig d` is open in the product topology. -/
theorem IsCylinder.isOpen {d : ℕ} {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    IsOpen s := by
  rcases hs with ⟨F, hF⟩
  rw [isOpen_iff_forall_mem_open]
  intro ω hω
  let U : Set (InfBondConfig d) := ⋂ e ∈ F, {ω' : InfBondConfig d | ω' e.1 e.2 = ω e.1 e.2}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro ω' hω'
    have heq : ∀ e ∈ F, ω' e.1 e.2 = ω e.1 e.2 := by
      intro e he
      have := Set.mem_iInter₂.mp hω' e he
      exact this
    exact (hF ω' ω heq).mpr hω
  · refine isOpen_biInter_finset fun e _ => ?_
    have hcont : Continuous (fun ω' : InfBondConfig d => ω' e.1 e.2) :=
      (continuous_apply e.2).comp (continuous_apply e.1)
    exact isOpen_discrete ({ω e.1 e.2} : Set Bool) |>.preimage hcont
  · simp [U]

/-- Every cylinder set in `InfBondConfig d` is closed in the product topology. -/
theorem IsCylinder.isClosed {d : ℕ} {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    IsClosed s :=
  isOpen_compl_iff.mp (isCylinder_compl hs).isOpen

/-- Every cylinder set in `InfBondConfig d` is compact (closed subset of Tychonoff compact space). -/
theorem IsCylinder.isCompact {d : ℕ} {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    IsCompact s :=
  hs.isClosed.isCompact

/-- Every cylinder set in `InfBondConfig d` is measurable in `MeasurableSpace.pi`. -/
theorem IsCylinder.measurableSet {d : ℕ} {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    MeasurableSet s := by
  classical
  rcases hs with ⟨F, hF⟩
  let restrictF : InfBondConfig d → (F → Bool) := fun ω e => ω e.1.1 e.1.2
  have hmeas : Measurable restrictF := by
    exact measurable_pi_iff.mpr fun e => measurable_bondEval e.1.1 e.1.2
  let A : Set (F → Bool) := restrictF '' s
  have heq : s = restrictF ⁻¹' A := by
    ext ω
    constructor
    · intro hω; exact ⟨ω, hω, rfl⟩
    · rintro ⟨ω', hω', hres⟩
      have hcoord : ∀ e ∈ F, ω' e.1 e.2 = ω e.1 e.2 := fun e he => congrFun hres ⟨e, he⟩
      exact (hF ω' ω hcoord).mp hω'
  rw [heq]
  exact hmeas (Set.to_countable A).measurableSet

/-- **Countability of the cylinder algebra**: there are only countably many cylinder sets
    on `InfBondConfig d`. -/
theorem countable_cylinder (d : ℕ) :
    Countable {s : Set (InfBondConfig d) // IsCylinder s} := by
  classical
  let Key := Σ F : Finset (LatVertex d × LatVertex d), Finset (F → Bool)
  have hKey_countable : Countable Key := inferInstance
  let decode : Key → Set (InfBondConfig d) := fun ⟨F, A⟩ =>
    {ω : InfBondConfig d | (fun e : F => ω e.1.1 e.1.2) ∈ A}
  have hsurj : ∀ s : {s : Set (InfBondConfig d) // IsCylinder s}, ∃ k : Key, decode k = s.1 := by
    rintro ⟨s, F, hF⟩
    let A : Finset (F → Bool) := Finset.univ.filter (fun f : F → Bool =>
      (fun u v => if h : (u, v) ∈ F then f ⟨(u, v), h⟩ else false) ∈ s)
    refine ⟨⟨F, A⟩, ?_⟩
    ext ω
    simp only [decode, mem_setOf_eq, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine hF _ ω fun e he => ?_
    simp [he]
  choose inv hinv using hsurj
  have hinj : Function.Injective inv := by
    intro s₁ s₂ heq
    apply Subtype.ext
    rw [← hinv s₁, ← hinv s₂, heq]
  exact hinj.countable

end CylinderAlgebra

/-! ### Part 2: Compactness-Driven Carathéodory Extension on `InfBondConfig d` -/

section CaratheodoryExtension

/-- A finitely additive probability content on the algebra of cylinder sets of `InfBondConfig d`. -/
structure CylinderProbContent (d : ℕ) where
  val : Set (InfBondConfig d) → ℝ≥0∞
  empty : val ∅ = 0
  univ : val Set.univ = 1
  add_disjoint : ∀ ⦃s t : Set (InfBondConfig d)⦄,
    IsCylinder s → IsCylinder t → Disjoint s t → val (s ∪ t) = val s + val t

lemma CylinderProbContent.mono {d : ℕ} (c : CylinderProbContent d)
    {s t : Set (InfBondConfig d)} (hs : IsCylinder s) (ht : IsCylinder t) (hst : s ⊆ t) :
    c.val s ≤ c.val t := by
  have hunion : s ∪ (t \ s) = t := Set.union_diff_cancel hst
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hadd := c.add_disjoint hs (isCylinder_diff ht hs) hdisj
  rw [hunion] at hadd
  rw [hadd]
  exact le_self_add

lemma CylinderProbContent.union_le {d : ℕ} (c : CylinderProbContent d)
    {s t : Set (InfBondConfig d)} (hs : IsCylinder s) (ht : IsCylinder t) :
    c.val (s ∪ t) ≤ c.val s + c.val t := by
  have hunion : s ∪ t = s ∪ (t \ s) := (Set.union_diff_self).symm
  rw [hunion, c.add_disjoint hs (isCylinder_diff ht hs) disjoint_sdiff_self_right]
  exact add_le_add le_rfl (c.mono (isCylinder_diff ht hs) ht Set.diff_subset)

lemma CylinderProbContent.biUnion_le {d : ℕ} (c : CylinderProbContent d)
    {ι : Type*} (I : Finset ι) (t : ι → Set (InfBondConfig d))
    (ht : ∀ i ∈ I, IsCylinder (t i)) :
    c.val (⋃ i ∈ I, t i) ≤ ∑ i ∈ I, c.val (t i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    rw [c.empty]
  | @insert a I ha ih =>
    have heq : (⋃ i ∈ insert a I, t i) = t a ∪ ⋃ i ∈ I, t i := by
      ext ω; simp
    rw [heq, Finset.sum_insert ha]
    have hcylI : IsCylinder (⋃ i ∈ I, t i) :=
      isCylinder_biUnion I t (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    exact le_trans (c.union_le (ht a (Finset.mem_insert_self a I)) hcylI)
      (add_le_add le_rfl (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))))

/-- Raw pre-measure `m` equal to `c.val s` on cylinders and `⊤` elsewhere. -/
noncomputable def CylinderProbContent.preMeasure {d : ℕ} (c : CylinderProbContent d)
    (s : Set (InfBondConfig d)) : ℝ≥0∞ :=
  @ite _ (IsCylinder s) (Classical.propDecidable _) (c.val s) ⊤

lemma CylinderProbContent.preMeasure_empty {d : ℕ} (c : CylinderProbContent d) :
    c.preMeasure ∅ = 0 := by
  unfold preMeasure
  rw [if_pos isCylinder_empty, c.empty]

/-- Outer measure generated by a `CylinderProbContent` via `OuterMeasure.ofFunction`. -/
noncomputable def CylinderProbContent.outerMeasure {d : ℕ} (c : CylinderProbContent d) :
    OuterMeasure (InfBondConfig d) :=
  OuterMeasure.ofFunction c.preMeasure c.preMeasure_empty

/-- Every cylinder set is Carathéodory-measurable for `c.outerMeasure`. -/
lemma CylinderProbContent.isCaratheodory_cylinder {d : ℕ} (c : CylinderProbContent d)
    {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    MeasurableSet[c.outerMeasure.caratheodory] s := by
  apply OuterMeasure.ofFunction_caratheodory
  intro t
  by_cases ht : IsCylinder t
  · unfold preMeasure
    rw [if_pos ht, if_pos (isCylinder_inter ht hs), if_pos (isCylinder_diff ht hs)]
    have hunion : (t ∩ s) ∪ (t \ s) = t := Set.inter_union_diff t s
    have hdisj : Disjoint (t ∩ s) (t \ s) := Set.disjoint_iff.mpr fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => h2 h1
    rw [← c.add_disjoint (isCylinder_inter ht hs) (isCylinder_diff ht hs) hdisj, hunion]
  · unfold preMeasure
    rw [if_neg ht]
    exact le_top

/-- `MeasurableSpace.pi` on `InfBondConfig d` is contained in `c.outerMeasure.caratheodory`. -/
lemma CylinderProbContent.pi_le_caratheodory {d : ℕ} (c : CylinderProbContent d) :
    (inferInstance : MeasurableSpace (InfBondConfig d)) ≤ c.outerMeasure.caratheodory := by
  -- `MeasurableSpace.pi` on `LatVertex d → LatVertex d → Bool` is `⨆ u, comap (eval u) (⨆ v, comap (eval v) ⊤)`
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  refine iSup_le fun v => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  intro A _
  -- Preimage of any `A : Set Bool` under `ω ↦ ω u v` is a cylinder!
  have hcyl : IsCylinder ((fun ω : InfBondConfig d => ω u v) ⁻¹' A) := by
    refine ⟨{(u, v)}, fun ω₁ ω₂ heq => ?_⟩
    have h := heq (u, v) (Finset.mem_singleton_self (u, v))
    simp only [Set.mem_preimage, h]
  exact c.isCaratheodory_cylinder hcyl

/-- **Carathéodory Extension Theorem on `InfBondConfig d`**:
    every finitely additive probability content `c` on the cylinder algebra extends to a
    genuine `MeasureTheory.Measure (InfBondConfig d)`. -/
noncomputable def CylinderProbContent.toMeasure {d : ℕ} (c : CylinderProbContent d) :
    Measure (InfBondConfig d) :=
  c.outerMeasure.toMeasure c.pi_le_caratheodory

/-- **Exact Cylinder Agreement (via Tychonoff Compactness)**:
    `c.toMeasure s = c.val s` for EVERY cylinder set `s`. -/
theorem CylinderProbContent.toMeasure_apply_cylinder {d : ℕ} (c : CylinderProbContent d)
    {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    c.toMeasure s = c.val s := by
  rw [CylinderProbContent.toMeasure, toMeasure_apply _ _ hs.measurableSet]
  apply le_antisymm
  · -- Upper bound: cover `s` by `t 0 = s, t (n+1) = ∅`
    unfold CylinderProbContent.outerMeasure
    rw [OuterMeasure.ofFunction_apply]
    let t : ℕ → Set (InfBondConfig d) := fun n => if n = 0 then s else ∅
    have hcov : s ⊆ ⋃ n : ℕ, t n := fun ω hω => Set.mem_iUnion.mpr ⟨0, by simp [t, hω]⟩
    refine le_trans (iInf_le_of_le t (iInf_le _ hcov)) ?_
    rw [tsum_eq_single 0 (fun n hn => by simp [t, hn, c.preMeasure_empty])]
    simp [t, CylinderProbContent.preMeasure, hs]
  · -- Lower bound: any countable cover of compact `s` by open cylinders has a finite subcover!
    unfold CylinderProbContent.outerMeasure
    rw [OuterMeasure.ofFunction_apply]
    refine le_iInf fun t => le_iInf fun hcov => ?_
    by_cases hall : ∀ n : ℕ, IsCylinder (t n)
    · have hopen : ∀ n : ℕ, IsOpen (t n) := fun n => (hall n).isOpen
      obtain ⟨I, hI⟩ := hs.isCompact.elim_finite_subcover t hopen hcov
      have hcylI : IsCylinder (⋃ n ∈ I, t n) := isCylinder_biUnion I t (fun n _ => hall n)
      calc c.val s
          ≤ c.val (⋃ n ∈ I, t n) := c.mono hs hcylI hI
        _ ≤ ∑ n ∈ I, c.val (t n) := c.biUnion_le I t (fun n _ => hall n)
        _ = ∑ n ∈ I, c.preMeasure (t n) :=
            Finset.sum_congr rfl fun n _ => by simp [CylinderProbContent.preMeasure, hall n]
        _ ≤ ∑' n : ℕ, c.preMeasure (t n) := ENNReal.sum_le_tsum I
    · push_neg at hall
      rcases hall with ⟨n₀, hn₀⟩
      have htop : c.preMeasure (t n₀) = ⊤ := by simp [CylinderProbContent.preMeasure, hn₀]
      calc c.val s ≤ ⊤ := le_top
        _ = c.preMeasure (t n₀) := htop.symm
        _ ≤ ∑' n : ℕ, c.preMeasure (t n) := by simpa using ENNReal.sum_le_tsum ({n₀} : Finset ℕ) (f := fun n => c.preMeasure (t n))

/-- `c.toMeasure` is a genuine `IsProbabilityMeasure`. -/
instance CylinderProbContent.isProbabilityMeasure {d : ℕ} (c : CylinderProbContent d) :
    IsProbabilityMeasure c.toMeasure where
  measure_univ := by
    rw [c.toMeasure_apply_cylinder isCylinder_univ, c.univ]

end CaratheodoryExtension

/-! ### Part 3: Subsequential Weak Compactness (Prokhorov / Cantor Diagonalization) -/

section WeakSubsequentialCompactness

/-- **Subsequential Weak Compactness on `InfBondConfig d`**:
    every sequence `μ_seq : ℕ → Measure (InfBondConfig d)` of probability measures
    admits a strictly increasing subsequence `φ : ℕ → ℕ` and a limit probability
    measure `μ : Measure (InfBondConfig d)` such that for EVERY cylinder event `s`,
      `μ_seq (φ n) s → μ s` (both in `ℝ≥0∞` and via `.toReal` in `ℝ`). -/
theorem exists_weak_subseq_limit {d : ℕ} (μ_seq : ℕ → Measure (InfBondConfig d))
    [∀ n, IsProbabilityMeasure (μ_seq n)] :
    ∃ (φ : ℕ → ℕ) (μ : Measure (InfBondConfig d)),
      StrictMono φ ∧
      IsProbabilityMeasure μ ∧
      ∀ s : Set (InfBondConfig d), IsCylinder s →
        Tendsto (fun n => μ_seq (φ n) s) atTop (nhds (μ s)) := by
  classical
  letI : Countable {s : Set (InfBondConfig d) // IsCylinder s} := countable_cylinder d
  let X := {s : Set (InfBondConfig d) // IsCylinder s} → Set.Icc (0 : ℝ) 1
  -- `X` is a countable product of compact metric spaces `[0, 1]`, hence compact and first-countable!
  haveI : CompactSpace X := inferInstance
  haveI : FirstCountableTopology X := inferInstance
  let u : ℕ → X := fun n s =>
    ⟨(μ_seq n s.1).toReal, ENNReal.toReal_nonneg, by
      have hle : μ_seq n s.1 ≤ 1 := prob_le_one
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
      simpa using h⟩
  obtain ⟨L, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := u) (fun _ => Set.mem_univ _)
  -- Coordinatewise convergence: `(μ_seq (φ n) s).toReal → (L ⟨s, hs⟩).val`
  have hcoord : ∀ (s : Set (InfBondConfig d)) (hs : IsCylinder s),
      Tendsto (fun n => (μ_seq (φ n) s).toReal) atTop (nhds (L ⟨s, hs⟩).val) := by
    intro s hs
    have h1 : Tendsto (fun n => u (φ n) ⟨s, hs⟩) atTop (nhds (L ⟨s, hs⟩)) :=
      (continuous_apply (⟨s, hs⟩ : {s : Set (InfBondConfig d) // IsCylinder s})).continuousAt.tendsto.comp hφ_tend
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  -- Build a `CylinderProbContent` from `L`
  let c : CylinderProbContent d :=
    { val := fun s =>
        if hs : IsCylinder s then ENNReal.ofReal (L ⟨s, hs⟩).val else 0
      empty := by
        rw [dif_pos isCylinder_empty]
        have h0 : Tendsto (fun n => (μ_seq (φ n) ∅).toReal) atTop (nhds 0) := by
          simp [tendsto_const_nhds]
        have hL0 : (L ⟨∅, isCylinder_empty⟩).val = 0 :=
          tendsto_nhds_unique (hcoord ∅ isCylinder_empty) h0
        rw [hL0, ENNReal.ofReal_zero]
      univ := by
        rw [dif_pos isCylinder_univ]
        have h1 : Tendsto (fun n => (μ_seq (φ n) Set.univ).toReal) atTop (nhds 1) := by
          simp [measure_univ, tendsto_const_nhds]
        have hL1 : (L ⟨Set.univ, isCylinder_univ⟩).val = 1 :=
          tendsto_nhds_unique (hcoord Set.univ isCylinder_univ) h1
        rw [hL1, ENNReal.ofReal_one]
      add_disjoint := fun s t hs ht hdisj => by
        rw [dif_pos (isCylinder_union hs ht), dif_pos hs, dif_pos ht]
        have hsum : Tendsto (fun n => (μ_seq (φ n) (s ∪ t)).toReal) atTop
            (nhds ((L ⟨s, hs⟩).val + (L ⟨t, ht⟩).val)) := by
          have heq : (fun n => (μ_seq (φ n) (s ∪ t)).toReal) =
              fun n => (μ_seq (φ n) s).toReal + (μ_seq (φ n) t).toReal := by
            funext n
            rw [measure_union hdisj ht.measurableSet,
                ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
          rw [heq]
          exact (hcoord s hs).add (hcoord t ht)
        have hLadd : (L ⟨s ∪ t, isCylinder_union hs ht⟩).val =
            (L ⟨s, hs⟩).val + (L ⟨t, ht⟩).val :=
          tendsto_nhds_unique (hcoord (s ∪ t) (isCylinder_union hs ht)) hsum
        rw [hLadd, ENNReal.ofReal_add (L ⟨s, hs⟩).2.1 (L ⟨t, ht⟩).2.1] }
  refine ⟨φ, c.toMeasure, hφ_mono, c.isProbabilityMeasure, fun s hs => ?_⟩
  rw [c.toMeasure_apply_cylinder hs]
  dsimp [c]
  rw [dif_pos hs]
  have heq : (fun n => μ_seq (φ n) s) = fun n => ENNReal.ofReal (μ_seq (φ n) s).toReal := by
    funext n
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcoord s hs)

end WeakSubsequentialCompactness

/-! ### Part 4: Finite-Volume Embedding & Weak-Limit Stochastic Dominance -/

section FiniteEmbeddingAndDominance

/-- Embed a finite-box configuration `ω_fin : E → Bool` into `InfBondConfig d` with
    outside boundary condition `ξ : InfBondConfig d`, given an injection `edgeMap : E → LatVertex d × LatVertex d`
    (setting both `(u, v)` and `(v, u)` to `ω_fin e` so `latOpenGraph` is symmetric). -/
noncomputable def embedConfig {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d) (ω_fin : E → Bool) :
    InfBondConfig d :=
  fun u v =>
    if h : ∃ e : E, edgeMap e = (u, v) ∨ edgeMap e = (v, u) then
      ω_fin (Classical.choose h)
    else
      ξ u v

/-- Embed any finite probability distribution `μ_fin : FinDist (E → Bool)` (such as finite-volume
    `fkDist` from `FiniteFKG.lean`) into a genuine `MeasureTheory.Measure (InfBondConfig d)`
    with boundary condition `ξ`. -/
noncomputable def embedFinDist {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    (μ_fin : FinDist (E → Bool)) : Measure (InfBondConfig d) :=
  ∑ ω_fin : E → Bool, ENNReal.ofReal (μ_fin.p ω_fin) • Measure.dirac (embedConfig edgeMap ξ ω_fin)

/-- Every embedded finite-volume distribution is a genuine `IsProbabilityMeasure`. -/
private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Measure.add_apply, ih]

instance embedFinDist_isProbabilityMeasure {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    (μ_fin : FinDist (E → Bool)) :
    IsProbabilityMeasure (embedFinDist edgeMap ξ μ_fin) where
  measure_univ := by
    unfold embedFinDist
    simp only [measure_finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => μ_fin.nonneg ω), μ_fin.sum_eq_one,
      ENNReal.ofReal_one]

open Classical in
/-- Exact evaluation of `embedFinDist` on any measurable event `A ⊆ InfBondConfig d`. -/
lemma embedFinDist_apply {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    (μ_fin : FinDist (E → Bool)) {A : Set (InfBondConfig d)} (hA : MeasurableSet A) :
    embedFinDist edgeMap ξ μ_fin A =
      ∑ ω_fin : E → Bool,
        if embedConfig edgeMap ξ ω_fin ∈ A then ENNReal.ofReal (μ_fin.p ω_fin) else 0 := by
  unfold embedFinDist
  simp only [measure_finset_sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  refine Finset.sum_congr rfl fun ω_fin _ => ?_
  by_cases hmem : embedConfig edgeMap ξ ω_fin ∈ A <;> simp [hmem]

/-- **Increasing-cylinder stochastic dominance**: `μ s ≤ ν s` for every increasing cylinder `s`. -/
def CylinderStochDom {d : ℕ} (μ ν : Measure (InfBondConfig d)) : Prop :=
  ∀ s : Set (InfBondConfig d), IsCylinder s → IsIncreasingEvent s → μ s ≤ ν s

/-- **Weak limits preserve increasing-cylinder stochastic dominance**:
    if `μ_n ≤ ν_n` on increasing cylinders and `μ_n → μ`, `ν_n → ν` on cylinders,
    then `CylinderStochDom μ ν`. -/
theorem weak_limit_preserves_cylinder_dom {d : ℕ}
    {μ_seq ν_seq : ℕ → Measure (InfBondConfig d)} {μ ν : Measure (InfBondConfig d)}
    (hdom : ∀ n, CylinderStochDom (μ_seq n) (ν_seq n))
    (hμ : ∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (μ s)))
    (hν : ∀ s, IsCylinder s → Tendsto (fun n => ν_seq n s) atTop (nhds (ν s))) :
    CylinderStochDom μ ν := by
  intro s hs hinc
  exact le_of_tendsto_of_tendsto (hμ s hs) (hν s hs) (Eventually.of_forall fun n => hdom n s hs hinc)

/-! ### Part 5: Cylinder Dominance Passes Directly to Bulk & Slab Percolation Events -/

/-- Bounded-box open walk event in `𝕃^d`: there exists a vertex `v` at distance `≥ R`
    reachable from `0` by an open walk of length `≤ N` staying inside `[-N, N]^d`. -/
def latReachFarInBox (d R N : ℕ) : Set (InfBondConfig d) :=
  {ω | ∃ v : LatVertex d, farFromOrigin R v ∧
    ∃ l : List (LatVertex d),
      l.length ≤ N ∧
      (∀ w ∈ l, ∀ i : Fin d, |w i| ≤ (N : ℤ)) ∧
      isWalkList (latOpenGraph ω) (latOrigin d) v l}

/-- Bounded-box open walk event in the slab `S_k`. -/
def slabReachFarInBox (d k R N : ℕ) : Set (InfBondConfig d) :=
  {ω | ∃ v : LatVertex d, farFromOrigin R v ∧
    ∃ l : List (LatVertex d),
      l.length ≤ N ∧
      (∀ w ∈ l, ∀ i : Fin d, |w i| ≤ (N : ℤ)) ∧
      isWalkList (slabOpenGraph k ω) (latOrigin d) v l}

/-- Unbounded reachability to distance `≥ R` in `𝕃^d`. -/
def latReachFar (d R : ℕ) : Set (InfBondConfig d) :=
  {ω | ∃ v : LatVertex d, farFromOrigin R v ∧ (latOpenGraph ω).Reachable (latOrigin d) v}

/-- Unbounded reachability to distance `≥ R` in `S_k`. -/
def slabReachFar (d k R : ℕ) : Set (InfBondConfig d) :=
  {ω | ∃ v : LatVertex d, farFromOrigin R v ∧ (slabOpenGraph k ω).Reachable (latOrigin d) v}

/-- Finite box of lattice vertices `[-N, N]^d`. -/
private def latBoxFinset (d N : ℕ) : Finset (LatVertex d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma mem_latBoxFinset {d N : ℕ} {v : LatVertex d} :
    v ∈ latBoxFinset d N ↔ ∀ i : Fin d, |v i| ≤ (N : ℤ) := by
  simp [latBoxFinset, abs_le]

/-- Every walk list staying inside `[-N, N]^d` starting at `0` uses only edges in `latBoxFinset d N ×ˢ latBoxFinset d N`. -/
private lemma isWalkList_lat_congr {d N : ℕ} {ω₁ ω₂ : InfBondConfig d}
    (heq : ∀ e ∈ latBoxFinset d N ×ˢ latBoxFinset d N, ω₁ e.1 e.2 = ω₂ e.1 e.2) :
    ∀ (l : List (LatVertex d)) (u v : LatVertex d),
      u ∈ latBoxFinset d N →
      (∀ w ∈ l, w ∈ latBoxFinset d N) →
      (isWalkList (latOpenGraph ω₁) u v l ↔ isWalkList (latOpenGraph ω₂) u v l)
  | [], _, _, _, _ => Iff.rfl
  | w :: rest, u, v, hu, hl => by
    have hw : w ∈ latBoxFinset d N := hl w (List.mem_cons_self)
    have hrest : ∀ z ∈ rest, z ∈ latBoxFinset d N := fun z hz => hl z (List.mem_cons_of_mem w hz)
    have h1 : ω₁ u w = ω₂ u w := heq (u, w) (Finset.mem_product.mpr ⟨hu, hw⟩)
    have h2 : ω₁ w u = ω₂ w u := heq (w, u) (Finset.mem_product.mpr ⟨hw, hu⟩)
    have hadj : (latOpenGraph ω₁).Adj u w ↔ (latOpenGraph ω₂).Adj u w := by
      simp only [latOpenGraph, h1, h2]
    exact and_congr hadj (isWalkList_lat_congr heq rest w v hw hrest)

private lemma isWalkList_slab_congr {d k N : ℕ} {ω₁ ω₂ : InfBondConfig d}
    (heq : ∀ e ∈ latBoxFinset d N ×ˢ latBoxFinset d N, ω₁ e.1 e.2 = ω₂ e.1 e.2) :
    ∀ (l : List (LatVertex d)) (u v : LatVertex d),
      u ∈ latBoxFinset d N →
      (∀ w ∈ l, w ∈ latBoxFinset d N) →
      (isWalkList (slabOpenGraph k ω₁) u v l ↔ isWalkList (slabOpenGraph k ω₂) u v l)
  | [], _, _, _, _ => Iff.rfl
  | w :: rest, u, v, hu, hl => by
    have hw : w ∈ latBoxFinset d N := hl w (List.mem_cons_self)
    have hrest : ∀ z ∈ rest, z ∈ latBoxFinset d N := fun z hz => hl z (List.mem_cons_of_mem w hz)
    have h1 : ω₁ u w = ω₂ u w := heq (u, w) (Finset.mem_product.mpr ⟨hu, hw⟩)
    have h2 : ω₁ w u = ω₂ w u := heq (w, u) (Finset.mem_product.mpr ⟨hw, hu⟩)
    have hadj : (slabOpenGraph k ω₁).Adj u w ↔ (slabOpenGraph k ω₂).Adj u w := by
      simp only [slabOpenGraph, latOpenGraph, h1, h2]
    exact and_congr hadj (isWalkList_slab_congr heq rest w v hw hrest)

lemma isCylinder_latReachFarInBox (d R N : ℕ) : IsCylinder (latReachFarInBox d R N) := by
  refine ⟨latBoxFinset d N ×ˢ latBoxFinset d N, fun ω₁ ω₂ heq => ?_⟩
  have h0 : latOrigin d ∈ latBoxFinset d N := mem_latBoxFinset.mpr fun _ => by simp [latOrigin]
  refine exists_congr fun v => and_congr_right fun _ => exists_congr fun l =>
    and_congr_right fun _ => and_congr_right fun hbox => ?_
  exact isWalkList_lat_congr heq l (latOrigin d) v h0 (fun w hw => mem_latBoxFinset.mpr (hbox w hw))

lemma isCylinder_slabReachFarInBox (d k R N : ℕ) : IsCylinder (slabReachFarInBox d k R N) := by
  refine ⟨latBoxFinset d N ×ˢ latBoxFinset d N, fun ω₁ ω₂ heq => ?_⟩
  have h0 : latOrigin d ∈ latBoxFinset d N := mem_latBoxFinset.mpr fun _ => by simp [latOrigin]
  refine exists_congr fun v => and_congr_right fun _ => exists_congr fun l =>
    and_congr_right fun _ => and_congr_right fun hbox => ?_
  exact isWalkList_slab_congr heq l (latOrigin d) v h0 (fun w hw => mem_latBoxFinset.mpr (hbox w hw))

private lemma isWalkList_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    ∀ (l : List V) (u v : V), isWalkList G₁ u v l → isWalkList G₂ u v l
  | [], _, _, h => h
  | _ :: rest, _, _, ⟨hadj, hrest⟩ => ⟨hle hadj, isWalkList_mono hle rest _ _ hrest⟩

lemma increasing_latReachFarInBox (d R N : ℕ) : IsIncreasingEvent (latReachFarInBox d R N) := by
  rintro ω₁ ω₂ hle ⟨v, hfar, l, hlen, hbox, hwalk⟩
  exact ⟨v, hfar, l, hlen, hbox, isWalkList_mono (latOpenGraph_mono hle) l _ _ hwalk⟩

lemma increasing_slabReachFarInBox (d k R N : ℕ) : IsIncreasingEvent (slabReachFarInBox d k R N) := by
  rintro ω₁ ω₂ hle ⟨v, hfar, l, hlen, hbox, hwalk⟩
  exact ⟨v, hfar, l, hlen, hbox, isWalkList_mono (slabOpenGraph_mono_config k hle) l _ _ hwalk⟩

lemma latReachFarInBox_mono (d R : ℕ) : Monotone (latReachFarInBox d R) := by
  rintro N₁ N₂ hle ω ⟨v, hfar, l, hlen, hbox, hwalk⟩
  exact ⟨v, hfar, l, le_trans hlen hle,
    fun w hw i => le_trans (hbox w hw i) (by exact_mod_cast hle), hwalk⟩

lemma slabReachFarInBox_mono (d k R : ℕ) : Monotone (slabReachFarInBox d k R) := by
  rintro N₁ N₂ hle ω ⟨v, hfar, l, hlen, hbox, hwalk⟩
  exact ⟨v, hfar, l, le_trans hlen hle,
    fun w hw i => le_trans (hbox w hw i) (by exact_mod_cast hle), hwalk⟩

private lemma exists_bound_list_latVertex {d : ℕ} (l : List (LatVertex d)) :
    ∃ B : ℕ, ∀ w ∈ l, ∀ i : Fin d, |w i| ≤ (B : ℤ) := by
  induction l with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons w rest ih =>
    rcases ih with ⟨B, hB⟩
    let Bw : ℕ := ∑ i : Fin d, (w i).natAbs
    refine ⟨max B Bw, fun z hz i => ?_⟩
    rcases List.mem_cons.mp hz with hzw | hmem
    · rw [hzw]
      have h1 : (w i).natAbs ≤ Bw :=
        Finset.single_le_sum (f := fun j : Fin d => (w j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : |w i| = ((w i).natAbs : ℤ) := Int.abs_eq_natAbs (w i)
      rw [h2]
      exact_mod_cast le_trans h1 (le_max_right B Bw)
    · exact le_trans (hB z hmem i) (by exact_mod_cast le_max_left B Bw)

lemma iUnion_latReachFarInBox (d R : ℕ) :
    (⋃ N : ℕ, latReachFarInBox d R N) = latReachFar d R := by
  ext ω
  simp only [Set.mem_iUnion, latReachFarInBox, latReachFar, mem_setOf_eq]
  constructor
  · rintro ⟨N, v, hfar, l, _, _, hwalk⟩
    exact ⟨v, hfar, reachable_of_isWalkList l hwalk⟩
  · rintro ⟨v, hfar, hreach⟩
    rcases reachable_iff_exists_walkList.mp hreach with ⟨l, hwalk⟩
    rcases exists_bound_list_latVertex l with ⟨B, hB⟩
    refine ⟨max l.length B, v, hfar, l, le_max_left _ _, fun w hw i =>
      le_trans (hB w hw i) (by exact_mod_cast le_max_right l.length B), hwalk⟩

lemma iUnion_slabReachFarInBox (d k R : ℕ) :
    (⋃ N : ℕ, slabReachFarInBox d k R N) = slabReachFar d k R := by
  ext ω
  simp only [Set.mem_iUnion, slabReachFarInBox, slabReachFar, mem_setOf_eq]
  constructor
  · rintro ⟨N, v, hfar, l, _, _, hwalk⟩
    exact ⟨v, hfar, reachable_of_isWalkList l hwalk⟩
  · rintro ⟨v, hfar, hreach⟩
    rcases reachable_iff_exists_walkList.mp hreach with ⟨l, hwalk⟩
    rcases exists_bound_list_latVertex l with ⟨B, hB⟩
    refine ⟨max l.length B, v, hfar, l, le_max_left _ _, fun w hw i =>
      le_trans (hB w hw i) (by exact_mod_cast le_max_right l.length B), hwalk⟩

lemma latReachFar_anti (d : ℕ) : Antitone (latReachFar d) := by
  rintro R₁ R₂ hle ω ⟨v, ⟨i, hi⟩, hreach⟩
  exact ⟨v, ⟨i, le_trans (by exact_mod_cast hle) hi⟩, hreach⟩

lemma slabReachFar_anti (d k : ℕ) : Antitone (slabReachFar d k) := by
  rintro R₁ R₂ hle ω ⟨v, ⟨i, hi⟩, hreach⟩
  exact ⟨v, ⟨i, le_trans (by exact_mod_cast hle) hi⟩, hreach⟩

lemma iInter_latReachFar (d : ℕ) :
    (⋂ R : ℕ, latReachFar d R) = bulkPercolationEvent d := by
  ext ω
  simp [latReachFar, bulkPercolationEvent, PercolatesIn]

lemma iInter_slabReachFar (d k : ℕ) :
    (⋂ R : ℕ, slabReachFar d k R) = slabPercolationEvent d k := by
  ext ω
  simp [slabReachFar, slabPercolationEvent, PercolatesIn]

/-- **Increasing-cylinder stochastic dominance implies bulk percolation probability dominance**:
    if `μ ≤ ν` on increasing cylinders, then `μ {0 ↔ ∞ in 𝕃^d} ≤ ν {0 ↔ ∞ in 𝕃^d}`. -/
theorem cylinder_dom_implies_bulk_percolation_le {d : ℕ}
    {μ ν : Measure (InfBondConfig d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : CylinderStochDom μ ν) :
    μ (bulkPercolationEvent d) ≤ ν (bulkPercolationEvent d) := by
  have hR : ∀ R : ℕ, μ (latReachFar d R) ≤ ν (latReachFar d R) := by
    intro R
    rw [← iUnion_latReachFarInBox d R]
    rw [(latReachFarInBox_mono d R).directed_le.measure_iUnion,
        (latReachFarInBox_mono d R).directed_le.measure_iUnion]
    exact iSup_mono fun N => hdom _ (isCylinder_latReachFarInBox d R N) (increasing_latReachFarInBox d R N)
  have hmeas : ∀ R : ℕ, MeasurableSet (latReachFar d R) := fun R => by
    rw [← iUnion_latReachFarInBox d R]
    exact MeasurableSet.iUnion fun N => (isCylinder_latReachFarInBox d R N).measurableSet
  rw [← iInter_latReachFar d]
  rw [(latReachFar_anti d).directed_ge.measure_iInter (fun R => (hmeas R).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩,
      (latReachFar_anti d).directed_ge.measure_iInter (fun R => (hmeas R).nullMeasurableSet)
        ⟨0, measure_ne_top ν _⟩]
  exact iInf_mono hR

/-- **Increasing-cylinder stochastic dominance implies slab percolation probability dominance**:
    if `μ ≤ ν` on increasing cylinders, then `μ {0 ↔ ∞ in S_k} ≤ ν {0 ↔ ∞ in S_k}`. -/
theorem cylinder_dom_implies_slab_percolation_le {d k : ℕ}
    {μ ν : Measure (InfBondConfig d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : CylinderStochDom μ ν) :
    μ (slabPercolationEvent d k) ≤ ν (slabPercolationEvent d k) := by
  have hR : ∀ R : ℕ, μ (slabReachFar d k R) ≤ ν (slabReachFar d k R) := by
    intro R
    rw [← iUnion_slabReachFarInBox d k R]
    rw [(slabReachFarInBox_mono d k R).directed_le.measure_iUnion,
        (slabReachFarInBox_mono d k R).directed_le.measure_iUnion]
    exact iSup_mono fun N => hdom _ (isCylinder_slabReachFarInBox d k R N) (increasing_slabReachFarInBox d k R N)
  have hmeas : ∀ R : ℕ, MeasurableSet (slabReachFar d k R) := fun R => by
    rw [← iUnion_slabReachFarInBox d k R]
    exact MeasurableSet.iUnion fun N => (isCylinder_slabReachFarInBox d k R N).measurableSet
  rw [← iInter_slabReachFar d k]
  rw [(slabReachFar_anti d k).directed_ge.measure_iInter (fun R => (hmeas R).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩,
      (slabReachFar_anti d k).directed_ge.measure_iInter (fun R => (hmeas R).nullMeasurableSet)
        ⟨0, measure_ne_top ν _⟩]
  exact iInf_mono hR

end FiniteEmbeddingAndDominance


/-! ### Part 6: End-to-End Bridge from Finite FK Stochastic Dominance to Infinite-Volume Weak Limits -/

section FiniteFKToWeakLimit

/-- Embedding a finite bond configuration into `InfBondConfig d` is pointwise monotone. -/
lemma embedConfig_mono {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    {ω₁ ω₂ : E → Bool} (hle : ω₁ ≤ ω₂) :
    ∀ u v : LatVertex d, embedConfig edgeMap ξ ω₁ u v ≤ embedConfig edgeMap ξ ω₂ u v := by
  intro u v
  unfold embedConfig
  split_ifs with h
  · exact hle (Classical.choose h)
  · exact le_rfl

/-- Finite-volume stochastic dominance `StochDom μ_high μ_low` on `E → Bool` transfers
    directly to `CylinderStochDom` on the embedded infinite-volume measures in `Measure (InfBondConfig d)`. -/
theorem embedFinDist_stochDom_of_fin_stochDom {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    {μ_high μ_low : FinDist (E → Bool)} (hdom : StochDom μ_high μ_low) :
    CylinderStochDom (embedFinDist edgeMap ξ μ_low) (embedFinDist edgeMap ξ μ_high) := by
  classical
  intro s hs hinc
  rw [embedFinDist_apply edgeMap ξ μ_low hs.measurableSet,
      embedFinDist_apply edgeMap ξ μ_high hs.measurableSet]
  let f : (E → Bool) → ℝ := fun ω_fin => if embedConfig edgeMap ξ ω_fin ∈ s then 1 else 0
  have hf_inc : IsIncreasing f := by
    intro ω₁ ω₂ hle
    dsimp [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (hinc (embedConfig_mono edgeMap ξ hle) h1))
    · norm_num
    · exact le_rfl
  have hexp : μ_low.expect f ≤ μ_high.expect f := hdom f hf_inc
  have hsum_eq : ∀ (μ : FinDist (E → Bool)),
      (∑ ω_fin : E → Bool, if embedConfig edgeMap ξ ω_fin ∈ s then ENNReal.ofReal (μ.p ω_fin) else 0) =
        ENNReal.ofReal (μ.expect f) := by
    intro μ
    unfold FinDist.expect
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun ω_fin _ => ?_
      dsimp [f]
      split_ifs <;> simp
    · intro ω_fin _
      dsimp [f]
      split_ifs
      · exact mul_nonneg (μ.nonneg ω_fin) zero_le_one
      · simp
  rw [hsum_eq μ_low, hsum_eq μ_high]
  exact ENNReal.ofReal_le_ofReal hexp

/-- Finite-volume FK monotonicity in `p` (`fk_monotone_in_p`) transfers directly to
    `CylinderStochDom` on embedded infinite-volume measures in `Measure (InfBondConfig d)`. -/
theorem embedFinDist_fk_monotone_in_p {d : ℕ} {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    {p₁ p₂ q : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (embedFinDist edgeMap ξ (fkDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)))
      (embedFinDist edgeMap ξ (fkDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))) :=
  embedFinDist_stochDom_of_fin_stochDom edgeMap ξ (fk_monotone_in_p ends hp₁0 hp₁2 hp₂1 hq)

/-- **Joint Subsequential Weak Compactness**: any pair of sequences of probability measures
    on `InfBondConfig d` admits a common strictly increasing subsequence `φ` along which
    BOTH sequences converge weakly on every cylinder event to probability measures `μ` and `ν`. -/
theorem exists_joint_weak_subseq_limit {d : ℕ}
    (μ_seq ν_seq : ℕ → Measure (InfBondConfig d))
    [∀ n, IsProbabilityMeasure (μ_seq n)] [∀ n, IsProbabilityMeasure (ν_seq n)] :
    ∃ (φ : ℕ → ℕ) (μ ν : Measure (InfBondConfig d)),
      StrictMono φ ∧
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      (∀ s : Set (InfBondConfig d), IsCylinder s →
        Tendsto (fun n => μ_seq (φ n) s) atTop (nhds (μ s))) ∧
      (∀ s : Set (InfBondConfig d), IsCylinder s →
        Tendsto (fun n => ν_seq (φ n) s) atTop (nhds (ν s))) := by
  obtain ⟨φ₁, μ, hφ₁_mono, hμ_prob, hμ_tend⟩ := exists_weak_subseq_limit μ_seq
  obtain ⟨φ₂, ν, hφ₂_mono, hν_prob, hν_tend⟩ := exists_weak_subseq_limit (fun n => ν_seq (φ₁ n))
  refine ⟨φ₁ ∘ φ₂, μ, ν, hφ₁_mono.comp hφ₂_mono, hμ_prob, hν_prob, ?_, ?_⟩
  · intro s hs
    exact (hμ_tend s hs).comp hφ₂_mono.tendsto_atTop
  · intro s hs
    exact hν_tend s hs

/-- **End-to-End Unconditional Finite-FK to Infinite-Volume Percolation Monotonicity**:
    for ANY sequence of finite graphs `(V_n, E_n, ends_n)` embedded into `ℤ^d` with boundary
    conditions `ξ_n`, and any `0 < p₁ ≤ p₂ < 1`, `q ≥ 1`, there exist a common subsequence `φ`
    and genuine infinite-volume weak-limit probability measures `μ₁, μ₂ : Measure (InfBondConfig d)`
    of the embedded finite-volume FK measures at `(p₁, q)` and `(p₂, q)` such that:
      1. `CylinderStochDom μ₁ μ₂`
      2. `μ₁ (bulkPercolationEvent d) ≤ μ₂ (bulkPercolationEvent d)`
      3. `∀ k, μ₁ (slabPercolationEvent d k) ≤ μ₂ (slabPercolationEvent d k)`. -/
theorem fk_weak_limit_percolation_monotone_in_p {d : ℕ}
    (V E : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    (ends : ∀ n, E n → V n × V n)
    (edgeMap : ∀ n, E n → LatVertex d × LatVertex d)
    (ξ : ℕ → InfBondConfig d)
    {p₁ p₂ q : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    let μ₁_seq : ℕ → Measure (InfBondConfig d) := fun n =>
      embedFinDist (edgeMap n) (ξ n) (fkDist (ends n) p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith))
    let μ₂_seq : ℕ → Measure (InfBondConfig d) := fun n =>
      embedFinDist (edgeMap n) (ξ n) (fkDist (ends n) p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
    ∃ (φ : ℕ → ℕ) (μ₁ μ₂ : Measure (InfBondConfig d)),
      StrictMono φ ∧
      IsProbabilityMeasure μ₁ ∧
      IsProbabilityMeasure μ₂ ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ₁_seq (φ n) s) atTop (nhds (μ₁ s))) ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ₂_seq (φ n) s) atTop (nhds (μ₂ s))) ∧
      CylinderStochDom μ₁ μ₂ ∧
      μ₁ (bulkPercolationEvent d) ≤ μ₂ (bulkPercolationEvent d) ∧
      ∀ k : ℕ, μ₁ (slabPercolationEvent d k) ≤ μ₂ (slabPercolationEvent d k) := by
  intro μ₁_seq μ₂_seq
  obtain ⟨φ, μ₁, μ₂, hφ_mono, hμ₁_prob, hμ₂_prob, hμ₁_tend, hμ₂_tend⟩ :=
    exists_joint_weak_subseq_limit μ₁_seq μ₂_seq
  have hdom_seq : ∀ n, CylinderStochDom (μ₁_seq (φ n)) (μ₂_seq (φ n)) := fun n =>
    embedFinDist_fk_monotone_in_p (ends (φ n)) (edgeMap (φ n)) (ξ (φ n)) hp₁0 hp₁2 hp₂1 hq
  have hdom : CylinderStochDom μ₁ μ₂ :=
    weak_limit_preserves_cylinder_dom hdom_seq hμ₁_tend hμ₂_tend
  exact ⟨φ, μ₁, μ₂, hφ_mono, hμ₁_prob, hμ₂_prob, hμ₁_tend, hμ₂_tend, hdom,
    cylinder_dom_implies_bulk_percolation_le hdom,
    fun k => cylinder_dom_implies_slab_percolation_le hdom⟩

end FiniteFKToWeakLimit

end SlabPercolation
