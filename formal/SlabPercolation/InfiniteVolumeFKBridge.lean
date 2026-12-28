/-
  SlabPercolation/InfiniteVolumeFKBridge.lean
  =============================================================================
  Infinite-Volume Random-Cluster (FK) Measure-Theoretic Bridge (Lean 4.37.0).

  Closes the infinite-volume measure-theoretic bridge from first principles
  (0 `sorry`, 0 custom `axiom`, `#print axioms` strictly in
  `[propext, Classical.choice, Quot.sound]`):

    1. **Infinite-Volume FKG Inequality**:
       - Finite-volume FK FKG transfers to embedded measures (`embedFinDist_fk_fkg_cylinder`).
       - Weak limits preserve FKG on increasing cylinders (`weak_limit_preserves_fkg_cylinder`).
       - Extension by monotone continuity to countable unions/intersections of increasing
         cylinders, yielding infinite-volume FKG for `bulkPercolationEvent` and
         `slabPercolationEvent` (`infVol_fkg_slab_percolation`, `infVol_fkg_bulk_and_slab`).

    2. **Finite-Volume Boundary Condition Comparison & DLR Domain Monotonicity**:
       - Conditional FK measures on `E_in` given exterior configuration `ξ : E_out → Bool`
         satisfy the Holley condition and stochastic dominance in `(p, ξ)`
         (`fk_cond_boundary_holley_cond`, `fk_cond_boundary_stochDom`).
       - Wired ≥ Free (`fk_cond_wired_dom_free`).
       - DLR / Domain-Markov Sandwich: any larger-volume law whose conditional law on `E_in`
         given `E_out` is `fkBdryCondDist` is stochastically sandwiched between free and wired
         boundary FK measures on `E_in` (`fk_dlr_marginal_sandwiched`).

    3. **Inclusion-Exclusion Uniqueness & Subsequence-Free Canonical Weak Limits**:
       - Two probability measures on `InfBondConfig d` agreeing on all increasing cylinders
         agree on ALL cylinders (`probMeasure_eq_on_cylinders_of_eq_on_inc`).
       - Any stochastically antitone (wired) or monotone (free) sequence of probability
         measures on `InfBondConfig d` converges along the **entire** sequence (no
         subsequence extraction) on every cylinder event to a unique canonical
         infinite-volume probability measure (`exists_unique_antitone_cylinder_limit`,
         `exists_unique_monotone_cylinder_limit`).

    4. **Concrete `CylinderFKFamily → PercolationModel` Bridge**:
       - Constructs a full `PercolationModel` requiring only `CylinderStochDom`
         (the exact dominance preserved by weak limits), directly connecting finite-volume
         FK limits to `domain_monotonicity_p_c_le_p_hat_c` and `thm_1_1_slab_threshold_eq`.
-/

import SlabPercolation.WeakLimitCompactness

open MeasureTheory Filter Topology

namespace SlabPercolation

/-! ### Part 1: Infinite-Volume FKG Inequality on Cylinders & Percolation Events -/

section InfiniteVolumeFKG

/-- Cylinder-level FKG inequality for a measure on `InfBondConfig d`:
    for any two increasing cylinder events `A` and `B`, `μ A * μ B ≤ μ (A ∩ B)`. -/
def CylinderFKG {d : ℕ} (μ : Measure (InfBondConfig d)) : Prop :=
  ∀ A B : Set (InfBondConfig d),
    IsCylinder A → IsIncreasingEvent A →
    IsCylinder B → IsIncreasingEvent B →
    μ A * μ B ≤ μ (A ∩ B)

/-- Helper: `embedFinDist` measure of any measurable set `s` equals `ENNReal.ofReal` of
    the finite expectation of the indicator of `embedConfig ⁻¹' s`. -/
lemma embedFinDist_apply_eq_ofReal_expect {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    (μ : FinDist (E → Bool)) {s : Set (InfBondConfig d)} (hs : MeasurableSet s)
    [DecidablePred (fun ω_fin => embedConfig edgeMap ξ ω_fin ∈ s)] :
    embedFinDist edgeMap ξ μ s =
      ENNReal.ofReal (μ.expect (fun ω_fin => if embedConfig edgeMap ξ ω_fin ∈ s then 1 else 0)) := by
  rw [embedFinDist_apply edgeMap ξ μ hs]
  unfold FinDist.expect
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun ω_fin _ => ?_
    by_cases h : embedConfig edgeMap ξ ω_fin ∈ s <;> simp [h]
  · intro ω_fin _
    by_cases h : embedConfig edgeMap ξ ω_fin ∈ s
    · simp [h, μ.nonneg ω_fin]
    · simp [h]

/-- Any embedded finite-volume distribution satisfying finite FKG satisfies `CylinderFKG`
    in `Measure (InfBondConfig d)`. -/
theorem embedFinDist_fkg_cylinder_of_fin_fkg {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    {μ : FinDist (E → Bool)}
    (hfkg : ∀ f g : (E → Bool) → ℝ, IsIncreasing f → IsIncreasing g →
      μ.expect f * μ.expect g ≤ μ.expect (fun ω => f ω * g ω)) :
    CylinderFKG (embedFinDist edgeMap ξ μ) := by
  classical
  intro A B hA_cyl hA_inc hB_cyl hB_inc
  rw [embedFinDist_apply_eq_ofReal_expect edgeMap ξ μ hA_cyl.measurableSet,
      embedFinDist_apply_eq_ofReal_expect edgeMap ξ μ hB_cyl.measurableSet,
      embedFinDist_apply_eq_ofReal_expect edgeMap ξ μ (isCylinder_inter hA_cyl hB_cyl).measurableSet]
  let f : (E → Bool) → ℝ := fun ω => if embedConfig edgeMap ξ ω ∈ A then 1 else 0
  let g : (E → Bool) → ℝ := fun ω => if embedConfig edgeMap ξ ω ∈ B then 1 else 0
  have hf_inc : IsIncreasing f := by
    intro ω₁ ω₂ hle; dsimp [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (hA_inc (embedConfig_mono edgeMap ξ hle) h1))
    · norm_num
    · exact le_rfl
  have hg_inc : IsIncreasing g := by
    intro ω₁ ω₂ hle; dsimp [g]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (hB_inc (embedConfig_mono edgeMap ξ hle) h1))
    · norm_num
    · exact le_rfl
  have hf_nonneg : 0 ≤ μ.expect f :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (by dsimp [f]; split_ifs <;> norm_num)
  have hfg_eq : (fun ω => f ω * g ω) =
      (fun ω => if embedConfig edgeMap ξ ω ∈ A ∩ B then (1 : ℝ) else 0) := by
    funext ω; dsimp [f, g]
    by_cases h1 : embedConfig edgeMap ξ ω ∈ A <;>
    by_cases h2 : embedConfig edgeMap ξ ω ∈ B <;>
    simp [h1, h2]
  rw [← ENNReal.ofReal_mul hf_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [← hfg_eq]
  exact hfkg f g hf_inc hg_inc

/-- **Embedded Finite-Volume FK Measures Satisfy `CylinderFKG`** for all `p ∈ (0, 1)`, `q ≥ 1`. -/
theorem embedFinDist_fk_fkg_cylinder {d : ℕ} {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (edgeMap : E → LatVertex d × LatVertex d) (ξ : InfBondConfig d)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderFKG (embedFinDist edgeMap ξ (fkDist ends p q hp0 hp1 (by linarith))) :=
  embedFinDist_fkg_cylinder_of_fin_fkg edgeMap ξ (fk_fkg_inequality ends hp0 hp1 hq)

/-- **Weak Limits Preserve `CylinderFKG`**: if `μ_n → μ` weakly on cylinders (with `μ` a
    probability measure) and each `μ_n` satisfies `CylinderFKG`, then the infinite-volume
    limit `μ` satisfies `CylinderFKG`. -/
theorem weak_limit_preserves_fkg_cylinder {d : ℕ}
    {μ_seq : ℕ → Measure (InfBondConfig d)} {μ : Measure (InfBondConfig d)}
    [IsProbabilityMeasure μ]
    (h_tend : ∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (μ s)))
    (h_fkg : ∀ n, CylinderFKG (μ_seq n)) :
    CylinderFKG μ := by
  intro A B hA_cyl hA_inc hB_cyl hB_inc
  have hAB_cyl : IsCylinder (A ∩ B) := isCylinder_inter hA_cyl hB_cyl
  have h_prod : Tendsto (fun n => μ_seq n A * μ_seq n B) atTop (nhds (μ A * μ B)) :=
    ENNReal.Tendsto.mul (h_tend A hA_cyl) (Or.inr (measure_ne_top μ B))
      (h_tend B hB_cyl) (Or.inr (measure_ne_top μ A))
  have h_inter : Tendsto (fun n => μ_seq n (A ∩ B)) atTop (nhds (μ (A ∩ B))) :=
    h_tend (A ∩ B) hAB_cyl
  exact le_of_tendsto_of_tendsto h_prod h_inter
    (Eventually.of_forall fun n => h_fkg n A B hA_cyl hA_inc hB_cyl hB_inc)

/-- **FKG Extension to Monotone Unions of Increasing Cylinders**. -/
theorem cylinderFKG_iUnion_monotone {d : ℕ} {μ : Measure (InfBondConfig d)}
    (hfkg : CylinderFKG μ)
    {A B : ℕ → Set (InfBondConfig d)}
    (hA_mono : Monotone A) (hB_mono : Monotone B)
    (hA_cyl : ∀ n, IsCylinder (A n)) (hA_inc : ∀ n, IsIncreasingEvent (A n))
    (hB_cyl : ∀ n, IsCylinder (B n)) (hB_inc : ∀ n, IsIncreasingEvent (B n)) :
    μ (⋃ n, A n) * μ (⋃ n, B n) ≤ μ ((⋃ n, A n) ∩ (⋃ n, B n)) := by
  have hAB_mono : Monotone (fun n => A n ∩ B n) := fun i j hij =>
    Set.inter_subset_inter (hA_mono hij) (hB_mono hij)
  have h_eq : (⋃ n, A n) ∩ (⋃ n, B n) = ⋃ n, (A n ∩ B n) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨n₁, h1⟩, ⟨n₂, h2⟩⟩
      exact ⟨max n₁ n₂, hA_mono (le_max_left n₁ n₂) h1, hB_mono (le_max_right n₁ n₂) h2⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨⟨n, h1⟩, ⟨n, h2⟩⟩
  rw [h_eq, hA_mono.directed_le.measure_iUnion, hB_mono.directed_le.measure_iUnion,
      hAB_mono.directed_le.measure_iUnion]
  rw [ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  calc μ (A i) * μ (B j)
      ≤ μ (A (max i j)) * μ (B (max i j)) :=
        mul_le_mul' (measure_mono (hA_mono (le_max_left i j)))
                    (measure_mono (hB_mono (le_max_right i j)))
    _ ≤ μ (A (max i j) ∩ B (max i j)) :=
        hfkg _ _ (hA_cyl _) (hA_inc _) (hB_cyl _) (hB_inc _)
    _ ≤ ⨆ n, μ (A n ∩ B n) := le_iSup (fun n => μ (A n ∩ B n)) (max i j)

/-- **FKG Extension to Antitone Intersections of FKG-Compatible Events**. -/
theorem fkg_iInter_antitone {d : ℕ} {μ : Measure (InfBondConfig d)} [IsProbabilityMeasure μ]
    {A B : ℕ → Set (InfBondConfig d)}
    (hA_anti : Antitone A) (hB_anti : Antitone B)
    (hA_meas : ∀ n, MeasurableSet (A n)) (hB_meas : ∀ n, MeasurableSet (B n))
    (hfkg : ∀ n, μ (A n) * μ (B n) ≤ μ (A n ∩ B n)) :
    μ (⋂ n, A n) * μ (⋂ n, B n) ≤ μ ((⋂ n, A n) ∩ (⋂ n, B n)) := by
  have hAB_anti : Antitone (fun n => A n ∩ B n) := fun i j hij =>
    Set.inter_subset_inter (hA_anti hij) (hB_anti hij)
  have h_eq : (⋂ n, A n) ∩ (⋂ n, B n) = ⋂ n, (A n ∩ B n) := by
    ext ω; simp [forall_and]
  rw [h_eq,
      hA_anti.directed_ge.measure_iInter (fun n => (hA_meas n).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩,
      hB_anti.directed_ge.measure_iInter (fun n => (hB_meas n).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩,
      hAB_anti.directed_ge.measure_iInter (fun n => ((hA_meas n).inter (hB_meas n)).nullMeasurableSet)
        ⟨0, measure_ne_top μ _⟩]
  refine le_iInf fun n => ?_
  exact le_trans (mul_le_mul' (iInf_le (fun k => μ (A k)) n) (iInf_le (fun k => μ (B k)) n)) (hfkg n)

/-- **Infinite-Volume FKG Inequality for Slab Percolation Events**:
    under ANY probability measure `μ` satisfying `CylinderFKG`,
    `μ (slabPercolationEvent d k₁) * μ (slabPercolationEvent d k₂) ≤ μ (slab k₁ ∩ slab k₂)`. -/
theorem infVol_fkg_slab_percolation {d : ℕ} {μ : Measure (InfBondConfig d)}
    [IsProbabilityMeasure μ] (hfkg : CylinderFKG μ) (k₁ k₂ : ℕ) :
    μ (slabPercolationEvent d k₁) * μ (slabPercolationEvent d k₂) ≤
      μ (slabPercolationEvent d k₁ ∩ slabPercolationEvent d k₂) := by
  rw [← iInter_slabReachFar d k₁, ← iInter_slabReachFar d k₂]
  refine fkg_iInter_antitone (slabReachFar_anti d k₁) (slabReachFar_anti d k₂) ?_ ?_ ?_
  · intro R; rw [← iUnion_slabReachFarInBox d k₁ R]
    exact MeasurableSet.iUnion fun N => (isCylinder_slabReachFarInBox d k₁ R N).measurableSet
  · intro R; rw [← iUnion_slabReachFarInBox d k₂ R]
    exact MeasurableSet.iUnion fun N => (isCylinder_slabReachFarInBox d k₂ R N).measurableSet
  · intro R
    rw [← iUnion_slabReachFarInBox d k₁ R, ← iUnion_slabReachFarInBox d k₂ R]
    exact cylinderFKG_iUnion_monotone hfkg
      (slabReachFarInBox_mono d k₁ R) (slabReachFarInBox_mono d k₂ R)
      (isCylinder_slabReachFarInBox d k₁ R) (increasing_slabReachFarInBox d k₁ R)
      (isCylinder_slabReachFarInBox d k₂ R) (increasing_slabReachFarInBox d k₂ R)

/-- **Infinite-Volume FKG Inequality for Bulk & Slab Percolation Events**:
    `μ (bulkPercolationEvent d) * μ (slabPercolationEvent d k) ≤ μ (bulk ∩ slab k)`. -/
theorem infVol_fkg_bulk_and_slab {d : ℕ} {μ : Measure (InfBondConfig d)}
    [IsProbabilityMeasure μ] (hfkg : CylinderFKG μ) (k : ℕ) :
    μ (bulkPercolationEvent d) * μ (slabPercolationEvent d k) ≤
      μ (bulkPercolationEvent d ∩ slabPercolationEvent d k) := by
  rw [← iInter_latReachFar d, ← iInter_slabReachFar d k]
  refine fkg_iInter_antitone (latReachFar_anti d) (slabReachFar_anti d k) ?_ ?_ ?_
  · intro R; rw [← iUnion_latReachFarInBox d R]
    exact MeasurableSet.iUnion fun N => (isCylinder_latReachFarInBox d R N).measurableSet
  · intro R; rw [← iUnion_slabReachFarInBox d k R]
    exact MeasurableSet.iUnion fun N => (isCylinder_slabReachFarInBox d k R N).measurableSet
  · intro R
    rw [← iUnion_latReachFarInBox d R, ← iUnion_slabReachFarInBox d k R]
    exact cylinderFKG_iUnion_monotone hfkg
      (latReachFarInBox_mono d R) (slabReachFarInBox_mono d k R)
      (isCylinder_latReachFarInBox d R) (increasing_latReachFarInBox d R)
      (isCylinder_slabReachFarInBox d k R) (increasing_slabReachFarInBox d k R)

end InfiniteVolumeFKG


/-! ### Part 2: Finite-Volume Boundary Condition Comparison & DLR Domain Monotonicity -/

section BoundaryComparisonDLR

variable {V E_in E_out : Type*}
  [Fintype V] [DecidableEq V]
  [Fintype E_in] [DecidableEq E_in]
  [Fintype E_out] [DecidableEq E_out]

/-- Unnormalized conditional FK weight on interior edges `E_in` given a fixed exterior
    boundary configuration `ξ : E_out → Bool`. -/
noncomputable def fkBdryCondWeight (ends : E_in ⊕ E_out → V × V) (p q : ℝ)
    (ξ : E_out → Bool) (ω : E_in → Bool) : ℝ :=
  fkWeight ends p q (Sum.elim ω ξ)

lemma fkBdryCondWeight_pos (ends : E_in ⊕ E_out → V × V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ξ : E_out → Bool) (ω : E_in → Bool) :
    0 < fkBdryCondWeight ends p q ξ ω :=
  fkWeight_pos ends hp0 hp1 hq (Sum.elim ω ξ)

/-- Normalized conditional finite-volume FK distribution `ϕ^ξ_{E_in, p, q}` on `E_in → Bool`
    given exterior configuration `ξ : E_out → Bool`. -/
noncomputable def fkBdryCondDist (ends : E_in ⊕ E_out → V × V) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ξ : E_out → Bool) : FinDist (E_in → Bool) where
  p := fun ω => fkBdryCondWeight ends p q ξ ω / ∑ ω' : E_in → Bool, fkBdryCondWeight ends p q ξ ω'
  nonneg := fun ω => div_nonneg (fkBdryCondWeight_pos ends hp0 hp1 hq ξ ω).le
    (Finset.sum_nonneg fun ω' _ => (fkBdryCondWeight_pos ends hp0 hp1 hq ξ ω').le)
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hZ : 0 < ∑ ω' : E_in → Bool, fkBdryCondWeight ends p q ξ ω' :=
      lt_of_lt_of_le (fkBdryCondWeight_pos ends hp0 hp1 hq ξ (fun _ => false))
        (Finset.single_le_sum (f := fun ω' => fkBdryCondWeight ends p q ξ ω')
          (fun ω' _ => (fkBdryCondWeight_pos ends hp0 hp1 hq ξ ω').le) (Finset.mem_univ _))
    exact div_self hZ.ne'

omit [Fintype E_in] [DecidableEq E_in] [Fintype E_out] [DecidableEq E_out] in
lemma sum_elim_sup_of_le {ω₁ ω₂ : E_in → Bool} {ξ₁ ξ₂ : E_out → Bool} (hξ : ξ₁ ≤ ξ₂) :
    (Sum.elim ω₁ ξ₂) ⊔ (Sum.elim ω₂ ξ₁) = Sum.elim (ω₁ ⊔ ω₂) ξ₂ := by
  funext e; cases e with
  | inl e => rfl
  | inr e => exact sup_eq_left.mpr (hξ e)

omit [Fintype E_in] [DecidableEq E_in] [Fintype E_out] [DecidableEq E_out] in
lemma sum_elim_inf_of_le {ω₁ ω₂ : E_in → Bool} {ξ₁ ξ₂ : E_out → Bool} (hξ : ξ₁ ≤ ξ₂) :
    (Sum.elim ω₁ ξ₂) ⊓ (Sum.elim ω₂ ξ₁) = Sum.elim (ω₁ ⊓ ω₂) ξ₁ := by
  funext e; cases e with
  | inl e => rfl
  | inr e => exact inf_eq_right.mpr (hξ e)

/-- **Boundary-Condition Holley Theorem for FK Measures (`p₁ ≤ p₂`, `ξ₁ ≤ ξ₂`, `q ≥ 1`)**:
    raising the edge parameter `p` and/or the exterior boundary configuration `ξ`
    produces a conditional FK measure that dominates in the Holley sense. -/
theorem fk_cond_boundary_holley_cond (ends : E_in ⊕ E_out → V × V)
    {p₁ p₂ q : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    {ξ₁ ξ₂ : E_out → Bool} (hξ : ξ₁ ≤ ξ₂) :
    HolleyCond
      (fkBdryCondDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith) ξ₂)
      (fkBdryCondDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith) ξ₁) := by
  intro ω₁ ω₂
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le hp₁0 hp₁2
  have hp₁1 : p₁ < 1 := lt_of_le_of_lt hp₁2 hp₂1
  have hq0 : 0 < q := by linarith
  dsimp [fkBdryCondDist]
  set Z₂ := ∑ ω' : E_in → Bool, fkBdryCondWeight ends p₂ q ξ₂ ω'
  set Z₁ := ∑ ω' : E_in → Bool, fkBdryCondWeight ends p₁ q ξ₁ ω'
  have hZ₂ : 0 < Z₂ := lt_of_lt_of_le (fkBdryCondWeight_pos ends hp₂0 hp₂1 hq0 ξ₂ (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkBdryCondWeight ends p₂ q ξ₂ ω')
      (fun ω' _ => (fkBdryCondWeight_pos ends hp₂0 hp₂1 hq0 ξ₂ ω').le) (Finset.mem_univ _))
  have hZ₁ : 0 < Z₁ := lt_of_lt_of_le (fkBdryCondWeight_pos ends hp₁0 hp₁1 hq0 ξ₁ (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkBdryCondWeight ends p₁ q ξ₁ ω')
      (fun ω' _ => (fkBdryCondWeight_pos ends hp₁0 hp₁1 hq0 ξ₁ ω').le) (Finset.mem_univ _))
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos hZ₂ hZ₁).le
  unfold fkBdryCondWeight fkWeight
  have hsup : (Sum.elim ω₁ ξ₂) ⊔ (Sum.elim ω₂ ξ₁) = Sum.elim (ω₁ ⊔ ω₂) ξ₂ :=
    sum_elim_sup_of_le hξ
  have hinf : (Sum.elim ω₁ ξ₂) ⊓ (Sum.elim ω₂ ξ₁) = Sum.elim (ω₁ ⊓ ω₂) ξ₁ :=
    sum_elim_inf_of_le hξ
  have hbond :
      bondWeight p₂ (Sum.elim ω₁ ξ₂) * bondWeight p₁ (Sum.elim ω₂ ξ₁) ≤
      bondWeight p₂ (Sum.elim (ω₁ ⊔ ω₂) ξ₂) * bondWeight p₁ (Sum.elim (ω₁ ⊓ ω₂) ξ₁) := by
    rw [← hsup, ← hinf]
    unfold bondWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have h0 : ∀ e : E_in ⊕ E_out,
        0 ≤ (if Sum.elim ω₁ ξ₂ e = true then p₂ else 1 - p₂) *
            (if Sum.elim ω₂ ξ₁ e = true then p₁ else 1 - p₁) := by
      intro e; cases Sum.elim ω₁ ξ₂ e <;> cases Sum.elim ω₂ ξ₁ e <;> simp <;> nlinarith
    have hle : ∀ e : E_in ⊕ E_out,
        (if Sum.elim ω₁ ξ₂ e = true then p₂ else 1 - p₂) *
        (if Sum.elim ω₂ ξ₁ e = true then p₁ else 1 - p₁) ≤
        (if ((Sum.elim ω₁ ξ₂) ⊔ (Sum.elim ω₂ ξ₁)) e = true then p₂ else 1 - p₂) *
        (if ((Sum.elim ω₁ ξ₂) ⊓ (Sum.elim ω₂ ξ₁)) e = true then p₁ else 1 - p₁) := by
      intro e
      cases h1 : Sum.elim ω₁ ξ₂ e <;> cases h2 : Sum.elim ω₂ ξ₁ e
      · simp [h1, h2]
      · simp [h1, h2]; nlinarith
      · simp [h1, h2]
      · simp [h1, h2]
    induction (Finset.univ : Finset (E_in ⊕ E_out)) using Finset.cons_induction with
    | empty => simp
    | cons e s he ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hle e) ih (Finset.prod_nonneg fun x _ => h0 x) (le_trans (h0 e) (hle e))
  have hcomp :
      q ^ compCount ends (Sum.elim ω₁ ξ₂) * q ^ compCount ends (Sum.elim ω₂ ξ₁) ≤
      q ^ compCount ends (Sum.elim (ω₁ ⊔ ω₂) ξ₂) * q ^ compCount ends (Sum.elim (ω₁ ⊓ ω₂) ξ₁) := by
    rw [← hsup, ← hinf, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hq (compCount_supermodular ends (Sum.elim ω₁ ξ₂) (Sum.elim ω₂ ξ₁))
  have hbond_nonneg :
      0 ≤ bondWeight p₂ (Sum.elim (ω₁ ⊔ ω₂) ξ₂) * bondWeight p₁ (Sum.elim (ω₁ ⊓ ω₂) ξ₁) := by
    unfold bondWeight
    exact mul_nonneg
      (Finset.prod_nonneg fun e _ => by cases Sum.elim (ω₁ ⊔ ω₂) ξ₂ e <;> simp <;> linarith)
      (Finset.prod_nonneg fun e _ => by cases Sum.elim (ω₁ ⊓ ω₂) ξ₁ e <;> simp <;> linarith)
  calc
    bondWeight p₂ (Sum.elim ω₁ ξ₂) * q ^ compCount ends (Sum.elim ω₁ ξ₂) *
        (bondWeight p₁ (Sum.elim ω₂ ξ₁) * q ^ compCount ends (Sum.elim ω₂ ξ₁))
      = (bondWeight p₂ (Sum.elim ω₁ ξ₂) * bondWeight p₁ (Sum.elim ω₂ ξ₁)) *
        (q ^ compCount ends (Sum.elim ω₁ ξ₂) * q ^ compCount ends (Sum.elim ω₂ ξ₁)) := by ring
    _ ≤ (bondWeight p₂ (Sum.elim (ω₁ ⊔ ω₂) ξ₂) * bondWeight p₁ (Sum.elim (ω₁ ⊓ ω₂) ξ₁)) *
        (q ^ compCount ends (Sum.elim (ω₁ ⊔ ω₂) ξ₂) * q ^ compCount ends (Sum.elim (ω₁ ⊓ ω₂) ξ₁)) :=
        mul_le_mul hbond hcomp (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _)) hbond_nonneg
    _ = bondWeight p₂ (Sum.elim (ω₁ ⊔ ω₂) ξ₂) * q ^ compCount ends (Sum.elim (ω₁ ⊔ ω₂) ξ₂) *
        (bondWeight p₁ (Sum.elim (ω₁ ⊓ ω₂) ξ₁) * q ^ compCount ends (Sum.elim (ω₁ ⊓ ω₂) ξ₁)) := by ring

/-- **Stochastic Comparison in Boundary Conditions & `p`**:
    `ϕ^{ξ₂}_{E_in, p₂, q} ≥_st ϕ^{ξ₁}_{E_in, p₁, q}` whenever `p₁ ≤ p₂`, `ξ₁ ≤ ξ₂`, `q ≥ 1`. -/
theorem fk_cond_boundary_stochDom (ends : E_in ⊕ E_out → V × V)
    {p₁ p₂ q : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    {ξ₁ ξ₂ : E_out → Bool} (hξ : ξ₁ ≤ ξ₂) :
    StochDom
      (fkBdryCondDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith) ξ₂)
      (fkBdryCondDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith) ξ₁) :=
  holley_theorem _ _ (fk_cond_boundary_holley_cond ends hp₁0 hp₁2 hp₂1 hq hξ)

/-- **Wired Boundary Dominates Free Boundary (`ϕ¹ ≥_st ϕ⁰`)**:
    for any finite graph split `(E_in, E_out)`, `p ∈ (0, 1)`, `q ≥ 1`. -/
theorem fk_cond_wired_dom_free (ends : E_in ⊕ E_out → V × V)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    StochDom
      (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => true))
      (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => false)) :=
  fk_cond_boundary_stochDom ends hp0 le_rfl hp1 hq (fun _ => Bool.false_le true)

/-- **DLR / Domain-Markov Sandwich (Monotone Exhaustion Key Lemma)**:
    if `μ_in` is ANY convex mixture of `fkBdryCondDist ends p q ... ξ` over exterior
    configurations `ξ : E_out → Bool` (such as the marginal on `E_in` of a larger-volume
    FK measure `ϕ_{Λ₂}` with `Λ₁ ⊆ Λ₂`), then `μ_in` is stochastically sandwiched
    between the free and wired boundary FK measures on `E_in`:
      `ϕ⁰_{E_in} ≤_st μ_in ≤_st ϕ¹_{E_in}`. -/
theorem fk_dlr_marginal_sandwiched (ends : E_in ⊕ E_out → V × V)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (ν_out : FinDist (E_out → Bool)) (μ_in : FinDist (E_in → Bool))
    (h_dlr : ∀ ω : E_in → Bool,
      μ_in.p ω = ∑ ξ : E_out → Bool, ν_out.p ξ * (fkBdryCondDist ends p q hp0 hp1 (by linarith) ξ).p ω) :
    StochDom μ_in (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => false)) ∧
    StochDom (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => true)) μ_in := by
  have hexp_eq : ∀ f : (E_in → Bool) → ℝ,
      μ_in.expect f = ∑ ξ : E_out → Bool,
        ν_out.p ξ * (fkBdryCondDist ends p q hp0 hp1 (by linarith) ξ).expect f := by
    intro f
    unfold FinDist.expect
    simp_rw [h_dlr, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  constructor
  · intro f hf
    rw [hexp_eq f]
    have h1 : (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => false)).expect f =
        ∑ ξ : E_out → Bool,
          ν_out.p ξ * (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => false)).expect f := by
      rw [← Finset.sum_mul, ν_out.sum_eq_one, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (ν_out.nonneg ξ)
    exact fk_cond_boundary_stochDom ends hp0 le_rfl hp1 hq (fun e => Bool.false_le (ξ e)) f hf
  · intro f hf
    rw [hexp_eq f]
    have h1 : (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => true)).expect f =
        ∑ ξ : E_out → Bool,
          ν_out.p ξ * (fkBdryCondDist ends p q hp0 hp1 (by linarith) (fun _ => true)).expect f := by
      rw [← Finset.sum_mul, ν_out.sum_eq_one, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (ν_out.nonneg ξ)
    exact fk_cond_boundary_stochDom ends hp0 le_rfl hp1 hq (fun e => Bool.le_true (ξ e)) f hf

end BoundaryComparisonDLR


/-! ### Part 3: Inclusion-Exclusion Uniqueness & Subsequence-Free Monotone Weak Limits -/

section CanonicalMonotoneWeakLimit

/-- Elementary atomic cylinder fixing all bonds in `F` to match `τ`. -/
def atomCylinder {d : ℕ} (F : Finset (LatVertex d × LatVertex d))
    (τ : (LatVertex d × LatVertex d) → Bool) : Set (InfBondConfig d) :=
  {ω | ∀ e ∈ F, ω e.1 e.2 = τ e}

lemma isCylinder_atomCylinder {d : ℕ} (F : Finset (LatVertex d × LatVertex d))
    (τ : (LatVertex d × LatVertex d) → Bool) :
    IsCylinder (atomCylinder F τ) := by
  refine ⟨F, fun ω₁ ω₂ h => ?_⟩
  simp only [atomCylinder, Set.mem_ofPred_eq]
  exact ⟨fun h1 e he => by rw [← h e he]; exact h1 e he,
         fun h2 e he => by rw [h e he]; exact h2 e he⟩

lemma increasing_atomCylinder_true {d : ℕ} (F : Finset (LatVertex d × LatVertex d)) :
    IsIncreasingEvent (atomCylinder F (fun _ => true)) := by
  intro ω₁ ω₂ hle h1 e he
  have h1e := h1 e he
  have h2e := hle e.1 e.2
  rw [h1e] at h2e
  exact Bool.eq_true_of_true_le h2e

/-- **Inclusion-Exclusion Uniqueness on Atomic Cylinders**:
    if two probability measures on `InfBondConfig d` agree on all increasing cylinders,
    then they agree on every atomic cylinder `atomCylinder F τ`. -/
theorem probMeasure_eq_atomCylinder_of_eq_on_inc {d : ℕ}
    {μ ν : Measure (InfBondConfig d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ A, IsCylinder A → IsIncreasingEvent A → μ A = ν A)
    (F : Finset (LatVertex d × LatVertex d))
    (τ : (LatVertex d × LatVertex d) → Bool) :
    μ (atomCylinder F τ) = ν (atomCylinder F τ) := by
  classical
  suffices ∀ k : ℕ, ∀ (F : Finset (LatVertex d × LatVertex d))
      (τ : (LatVertex d × LatVertex d) → Bool),
      (F.filter (fun e => τ e = false)).card = k →
      μ (atomCylinder F τ) = ν (atomCylinder F τ) from
    this (F.filter (fun e => τ e = false)).card F τ rfl
  intro k
  induction k with
  | zero =>
    intro F τ hk
    have hτ_true : ∀ e ∈ F, τ e = true := by
      intro e he
      cases h : τ e
      · exfalso
        have hmem : e ∈ F.filter (fun x => τ x = false) := Finset.mem_filter.mpr ⟨he, h⟩
        have hpos : 0 < (F.filter (fun x => τ x = false)).card := Finset.card_pos.mpr ⟨e, hmem⟩
        omega
      · rfl
    have hset : atomCylinder F τ = atomCylinder F (fun _ => true) := by
      ext ω; simp only [atomCylinder, Set.mem_ofPred_eq]
      exact ⟨fun h e he => by rw [h e he, hτ_true e he],
             fun h e he => by rw [h e he, hτ_true e he]⟩
    rw [hset]
    exact heq _ (isCylinder_atomCylinder F _) (increasing_atomCylinder_true F)
  | succ k ih =>
    intro F τ hk
    have hne : (F.filter (fun e => τ e = false)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀_filt⟩ := hne
    have he₀F : e₀ ∈ F := (Finset.mem_filter.mp he₀_filt).1
    have hτe₀ : τ e₀ = false := (Finset.mem_filter.mp he₀_filt).2
    let F' : Finset (LatVertex d × LatVertex d) := F.erase e₀
    let τ' : (LatVertex d × LatVertex d) → Bool := Function.update τ e₀ true
    have hunion : atomCylinder F' τ = atomCylinder F τ ∪ atomCylinder F τ' := by
      ext ω
      simp only [atomCylinder, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro h
        cases hω : ω e₀.1 e₀.2
        · left
          intro e he
          by_cases h_eq : e = e₀
          · subst h_eq; rw [hω, hτe₀]
          · exact h e (Finset.mem_erase.mpr ⟨h_eq, he⟩)
        · right
          intro e he
          by_cases h_eq : e = e₀
          · subst h_eq; simp [τ', hω]
          · simp [τ', h_eq, h e (Finset.mem_erase.mpr ⟨h_eq, he⟩)]
      · rintro (h | h) e he
        · exact h e (Finset.mem_of_mem_erase he)
        · have hne' : e ≠ e₀ := (Finset.mem_erase.mp he).1
          have := h e (Finset.mem_of_mem_erase he)
          simpa [τ', hne'] using this
    have hdisj : Disjoint (atomCylinder F τ) (atomCylinder F τ') := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      have a := h1 e₀ he₀F
      have b := h2 e₀ he₀F
      simp [hτe₀, τ'] at a b
      rw [a] at b; exact Bool.false_ne_true b
    have hcard_F' : (F'.filter (fun e => τ e = false)).card = k := by
      have hsub : F'.filter (fun e => τ e = false) =
          (F.filter (fun e => τ e = false)).erase e₀ := by
        ext e; simp [F', Finset.mem_filter, Finset.mem_erase, and_assoc]
      rw [hsub, Finset.card_erase_of_mem he₀_filt, hk]; omega
    have hcard_τ' : (F.filter (fun e => τ' e = false)).card = k := by
      have hsub : F.filter (fun e => τ' e = false) =
          (F.filter (fun e => τ e = false)).erase e₀ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_erase, τ']
        by_cases h_eq : e = e₀
        · subst h_eq; simp
        · simp [h_eq]
      rw [hsub, Finset.card_erase_of_mem he₀_filt, hk]; omega
    have heq_F' : μ (atomCylinder F' τ) = ν (atomCylinder F' τ) := ih F' τ hcard_F'
    have heq_τ' : μ (atomCylinder F τ') = ν (atomCylinder F τ') := ih F τ' hcard_τ'
    have hμ_add : μ (atomCylinder F' τ) = μ (atomCylinder F τ) + μ (atomCylinder F τ') := by
      rw [hunion, measure_union hdisj (isCylinder_atomCylinder F τ').measurableSet]
    have hν_add : ν (atomCylinder F' τ) = ν (atomCylinder F τ) + ν (atomCylinder F τ') := by
      rw [hunion, measure_union hdisj (isCylinder_atomCylinder F τ').measurableSet]
    have hsum : μ (atomCylinder F τ') + μ (atomCylinder F τ) =
        μ (atomCylinder F τ') + ν (atomCylinder F τ) := by
      rw [add_comm (μ (atomCylinder F τ')), add_comm (μ (atomCylinder F τ')),
          ← hμ_add, heq_F', hν_add, heq_τ']
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp hsum

/-- **Uniqueness on All Cylinders from Agreement on Increasing Cylinders**:
    any two probability measures on `InfBondConfig d` that agree on all increasing
    cylinders agree on EVERY cylinder event `s`. -/
theorem probMeasure_eq_on_cylinders_of_eq_on_inc {d : ℕ}
    {μ ν : Measure (InfBondConfig d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (heq : ∀ A, IsCylinder A → IsIncreasingEvent A → μ A = ν A)
    {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    μ s = ν s := by
  classical
  rcases hs with ⟨F, hF⟩
  let toCfg : (F → Bool) → InfBondConfig d :=
    fun g u v => if h : (u, v) ∈ F then g ⟨(u, v), h⟩ else false
  let toτ : (F → Bool) → (LatVertex d × LatVertex d) → Bool :=
    fun g e => if h : e ∈ F then g ⟨e, h⟩ else false
  let S : Finset (F → Bool) := Finset.univ.filter (fun g => toCfg g ∈ s)
  have hdecomp : s = ⋃ g ∈ S, atomCylinder F (toτ g) := by
    ext ω
    simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and, atomCylinder,
      Set.mem_ofPred_eq]
    constructor
    · intro hω
      let g : F → Bool := fun e => ω e.1.1 e.1.2
      refine ⟨g, ?_, ?_⟩
      · exact (hF (toCfg g) ω (fun e he => by simp [toCfg, g, he])).mpr hω
      · intro e he; simp [toτ, g, he]
    · rintro ⟨g, hg_in, hωg⟩
      refine (hF (toCfg g) ω (fun e he => ?_)).mp hg_in
      have h1 : ω e.1 e.2 = g ⟨e, he⟩ := by simpa [toτ, he] using hωg e he
      have h2 : toCfg g e.1 e.2 = g ⟨e, he⟩ := by simp [toCfg, he]
      exact h2.trans h1.symm
  have hdisj : Set.PairwiseDisjoint (↑S : Set (F → Bool)) (fun g => atomCylinder F (toτ g)) := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext ⟨e, he⟩
    have a := h1 e he
    have b := h2 e he
    simp [toτ, he] at a b
    exact a.symm.trans b
  rw [hdecomp, measure_biUnion_finset hdisj (fun g _ => (isCylinder_atomCylinder F _).measurableSet),
      measure_biUnion_finset hdisj (fun g _ => (isCylinder_atomCylinder F _).measurableSet)]
  exact Finset.sum_congr rfl fun g _ => probMeasure_eq_atomCylinder_of_eq_on_inc heq F (toτ g)

/-- Helper: if a sequence in `ENNReal` has every subsequence admitting a further
    subsequence converging to `L`, then the entire sequence converges to `L`. -/
lemma tendsto_of_subseq_limit_unique {u : ℕ → ENNReal} {L : ENNReal}
    (h_sub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => u (φ (ψ n))) atTop (nhds L)) :
    Tendsto u atTop (nhds L) := by
  by_contra hnot
  rw [Filter.tendsto_atTop'] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hinf⟩ := hnot
  let build : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
    (fun _ prev => Classical.choose (hinf (prev + 1)))
  have hbuild_mono : StrictMono build := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hge := (Classical.choose_spec (hinf (build n + 1))).1
    exact Nat.lt_of_succ_le hge
  have hbuild_not : ∀ n, u (build n) ∉ U := by
    intro n; cases n with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ n => exact (Classical.choose_spec (hinf (build n + 1))).2
  obtain ⟨ψ, _, hψ_tend⟩ := h_sub build hbuild_mono
  have hev : ∀ᶠ k in atTop, u (build (ψ k)) ∈ U := hψ_tend.eventually hU_nhds
  obtain ⟨k, hk⟩ := hev.exists
  exact hbuild_not (ψ k) hk

/-- **Subsequence-Free Canonical Existence & Uniqueness of Antitone (Wired) Weak Limit**:
    if `(μ_n)` is stochastically decreasing on increasing cylinders (`∀ n, μ_{n+1} ≤_cyl μ_n`),
    then there exists a **unique** probability measure `μ_∞` on `InfBondConfig d` such that
    the **entire** sequence `μ_n s → μ_∞ s` for EVERY cylinder event `s`, and
    `μ_∞ A = ⨅ n, μ_n A` on every increasing cylinder `A`. -/
theorem exists_unique_antitone_cylinder_limit {d : ℕ}
    (μ_seq : ℕ → Measure (InfBondConfig d))
    [∀ n, IsProbabilityMeasure (μ_seq n)]
    (h_anti : ∀ n, CylinderStochDom (μ_seq (n + 1)) (μ_seq n)) :
    ∃ μ_inf : Measure (InfBondConfig d),
      IsProbabilityMeasure μ_inf ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (μ_inf s))) ∧
      (∀ A, IsCylinder A → IsIncreasingEvent A → μ_inf A = ⨅ n, μ_seq n A) ∧
      (∀ ν : Measure (InfBondConfig d), IsProbabilityMeasure ν →
        (∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (ν s))) →
        ∀ s, IsCylinder s → ν s = μ_inf s) := by
  have h_anti_inc : ∀ A, IsCylinder A → IsIncreasingEvent A → Antitone (fun n => μ_seq n A) := by
    intro A hA_cyl hA_inc
    exact antitone_nat_of_succ_le fun n => h_anti n A hA_cyl hA_inc
  obtain ⟨φ₀, μ_inf, hφ₀_mono, hμ_prob, hμ_tend⟩ := exists_weak_subseq_limit μ_seq
  have hμ_inf_inc : ∀ A, IsCylinder A → IsIncreasingEvent A → μ_inf A = ⨅ n, μ_seq n A := by
    intro A hA_cyl hA_inc
    have htend_all : Tendsto (fun n => μ_seq n A) atTop (nhds (⨅ n, μ_seq n A)) :=
      tendsto_atTop_iInf (h_anti_inc A hA_cyl hA_inc)
    exact tendsto_nhds_unique (hμ_tend A hA_cyl) (htend_all.comp hφ₀_mono.tendsto_atTop)
  have h_full_tend : ∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (μ_inf s)) := by
    intro s hs
    refine tendsto_of_subseq_limit_unique fun φ hφ_mono => ?_
    obtain ⟨ψ, ν, hψ_mono, hν_prob, hν_tend⟩ := exists_weak_subseq_limit (fun n => μ_seq (φ n))
    have hν_eq_inc : ∀ A, IsCylinder A → IsIncreasingEvent A → ν A = μ_inf A := by
      intro A hA_cyl hA_inc
      have htend_all : Tendsto (fun n => μ_seq n A) atTop (nhds (⨅ n, μ_seq n A)) :=
        tendsto_atTop_iInf (h_anti_inc A hA_cyl hA_inc)
      have hν_val : ν A = ⨅ n, μ_seq n A :=
        tendsto_nhds_unique (hν_tend A hA_cyl)
          (htend_all.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      rw [hν_val, hμ_inf_inc A hA_cyl hA_inc]
    have hνs : ν s = μ_inf s :=
      probMeasure_eq_on_cylinders_of_eq_on_inc hν_eq_inc hs
    exact ⟨ψ, hψ_mono, hνs ▸ hν_tend s hs⟩
  refine ⟨μ_inf, hμ_prob, h_full_tend, hμ_inf_inc, ?_⟩
  intro ν hν_prob hν_tend s hs
  exact tendsto_nhds_unique (hν_tend s hs) (h_full_tend s hs)

/-- **Subsequence-Free Canonical Existence & Uniqueness of Monotone (Free) Weak Limit**:
    if `(μ_n)` is stochastically increasing on increasing cylinders (`∀ n, μ_n ≤_cyl μ_{n+1}`),
    then there exists a **unique** probability measure `μ_∞` on `InfBondConfig d` such that
    the **entire** sequence `μ_n s → μ_∞ s` for EVERY cylinder event `s`, and
    `μ_∞ A = ⨆ n, μ_n A` on every increasing cylinder `A`. -/
theorem exists_unique_monotone_cylinder_limit {d : ℕ}
    (μ_seq : ℕ → Measure (InfBondConfig d))
    [∀ n, IsProbabilityMeasure (μ_seq n)]
    (h_mono : ∀ n, CylinderStochDom (μ_seq n) (μ_seq (n + 1))) :
    ∃ μ_inf : Measure (InfBondConfig d),
      IsProbabilityMeasure μ_inf ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (μ_inf s))) ∧
      (∀ A, IsCylinder A → IsIncreasingEvent A → μ_inf A = ⨆ n, μ_seq n A) ∧
      (∀ ν : Measure (InfBondConfig d), IsProbabilityMeasure ν →
        (∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (ν s))) →
        ∀ s, IsCylinder s → ν s = μ_inf s) := by
  have h_mono_inc : ∀ A, IsCylinder A → IsIncreasingEvent A → Monotone (fun n => μ_seq n A) := by
    intro A hA_cyl hA_inc
    exact monotone_nat_of_le_succ fun n => h_mono n A hA_cyl hA_inc
  obtain ⟨φ₀, μ_inf, hφ₀_mono, hμ_prob, hμ_tend⟩ := exists_weak_subseq_limit μ_seq
  have hμ_inf_inc : ∀ A, IsCylinder A → IsIncreasingEvent A → μ_inf A = ⨆ n, μ_seq n A := by
    intro A hA_cyl hA_inc
    have htend_all : Tendsto (fun n => μ_seq n A) atTop (nhds (⨆ n, μ_seq n A)) :=
      tendsto_atTop_iSup (h_mono_inc A hA_cyl hA_inc)
    exact tendsto_nhds_unique (hμ_tend A hA_cyl) (htend_all.comp hφ₀_mono.tendsto_atTop)
  have h_full_tend : ∀ s, IsCylinder s → Tendsto (fun n => μ_seq n s) atTop (nhds (μ_inf s)) := by
    intro s hs
    refine tendsto_of_subseq_limit_unique fun φ hφ_mono => ?_
    obtain ⟨ψ, ν, hψ_mono, hν_prob, hν_tend⟩ := exists_weak_subseq_limit (fun n => μ_seq (φ n))
    have hν_eq_inc : ∀ A, IsCylinder A → IsIncreasingEvent A → ν A = μ_inf A := by
      intro A hA_cyl hA_inc
      have htend_all : Tendsto (fun n => μ_seq n A) atTop (nhds (⨆ n, μ_seq n A)) :=
        tendsto_atTop_iSup (h_mono_inc A hA_cyl hA_inc)
      have hν_val : ν A = ⨆ n, μ_seq n A :=
        tendsto_nhds_unique (hν_tend A hA_cyl)
          (htend_all.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      rw [hν_val, hμ_inf_inc A hA_cyl hA_inc]
    have hνs : ν s = μ_inf s :=
      probMeasure_eq_on_cylinders_of_eq_on_inc hν_eq_inc hs
    exact ⟨ψ, hψ_mono, hνs ▸ hν_tend s hs⟩
  refine ⟨μ_inf, hμ_prob, h_full_tend, hμ_inf_inc, ?_⟩
  intro ν hν_prob hν_tend s hs
  exact tendsto_nhds_unique (hν_tend s hs) (h_full_tend s hs)

end CanonicalMonotoneWeakLimit


/-! ### Part 4: Concrete `CylinderFKFamily → PercolationModel` Bridge -/

section CylinderFKFamilyBridge

/-- A family of infinite-volume FK probability measures `(μ_bulk p, μ_slab k p)`
    requiring ONLY `CylinderStochDom` (the exact dominance automatically inherited
    from finite-volume Holley/FKG comparison via `weak_limit_preserves_cylinder_dom`). -/
structure CylinderFKFamily where
  d : ℕ
  q : ℕ
  hd : 3 ≤ d
  hq : 2 ≤ q
  μ_bulk : ℝ → Measure (InfBondConfig d)
  μ_slab : ℕ → ℝ → Measure (InfBondConfig d)
  μ_bulk_prob : ∀ p, IsProbabilityMeasure (μ_bulk p)
  μ_slab_prob : ∀ k p, IsProbabilityMeasure (μ_slab k p)
  μ_bulk_mono : ∀ ⦃p₁ p₂⦄, p₁ ≤ p₂ → CylinderStochDom (μ_bulk p₁) (μ_bulk p₂)
  μ_slab_mono_p : ∀ k ⦃p₁ p₂⦄, p₁ ≤ p₂ → CylinderStochDom (μ_slab k p₁) (μ_slab k p₂)
  μ_slab_mono_k : ∀ p ⦃k₁ k₂⦄, k₁ ≤ k₂ → CylinderStochDom (μ_slab k₁ p) (μ_slab k₂ p)
  μ_slab_le_bulk : ∀ k p, CylinderStochDom (μ_slab k p) (μ_bulk p)
  μ_bulk_zero : μ_bulk 0 = Measure.dirac (allClosedConfig d)
  μ_bulk_one : μ_bulk 1 = Measure.dirac (allOpenConfig d)
  μ_slab_one : μ_slab 1 1 = Measure.dirac (allOpenConfig d)

attribute [instance] CylinderFKFamily.μ_bulk_prob CylinderFKFamily.μ_slab_prob

/-- **Direct Construction of `PercolationModel` from `CylinderFKFamily`**:
    upgrades cylinder-level stochastic dominance (preserved by weak limits) to full
    percolation-event monotonicity via `cylinder_dom_implies_bulk_percolation_le`
    and `cylinder_dom_implies_slab_percolation_le`. -/
noncomputable def CylinderFKFamily.toPercolationModel (F : CylinderFKFamily) :
    PercolationModel where
  d := F.d
  q := F.q
  hd := F.hd
  hq := F.hq
  θ := fun p => (F.μ_bulk p (bulkPercolationEvent F.d)).toReal
  θ_hat := fun k p => (F.μ_slab k p (slabPercolationEvent F.d k)).toReal
  θ_nonneg := fun _ => ENNReal.toReal_nonneg
  θ_le_one := fun p => by
    have hle : F.μ_bulk p (bulkPercolationEvent F.d) ≤ 1 :=
      prob_le_one (μ := F.μ_bulk p) (s := bulkPercolationEvent F.d)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  θ_mono := fun p₁ p₂ hp =>
    ENNReal.toReal_mono (prob_measure_ne_top (F.μ_bulk p₂) _)
      (cylinder_dom_implies_bulk_percolation_le (F.μ_bulk_mono hp))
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
      (cylinder_dom_implies_slab_percolation_le (F.μ_slab_mono_p k hp))
  θ_hat_mono_k := fun p k₁ k₂ hk => by
    have h1 : F.μ_slab k₁ p (slabPercolationEvent F.d k₁) ≤
        F.μ_slab k₂ p (slabPercolationEvent F.d k₁) :=
      cylinder_dom_implies_slab_percolation_le (F.μ_slab_mono_k p hk)
    have h2 : F.μ_slab k₂ p (slabPercolationEvent F.d k₁) ≤
        F.μ_slab k₂ p (slabPercolationEvent F.d k₂) :=
      measure_mono (slabPercolationEvent_mono_k hk)
    exact ENNReal.toReal_mono (prob_measure_ne_top (F.μ_slab k₂ p) _) (le_trans h1 h2)
  θ_hat_le_θ := fun k p => by
    have h1 : F.μ_slab k p (slabPercolationEvent F.d k) ≤
        F.μ_bulk p (slabPercolationEvent F.d k) :=
      cylinder_dom_implies_slab_percolation_le (F.μ_slab_le_bulk k p)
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

/-- **Domain Monotonicity (`p_c ≤ p_hat_c`)** for any `CylinderFKFamily`. -/
theorem CylinderFKFamily.p_c_le_p_hat_c (F : CylinderFKFamily) :
    F.toPercolationModel.p_c ≤ F.toPercolationModel.p_hat_c :=
  domain_monotonicity_p_c_le_p_hat_c F.toPercolationModel

end CylinderFKFamilyBridge

end SlabPercolation
