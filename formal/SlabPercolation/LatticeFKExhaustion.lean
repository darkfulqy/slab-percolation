/-
  SlabPercolation/LatticeFKExhaustion.lean
  =============================================================================
  Concrete `ℤ^d` finite-box exhaustion, domain monotonicity, canonical
  infinite-volume free (`ϕ⁰`) and wired (`ϕ¹`) FK random-cluster measures,
  infinite-volume FKG, wired-dominates-free comparison, and concrete
  `CylinderFKFamily` / `PercolationModel` instantiations (0 `sorry`, 0 custom `axiom`).

  Contents:
    1. Finite-FK Marginalization & Constant-Shift `compCount` Invariance:
       - `marginalIn`, `marginalOut`, `fkDist_marginal_eq_mixture`
       - `fkBdryCondDist_p_eq_fkDist_p_of_compCount_shift`
       - `embedFinDist_free_marginal_dom`, `embedFinDist_wired_marginal_dom`
    2. General Graph Component-Counting Lemmas:
       - `compCount_free_inclusion` (adding isolated exterior vertices shifts
         `compCount` by a constant independent of `ω`)
       - `compCount_wired_quotient` (collapsing a connected wired fiber preserves
         `compCount` exactly)
    3. Concrete `ℤ^d` Lattice Edges, Boxes `Λ_n = [-n, n]^d`, and Slabs `S_k`:
       - Canonical oriented nearest-neighbor edges `(u, stepVertex d u i)` with
         undirected injectivity (`canonicalEdge_undirected_inj`)
       - General finite-edge-set free FK measures `freeEdgeFKMeasure` with
         universal domain monotonicity (`freeEdgeFKMeasure_mono_edgeSet`:
         `E₁ ⊆ E₂ → CylinderStochDom ϕ⁰_{E₁} ϕ⁰_{E₂}`)
       - Canonical bulk free limit `freeFKMeasure` (`ϕ⁰_{ℤ^d, p, q}`),
         canonical slab free limit `freeSlabFKMeasure` (`ϕ⁰_{S_k, p, q}`),
         and canonical bulk wired limit `wiredFKMeasure` (`ϕ¹_{ℤ^d, p, q}`)
         — all obtained as subsequence-free full-sequence weak limits
    4. Concrete `CylinderFKFamily` & `PercolationModel` Instantiations:
       - `freeFKMeasure_fkg`, `freeSlabFKMeasure_fkg`, `wiredFKMeasure_fkg`
       - `wiredFKMeasure_dom_freeFKMeasure` (`ϕ⁰ ≤_st ϕ¹` on `ℤ^d`)
       - `freeFKFamily d q hd hq : CylinderFKFamily`
       - `wiredFKFamily d q hd hq : CylinderFKFamily`
       - `freeFKFamily_p_c_le_p_hat_c`, `wiredFKFamily_p_c_le_p_hat_c`
-/

import SlabPercolation.InfiniteVolumeFKBridge

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology Finset

namespace SlabPercolation

/-! ### Part 1: Finite-FK Marginalization & `compCount` Shift Invariance -/

section FiniteFKMarginal

open Classical

variable {V V₁ V₂ E_in E_out : Type*}
variable [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
variable [Fintype V₂] [DecidableEq V₂]
variable [Fintype E_in] [DecidableEq E_in] [Fintype E_out] [DecidableEq E_out]

/-- Equivalence between `(E_in ⊕ E_out → Bool)` and `(E_in → Bool) × (E_out → Bool)`. -/
def sumBoolEquiv (E_in E_out : Type*) :
    (E_in ⊕ E_out → Bool) ≃ (E_in → Bool) × (E_out → Bool) where
  toFun ω := (fun e => ω (Sum.inl e), fun e => ω (Sum.inr e))
  invFun p := Sum.elim p.1 p.2
  left_inv ω := by funext e; cases e <;> rfl
  right_inv p := by ext e <;> rfl

/-- Marginal distribution on `E_in` of any joint distribution on `E_in ⊕ E_out`. -/
noncomputable def marginalIn (μ : FinDist (E_in ⊕ E_out → Bool)) : FinDist (E_in → Bool) where
  p ω := ∑ ξ : E_out → Bool, μ.p (Sum.elim ω ξ)
  nonneg ω := Finset.sum_nonneg fun ξ _ => μ.nonneg _
  sum_eq_one := by
    rw [← Fintype.sum_prod_type']
    have h := Equiv.sum_comp (sumBoolEquiv E_in E_out).symm μ.p
    simpa [sumBoolEquiv] using h.trans μ.sum_eq_one

/-- Marginal distribution on `E_out` of any joint distribution on `E_in ⊕ E_out`. -/
noncomputable def marginalOut (μ : FinDist (E_in ⊕ E_out → Bool)) : FinDist (E_out → Bool) where
  p ξ := ∑ ω : E_in → Bool, μ.p (Sum.elim ω ξ)
  nonneg ξ := Finset.sum_nonneg fun ω _ => μ.nonneg _
  sum_eq_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    have h := Equiv.sum_comp (sumBoolEquiv E_in E_out).symm μ.p
    simpa [sumBoolEquiv] using h.trans μ.sum_eq_one

/-- **Exact DLR Marginal Decomposition**:
    for any `fkDist` on `E_in ⊕ E_out`, its marginal on `E_in` is a convex mixture
    of `fkBdryCondDist` weighted by its exterior marginal on `E_out`. -/
theorem fkDist_marginal_eq_mixture (ends : E_in ⊕ E_out → V × V)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (ω : E_in → Bool) :
    (marginalIn (fkDist ends p q hp0 hp1 hq0)).p ω =
      ∑ ξ : E_out → Bool,
        (marginalOut (fkDist ends p q hp0 hp1 hq0)).p ξ *
          (fkBdryCondDist ends p q hp0 hp1 hq0 ξ).p ω := by
  dsimp [marginalIn, marginalOut, fkDist, fkBdryCondDist]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hZξ : 0 < ∑ ω' : E_in → Bool, fkBdryCondWeight ends p q ξ ω' :=
    lt_of_lt_of_le (fkBdryCondWeight_pos ends hp0 hp1 hq0 ξ (fun _ => false))
      (Finset.single_le_sum (f := fun ω' => fkBdryCondWeight ends p q ξ ω')
        (fun ω' _ => (fkBdryCondWeight_pos ends hp0 hp1 hq0 ξ ω').le) (Finset.mem_univ _))
  have hsum_eq :
      ∑ ω' : E_in → Bool,
        fkWeight ends p q (Sum.elim ω' ξ) / ∑ ω'' : E_in ⊕ E_out → Bool, fkWeight ends p q ω'' =
      (∑ ω' : E_in → Bool, fkBdryCondWeight ends p q ξ ω') /
        ∑ ω'' : E_in ⊕ E_out → Bool, fkWeight ends p q ω'' := by
    rw [← Finset.sum_div]
    rfl
  rw [hsum_eq]
  change fkBdryCondWeight ends p q ξ ω / _ = _
  field_simp [hZξ.ne']

/-- **Constant-Shift `compCount` Invariance**:
    if fixing the exterior configuration `ξ : E_out → Bool` shifts `compCount` by a
    constant independent of `ω : E_in → Bool`, then `fkBdryCondDist` equals `fkDist`. -/
theorem fkBdryCondDist_p_eq_fkDist_p_of_compCount_shift
    (ends₁ : E_in → V₁ × V₁) (ends₂ : E_in ⊕ E_out → V₂ × V₂)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (ξ : E_out → Bool) (c₁ c₂ : ℕ)
    (hcomp : ∀ ω : E_in → Bool,
      compCount ends₂ (Sum.elim ω ξ) + c₁ = compCount ends₁ ω + c₂) :
    ∀ ω : E_in → Bool,
      (fkBdryCondDist ends₂ p q hp0 hp1 hq0 ξ).p ω =
        (fkDist ends₁ p q hp0 hp1 hq0).p ω := by
  let K_edge : ℝ := bondWeight p ξ
  have hK_edge_pos : 0 < K_edge := by
    unfold K_edge bondWeight
    refine Finset.prod_pos fun e _ => ?_
    split_ifs <;> linarith
  have hqc₁_pos : 0 < q ^ c₁ := pow_pos hq0 c₁
  let K : ℝ := K_edge * q ^ c₂ / q ^ c₁
  have hK_pos : 0 < K := div_pos (mul_pos hK_edge_pos (pow_pos hq0 c₂)) hqc₁_pos
  have hweight : ∀ ω : E_in → Bool,
      fkBdryCondWeight ends₂ p q ξ ω = K * fkWeight ends₁ p q ω := by
    intro ω
    unfold fkBdryCondWeight fkWeight
    have hprod : bondWeight p (Sum.elim ω ξ) = bondWeight p ω * K_edge := by
      unfold bondWeight K_edge
      rw [Fintype.prod_sum_type]
      rfl
    have hpow : q ^ compCount ends₂ (Sum.elim ω ξ) * q ^ c₁ =
        q ^ compCount ends₁ ω * q ^ c₂ := by
      rw [← pow_add, ← pow_add, hcomp ω]
    have hpow' : q ^ compCount ends₂ (Sum.elim ω ξ) =
        q ^ compCount ends₁ ω * (q ^ c₂ / q ^ c₁) := by
      rw [mul_div_assoc', eq_div_iff hqc₁_pos.ne']
      exact hpow
    rw [hprod, hpow']
    dsimp only [K]
    ring
  intro ω
  dsimp [fkBdryCondDist, fkDist]
  simp_rw [hweight, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hK_pos.ne'

/-- Corollary: `fkBdryCondDist` and `fkDist` have identical expectations under a constant
    `compCount` shift. -/
lemma fkBdryCondDist_expect_eq_fkDist_expect_of_compCount_shift
    (ends₁ : E_in → V₁ × V₁) (ends₂ : E_in ⊕ E_out → V₂ × V₂)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (ξ : E_out → Bool) (c₁ c₂ : ℕ)
    (hcomp : ∀ ω : E_in → Bool,
      compCount ends₂ (Sum.elim ω ξ) + c₁ = compCount ends₁ ω + c₂)
    (f : (E_in → Bool) → ℝ) :
    (fkBdryCondDist ends₂ p q hp0 hp1 hq0 ξ).expect f =
      (fkDist ends₁ p q hp0 hp1 hq0).expect f := by
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [fkBdryCondDist_p_eq_fkDist_p_of_compCount_shift ends₁ ends₂ hp0 hp1 hq0 ξ c₁ c₂ hcomp ω]

/-- Undirected injectivity of an edge map into `LatVertex d × LatVertex d`. -/
def UndirectedInj {d : ℕ} {E : Type*} (edgeMap : E → LatVertex d × LatVertex d) : Prop :=
  ∀ e₁ e₂ : E, edgeMap e₁ = edgeMap e₂ ∨ edgeMap e₁ = (edgeMap e₂).swap → e₁ = e₂

/-- Pointwise comparison of `embedConfig` under free (`allClosedConfig`) boundary extension. -/
lemma embedConfig_le_extend_free {d : ℕ}
    (edgeMap₁ : E_in → LatVertex d × LatVertex d)
    (edgeMap₂ : E_in ⊕ E_out → LatVertex d × LatVertex d)
    (hcompat : ∀ e : E_in, edgeMap₂ (Sum.inl e) = edgeMap₁ e)
    (hinj : UndirectedInj edgeMap₂)
    (ω : E_in → Bool) (ξ : E_out → Bool) :
    embedConfig edgeMap₁ (allClosedConfig d) ω ≤
      embedConfig edgeMap₂ (allClosedConfig d) (Sum.elim ω ξ) := by
  intro u v
  unfold embedConfig
  by_cases h1 : ∃ e : E_in, edgeMap₁ e = (u, v) ∨ edgeMap₁ e = (v, u)
  · have h2 : ∃ e' : E_in ⊕ E_out, edgeMap₂ e' = (u, v) ∨ edgeMap₂ e' = (v, u) := by
      rcases h1 with ⟨e, he⟩
      exact ⟨Sum.inl e, by rwa [hcompat e]⟩
    rw [dif_pos h1, dif_pos h2]
    have hchoose : Classical.choose h2 = Sum.inl (Classical.choose h1) := by
      apply hinj
      have hspec1 := Classical.choose_spec h1
      have hspec2 := Classical.choose_spec h2
      rw [hcompat]
      rcases hspec2 with h2a | h2b <;> rcases hspec1 with h1a | h1b
      · left; exact h2a.trans h1a.symm
      · right; rw [h2a, h1b]; rfl
      · right; rw [h2b, h1a]; rfl
      · left; exact h2b.trans h1b.symm
    rw [hchoose]
    exact le_rfl
  · rw [dif_neg h1]
    exact Bool.false_le _

/-- Pointwise comparison of `embedConfig` under wired (`allOpenConfig`) boundary restriction. -/
lemma embedConfig_extend_wired_le {d : ℕ}
    (edgeMap₁ : E_in → LatVertex d × LatVertex d)
    (edgeMap₂ : E_in ⊕ E_out → LatVertex d × LatVertex d)
    (hcompat : ∀ e : E_in, edgeMap₂ (Sum.inl e) = edgeMap₁ e)
    (hinj : UndirectedInj edgeMap₂)
    (ω : E_in → Bool) (ξ : E_out → Bool) :
    embedConfig edgeMap₂ (allOpenConfig d) (Sum.elim ω ξ) ≤
      embedConfig edgeMap₁ (allOpenConfig d) ω := by
  intro u v
  unfold embedConfig
  by_cases h1 : ∃ e : E_in, edgeMap₁ e = (u, v) ∨ edgeMap₁ e = (v, u)
  · have h2 : ∃ e' : E_in ⊕ E_out, edgeMap₂ e' = (u, v) ∨ edgeMap₂ e' = (v, u) := by
      rcases h1 with ⟨e, he⟩
      exact ⟨Sum.inl e, by rwa [hcompat e]⟩
    rw [dif_pos h1, dif_pos h2]
    have hchoose : Classical.choose h2 = Sum.inl (Classical.choose h1) := by
      apply hinj
      have hspec1 := Classical.choose_spec h1
      have hspec2 := Classical.choose_spec h2
      rw [hcompat]
      rcases hspec2 with h2a | h2b <;> rcases hspec1 with h1a | h1b
      · left; exact h2a.trans h1a.symm
      · right; rw [h2a, h1b]; rfl
      · right; rw [h2b, h1a]; rfl
      · left; exact h2b.trans h1b.symm
    rw [hchoose]
    exact le_rfl
  · rw [dif_neg h1]
    exact Bool.le_true _

/-- **Free-Boundary Extension Dominance**:
    if `marginalIn μ_full` dominates `μ_in`, then embedding `μ_in` with `allClosedConfig`
    is dominated on all increasing cylinders by embedding `μ_full` with `allClosedConfig`. -/
theorem embedFinDist_free_marginal_dom {d : ℕ}
    (edgeMap₁ : E_in → LatVertex d × LatVertex d)
    (edgeMap₂ : E_in ⊕ E_out → LatVertex d × LatVertex d)
    (hcompat : ∀ e : E_in, edgeMap₂ (Sum.inl e) = edgeMap₁ e)
    (hinj : UndirectedInj edgeMap₂)
    (μ_in : FinDist (E_in → Bool)) (μ_full : FinDist (E_in ⊕ E_out → Bool))
    (hdom : StochDom (marginalIn μ_full) μ_in) :
    CylinderStochDom
      (embedFinDist edgeMap₁ (allClosedConfig d) μ_in)
      (embedFinDist edgeMap₂ (allClosedConfig d) μ_full) := by
  intro s hs hinc
  rw [embedFinDist_apply_eq_ofReal_expect edgeMap₁ (allClosedConfig d) μ_in hs.measurableSet,
      embedFinDist_apply_eq_ofReal_expect edgeMap₂ (allClosedConfig d) μ_full hs.measurableSet]
  apply ENNReal.ofReal_le_ofReal
  let f : (E_in → Bool) → ℝ := fun ω =>
    if embedConfig edgeMap₁ (allClosedConfig d) ω ∈ s then 1 else 0
  have hf_inc : IsIncreasing f := by
    intro ω₁ ω₂ hle
    dsimp only [f]
    by_cases h1 : embedConfig edgeMap₁ (allClosedConfig d) ω₁ ∈ s
    · have h2 := hinc (embedConfig_mono edgeMap₁ (allClosedConfig d) hle) h1
      simp [h1, h2]
    · by_cases h2 : embedConfig edgeMap₁ (allClosedConfig d) ω₂ ∈ s <;> simp [h1, h2]
  have hstep1 : μ_in.expect f ≤ (marginalIn μ_full).expect f := hdom f hf_inc
  have hstep2 : (marginalIn μ_full).expect f ≤
      μ_full.expect (fun ω' => if embedConfig edgeMap₂ (allClosedConfig d) ω' ∈ s then (1 : ℝ) else 0) := by
    unfold FinDist.expect marginalIn
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    have hrew := Equiv.sum_comp (sumBoolEquiv E_in E_out).symm
      (fun ω' => μ_full.p ω' * if embedConfig edgeMap₂ (allClosedConfig d) ω' ∈ s then (1 : ℝ) else 0)
    rw [← hrew]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [sumBoolEquiv, Equiv.coe_fn_symm_mk, f]
    refine mul_le_mul_of_nonneg_left ?_ (μ_full.nonneg _)
    by_cases h1 : embedConfig edgeMap₁ (allClosedConfig d) p.1 ∈ s
    · have h2 := hinc (embedConfig_le_extend_free edgeMap₁ edgeMap₂ hcompat hinj p.1 p.2) h1
      simp [h1, h2]
    · by_cases h2 : embedConfig edgeMap₂ (allClosedConfig d) (Sum.elim p.1 p.2) ∈ s <;>
        simp [h1, h2]
  exact le_trans hstep1 hstep2

/-- **Wired-Boundary Restriction Dominance**:
    if `μ_in` dominates `marginalIn μ_full`, then embedding `μ_full` with `allOpenConfig`
    is dominated on all increasing cylinders by embedding `μ_in` with `allOpenConfig`. -/
theorem embedFinDist_wired_marginal_dom {d : ℕ}
    (edgeMap₁ : E_in → LatVertex d × LatVertex d)
    (edgeMap₂ : E_in ⊕ E_out → LatVertex d × LatVertex d)
    (hcompat : ∀ e : E_in, edgeMap₂ (Sum.inl e) = edgeMap₁ e)
    (hinj : UndirectedInj edgeMap₂)
    (μ_in : FinDist (E_in → Bool)) (μ_full : FinDist (E_in ⊕ E_out → Bool))
    (hdom : StochDom μ_in (marginalIn μ_full)) :
    CylinderStochDom
      (embedFinDist edgeMap₂ (allOpenConfig d) μ_full)
      (embedFinDist edgeMap₁ (allOpenConfig d) μ_in) := by
  intro s hs hinc
  rw [embedFinDist_apply_eq_ofReal_expect edgeMap₂ (allOpenConfig d) μ_full hs.measurableSet,
      embedFinDist_apply_eq_ofReal_expect edgeMap₁ (allOpenConfig d) μ_in hs.measurableSet]
  apply ENNReal.ofReal_le_ofReal
  let f : (E_in → Bool) → ℝ := fun ω =>
    if embedConfig edgeMap₁ (allOpenConfig d) ω ∈ s then 1 else 0
  have hf_inc : IsIncreasing f := by
    intro ω₁ ω₂ hle
    dsimp only [f]
    by_cases h1 : embedConfig edgeMap₁ (allOpenConfig d) ω₁ ∈ s
    · have h2 := hinc (embedConfig_mono edgeMap₁ (allOpenConfig d) hle) h1
      simp [h1, h2]
    · by_cases h2 : embedConfig edgeMap₁ (allOpenConfig d) ω₂ ∈ s <;> simp [h1, h2]
  have hstep1 :
      μ_full.expect (fun ω' => if embedConfig edgeMap₂ (allOpenConfig d) ω' ∈ s then (1 : ℝ) else 0) ≤
        (marginalIn μ_full).expect f := by
    unfold FinDist.expect marginalIn
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    have hrew := Equiv.sum_comp (sumBoolEquiv E_in E_out).symm
      (fun ω' => μ_full.p ω' * if embedConfig edgeMap₂ (allOpenConfig d) ω' ∈ s then (1 : ℝ) else 0)
    rw [← hrew]
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [sumBoolEquiv, Equiv.coe_fn_symm_mk, f]
    refine mul_le_mul_of_nonneg_left ?_ (μ_full.nonneg _)
    by_cases h1 : embedConfig edgeMap₂ (allOpenConfig d) (Sum.elim p.1 p.2) ∈ s
    · have h2 := hinc (embedConfig_extend_wired_le edgeMap₁ edgeMap₂ hcompat hinj p.1 p.2) h1
      simp [h1, h2]
    · by_cases h2 : embedConfig edgeMap₁ (allOpenConfig d) p.1 ∈ s <;> simp [h1, h2]
  exact le_trans hstep1 (hdom f hf_inc)

end FiniteFKMarginal

/-! ### Part 2: General Graph `compCount` Inclusion & Quotient Lemmas -/

section GraphCompCountLemmas

open Classical

variable {V₁ V₂ E_in E_out : Type*}
variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
variable [Fintype E_in] [DecidableEq E_in] [Fintype E_out] [DecidableEq E_out]

/-- **Free-Inclusion `compCount` Shift**:
    embedding `V₁ ↪ V₂` and closing all exterior edges `E_out` adds exactly
    `Fintype.card {v : V₂ // v ∉ Set.range ι}` isolated components. -/
theorem compCount_free_inclusion
    (ι : V₁ ↪ V₂) (ends₁ : E_in → V₁ × V₁) (ends₂ : E_in ⊕ E_out → V₂ × V₂)
    (hcompat : ∀ e : E_in, ends₂ (Sum.inl e) = (ι (ends₁ e).1, ι (ends₁ e).2))
    (ω : E_in → Bool) :
    compCount ends₂ (Sum.elim ω (fun _ => false)) =
      compCount ends₁ ω + Fintype.card {v : V₂ // v ∉ Set.range ι} := by
  let G₁ := openGraph ends₁ ω
  let G₂ := openGraph ends₂ (Sum.elim ω (fun _ => false))
  have hadj_iff : ∀ u v : V₂, G₂.Adj u v ↔
      ∃ x y : V₁, u = ι x ∧ v = ι y ∧ G₁.Adj x y := by
    intro u v
    constructor
    · intro ⟨hne, e, he_open, he_ends⟩
      cases e with
      | inr e_out => simp at he_open
      | inl e_in =>
        rw [hcompat e_in] at he_ends
        dsimp only at he_ends
        rcases he_ends with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨(ends₁ e_in).1, (ends₁ e_in).2, hu.symm, hv.symm, ?_, e_in, he_open, Or.inl ⟨rfl, rfl⟩⟩
          intro hxy; exact hne (by rw [← hu, ← hv, hxy])
        · refine ⟨(ends₁ e_in).2, (ends₁ e_in).1, hv.symm, hu.symm, ?_, e_in, he_open, Or.inr ⟨rfl, rfl⟩⟩
          intro hxy; exact hne (by rw [← hu, ← hv, hxy])
    · rintro ⟨x, y, rfl, rfl, hne, e_in, he_open, he_ends⟩
      refine ⟨fun h => hne (ι.injective h), Sum.inl e_in, he_open, ?_⟩
      rw [hcompat e_in]; dsimp only
      rcases he_ends with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by rw [hx], by rw [hy]⟩
      · exact Or.inr ⟨by rw [hx], by rw [hy]⟩
  have hreach_img : ∀ x y : V₁, G₂.Reachable (ι x) (ι y) ↔ G₁.Reachable x y := by
    intro x y
    constructor
    · intro ⟨w⟩
      suffices ∀ {u v : V₂} (w : G₂.Walk u v) (x' y' : V₁),
          u = ι x' → v = ι y' → G₁.Reachable x' y' from this w x y rfl rfl
      intro u v w
      induction w with
      | nil => intro x' y' hx hy; rw [ι.injective (hx.symm.trans hy)]
      | @cons a b c hab _ ih =>
        intro x' y' ha hc
        rcases (hadj_iff a b).mp hab with ⟨x₁, x₂, ha', hb', h12⟩
        have hx : x' = x₁ := ι.injective (ha.symm.trans ha')
        rw [hx]
        exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil⟩
          (ih x₂ y' hb' hc)
    · intro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have h2 : G₂.Adj (ι a) (ι b) := (hadj_iff _ _).mpr ⟨a, b, rfl, rfl, hab⟩
        exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil⟩ ih
  have hisol : ∀ u v : V₂, u ∉ Set.range ι → G₂.Reachable u v → u = v := by
    intro u v hu ⟨w⟩
    cases w with
    | nil => rfl
    | cons hadj _ =>
      rcases (hadj_iff _ _).mp hadj with ⟨x, _, rfl, _, _⟩
      exact absurd ⟨x, rfl⟩ hu
  let toFunAux : V₂ → G₁.ConnectedComponent ⊕ {v : V₂ // v ∉ Set.range ι} := fun v =>
    if h : ∃ x : V₁, ι x = v then Sum.inl (G₁.connectedComponentMk (Classical.choose h))
    else Sum.inr ⟨v, h⟩
  let toFun : G₂.ConnectedComponent →
      G₁.ConnectedComponent ⊕ {v : V₂ // v ∉ Set.range ι} :=
    Quot.lift toFunAux (fun u v hreach => by
      dsimp only [toFunAux]
      by_cases hu : ∃ x : V₁, ι x = u
      · have hv : ∃ x : V₁, ι x = v := by
          by_contra hv'
          have hvu : v = u := hisol v u hv' hreach.symm
          exact hv' (hvu ▸ hu)
        rw [dif_pos hu, dif_pos hv]
        congr 1
        apply SimpleGraph.ConnectedComponent.sound
        rw [← hreach_img]
        rwa [Classical.choose_spec hu, Classical.choose_spec hv]
      · have huv : u = v := hisol u v hu hreach
        subst huv
        rfl)
  let invFun : G₁.ConnectedComponent ⊕ {v : V₂ // v ∉ Set.range ι} →
      G₂.ConnectedComponent := fun s =>
    match s with
    | Sum.inl C => Quot.lift (fun x => G₂.connectedComponentMk (ι x))
        (fun x y h => SimpleGraph.ConnectedComponent.sound ((hreach_img x y).mpr h)) C
    | Sum.inr v => G₂.connectedComponentMk v.1
  have e : G₂.ConnectedComponent ≃
      G₁.ConnectedComponent ⊕ {v : V₂ // v ∉ Set.range ι} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun C => Quot.inductionOn C fun v => by
        change invFun (toFunAux v) = G₂.connectedComponentMk v
        dsimp only [toFunAux]
        by_cases hv : ∃ x : V₁, ι x = v
        · rw [dif_pos hv]
          change G₂.connectedComponentMk (ι (Classical.choose hv)) = G₂.connectedComponentMk v
          rw [Classical.choose_spec hv]
        · rw [dif_neg hv]
      right_inv := fun s => by
        rcases s with C | ⟨v, hv⟩
        · refine Quot.inductionOn C fun x => ?_
          change toFunAux (ι x) = Sum.inl (G₁.connectedComponentMk x)
          dsimp only [toFunAux]
          have hx : ∃ y : V₁, ι y = ι x := ⟨x, rfl⟩
          rw [dif_pos hx]
          congr 1
          have hchoose : Classical.choose hx = x := ι.injective (Classical.choose_spec hx)
          rw [hchoose]
        · change toFunAux v = Sum.inr ⟨v, hv⟩
          dsimp only [toFunAux]
          have hv' : ¬ ∃ x : V₁, ι x = v := hv
          rw [dif_neg hv'] }
  unfold compCount
  let : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  let : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum] at hcard
  convert hcard

/-- **Wired-Quotient `compCount` Preservation**:
    if a surjection `π : V₂ → V₁` commutes with `E_in`, is injective away from a single
    wired vertex `star : V₁`, all `E_out` edges lie inside `π⁻¹(star)`, and every vertex
    in `π⁻¹(star)` is reachable from a basepoint `star₂ ∈ π⁻¹(star)` via `E_out` edges,
    then opening all `E_out` edges gives the exact same `compCount` as `ends₁`. -/
theorem compCount_wired_quotient
    (π : V₂ → V₁) (star : V₁) (star₂ : V₂)
    (hsurj : Function.Surjective π)
    (hstar : π star₂ = star)
    (hinj_away : ∀ u v : V₂, π u = π v → π u ≠ star → u = v)
    (ends₁ : E_in → V₁ × V₁) (ends₂ : E_in ⊕ E_out → V₂ × V₂)
    (hcompat : ∀ e : E_in, ends₁ e = (π (ends₂ (Sum.inl e)).1, π (ends₂ (Sum.inl e)).2))
    (hout_fiber : ∀ e : E_out,
      π (ends₂ (Sum.inr e)).1 = star ∧ π (ends₂ (Sum.inr e)).2 = star)
    (hfiber_conn : ∀ v : V₂, π v = star →
      (openGraph ends₂ (Sum.elim (fun _ => false) (fun _ => true))).Reachable v star₂)
    (ω : E_in → Bool) :
    compCount ends₂ (Sum.elim ω (fun _ => true)) = compCount ends₁ ω := by
  let G₁ := openGraph ends₁ ω
  let G₂ := openGraph ends₂ (Sum.elim ω (fun _ => true))
  have hfiber_reach : ∀ u v : V₂, π u = π v → G₂.Reachable u v := by
    intro u v hπ
    by_cases h : π u = star
    · have hle : Sum.elim (fun _ : E_in => false) (fun _ : E_out => true) ≤
          Sum.elim ω (fun _ => true) := by
        intro e; cases e with
        | inl _ => exact Bool.false_le _
        | inr _ => exact le_rfl
      have hu := openGraph_reachable_mono ends₂ hle (hfiber_conn u h)
      have hv := openGraph_reachable_mono ends₂ hle (hfiber_conn v (hπ.symm.trans h))
      exact hu.trans hv.symm
    · rw [hinj_away u v hπ h]
  have hreach_iff : ∀ u v : V₂, G₂.Reachable u v ↔ G₁.Reachable (π u) (π v) := by
    intro u v
    constructor
    · intro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        rcases hab with ⟨_, e, he_open, he_ends⟩
        have hstep : G₁.Reachable (π a) (π b) := by
          cases e with
          | inr e_out =>
            have ⟨h1, h2⟩ := hout_fiber e_out
            rcases he_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [← ha, ← hb, h1, h2]
            · rw [← ha, ← hb, h1, h2]
          | inl e_in =>
            by_cases hπ : π a = π b
            · rw [hπ]
            · refine ⟨SimpleGraph.Walk.cons ⟨hπ, e_in, he_open, ?_⟩ SimpleGraph.Walk.nil⟩
              rw [hcompat e_in]; dsimp only
              rcases he_ends with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inl ⟨by rw [ha], by rw [hb]⟩
              · exact Or.inr ⟨by rw [ha], by rw [hb]⟩
        exact hstep.trans ih
    · intro ⟨w⟩
      suffices ∀ {x y : V₁} (w : G₁.Walk x y) (u' v' : V₂),
          π u' = x → π v' = y → G₂.Reachable u' v' from this w u v rfl rfl
      intro x y w
      induction w with
      | nil => intro u' v' hu hv; exact hfiber_reach u' v' (hu.trans hv.symm)
      | @cons x y z hxy _ ih =>
        intro u' v' hu hv
        rcases hxy with ⟨_, e_in, he_open, he_ends⟩
        rw [hcompat e_in] at he_ends
        dsimp only at he_ends
        let a := (ends₂ (Sum.inl e_in)).1
        let b := (ends₂ (Sum.inl e_in)).2
        have hab : G₂.Reachable a b := by
          by_cases h : a = b
          · rw [h]
          · exact ⟨SimpleGraph.Walk.cons
              ⟨h, Sum.inl e_in, he_open, Or.inl ⟨rfl, rfl⟩⟩ SimpleGraph.Walk.nil⟩
        rcases he_ends with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact (hfiber_reach u' a (hu.trans hx.symm)).trans
            (hab.trans (ih b v' hy hv))
        · exact (hfiber_reach u' b (hu.trans hy.symm)).trans
            (hab.symm.trans (ih a v' hx hv))
  let toFun : G₂.ConnectedComponent → G₁.ConnectedComponent :=
    Quot.lift (fun v => G₁.connectedComponentMk (π v))
      (fun u v h => SimpleGraph.ConnectedComponent.sound ((hreach_iff u v).mp h))
  let invFun : G₁.ConnectedComponent → G₂.ConnectedComponent :=
    Quot.lift (fun x => G₂.connectedComponentMk (Classical.choose (hsurj x)))
      (fun x y h => SimpleGraph.ConnectedComponent.sound ((hreach_iff _ _).mpr (by
        rwa [Classical.choose_spec (hsurj x), Classical.choose_spec (hsurj y)])))
  have e : G₂.ConnectedComponent ≃ G₁.ConnectedComponent :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun C => Quot.inductionOn C fun v => by
        dsimp only [toFun, invFun]
        apply SimpleGraph.ConnectedComponent.sound
        exact hfiber_reach _ v (Classical.choose_spec (hsurj (π v)))
      right_inv := fun C => Quot.inductionOn C fun x => by
        dsimp only [toFun, invFun]
        change G₁.connectedComponentMk (π (Classical.choose (hsurj x))) = G₁.connectedComponentMk x
        rw [Classical.choose_spec (hsurj x)] }
  unfold compCount
  let : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  let : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
  convert Fintype.card_congr e

end GraphCompCountLemmas

/-! ### Part 3: Concrete `ℤ^d` Nearest-Neighbor Edges, Boxes `Λ_n`, and Slabs `S_k` -/

section ConcreteLatticeBoxes

open Classical

/-- Step one unit in the positive `i`-th coordinate direction on `ℤ^d`. -/
def stepVertex (d : ℕ) (u : LatVertex d) (i : Fin d) : LatVertex d :=
  Function.update u i (u i + 1)

/-- Canonical oriented edge `(u, u + e_i)` on `ℤ^d`. -/
def canonicalEdge (d : ℕ) (ui : LatVertex d × Fin d) : LatVertex d × LatVertex d :=
  (ui.1, stepVertex d ui.1 ui.2)

/-- Every canonical edge is undirected-injective on `LatVertex d × Fin d`. -/
lemma canonicalEdge_undirected_inj (d : ℕ) : UndirectedInj (canonicalEdge d) := by
  intro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ h
  rcases h with hEq | hSwap
  · have hu : u₁ = u₂ := congrArg Prod.fst hEq
    have hs : stepVertex d u₁ i₁ = stepVertex d u₂ i₂ := congrArg Prod.snd hEq
    subst hu
    by_cases hi : i₁ = i₂
    · subst hi; rfl
    · have hval := congrFun hs i₁
      simp [stepVertex, hi] at hval
  · have h1 : u₁ = stepVertex d u₂ i₂ := congrArg Prod.fst hSwap
    have h2 : stepVertex d u₁ i₁ = u₂ := congrArg Prod.snd hSwap
    have hv := congrFun h2 i₂
    rw [h1] at hv
    by_cases hi : i₁ = i₂
    · subst hi; simp [stepVertex] at hv; omega
    · simp [stepVertex, Ne.symm hi] at hv

/-- For any finite set `S : Finset (LatVertex d × Fin d)` of canonical edges,
    collect all endpoints into a finite vertex set `edgeVerts d S : Finset (LatVertex d)`. -/
def edgeVerts (d : ℕ) (S : Finset (LatVertex d × Fin d)) : Finset (LatVertex d) :=
  S.image Prod.fst ∪ S.image (fun ui => stepVertex d ui.1 ui.2)

/-- Endpoints map inside `edgeVerts d S` for edges `e : {ui // ui ∈ S}`. -/
def freeEdgeEnds (d : ℕ) (S : Finset (LatVertex d × Fin d)) :
    {ui // ui ∈ S} → {v // v ∈ edgeVerts d S} × {v // v ∈ edgeVerts d S} :=
  fun e =>
    (⟨e.1.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩,
     ⟨stepVertex d e.1.1 e.1.2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩)

/-- Canonical edge map from `{ui // ui ∈ S}` to `LatVertex d × LatVertex d`. -/
def freeEdgeMap (d : ℕ) (S : Finset (LatVertex d × Fin d)) :
    {ui // ui ∈ S} → LatVertex d × LatVertex d :=
  fun e => canonicalEdge d e.1

lemma freeEdgeMap_undirectedInj (d : ℕ) (S : Finset (LatVertex d × Fin d)) :
    UndirectedInj (freeEdgeMap d S) := by
  intro e₁ e₂ h
  exact Subtype.ext (canonicalEdge_undirected_inj d e₁.1 e₂.1 h)

/-- The embedded free-boundary FK probability measure on any finite edge set `S ⊆ E(ℤ^d)`. -/
noncomputable def freeEdgeFKMeasure (d : ℕ) (S : Finset (LatVertex d × Fin d))
    (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) : Measure (InfBondConfig d) :=
  embedFinDist (freeEdgeMap d S) (allClosedConfig d)
    (fkDist (freeEdgeEnds d S) p q hp0 hp1 hq0)

instance freeEdgeFKMeasure_prob (d : ℕ) (S : Finset (LatVertex d × Fin d))
    (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) :
    IsProbabilityMeasure (freeEdgeFKMeasure d S p q hp0 hp1 hq0) :=
  embedFinDist_isProbabilityMeasure _ _ _

/-- Every finite-edge-set free FK measure satisfies `CylinderFKG` for `q ≥ 1`. -/
theorem freeEdgeFKMeasure_fkg (d : ℕ) (S : Finset (LatVertex d × Fin d))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderFKG (freeEdgeFKMeasure d S p q hp0 hp1 (by linarith)) :=
  embedFinDist_fk_fkg_cylinder (freeEdgeEnds d S) (freeEdgeMap d S) (allClosedConfig d) hp0 hp1 hq

/-- Monotonicity in `p` for any finite edge set `S`. -/
theorem freeEdgeFKMeasure_mono_p (d : ℕ) (S : Finset (LatVertex d × Fin d))
    {p₁ p₂ q : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeEdgeFKMeasure d S p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith))
      (freeEdgeFKMeasure d S p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith)) :=
  embedFinDist_fk_monotone_in_p (freeEdgeEnds d S) (freeEdgeMap d S) (allClosedConfig d)
    hp₁0 hp₁2 hp₂1 hq

/-- Reindexing equivalence for `embedFinDist` under an edge-set bijection `eSplit : E₁ ≃ E₂`. -/
private lemma embedFinDist_fkDist_reindex {d : ℕ} {V E₁ E₂ : Type*}
    [Fintype V] [DecidableEq V] [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (eSplit : E₁ ≃ E₂) (ends : E₂ → V × V) (edgeMap : E₂ → LatVertex d × LatVertex d)
    (hinj : UndirectedInj edgeMap) (ξ : InfBondConfig d)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) :
    embedFinDist (edgeMap ∘ eSplit) ξ (fkDist (ends ∘ eSplit) p q hp0 hp1 hq0) =
      embedFinDist edgeMap ξ (fkDist ends p q hp0 hp1 hq0) := by
  ext s hs
  rw [embedFinDist_apply (edgeMap ∘ eSplit) ξ _ hs,
      embedFinDist_apply edgeMap ξ _ hs]
  let eqCfg : (E₁ → Bool) ≃ (E₂ → Bool) := Equiv.arrowCongr eSplit (Equiv.refl Bool)
  have hcomp_eq : ∀ ω : E₁ → Bool,
      compCount (ends ∘ eSplit) ω = compCount ends (eqCfg ω) := by
    intro ω
    have hG : openGraph (ends ∘ eSplit) ω = openGraph ends (eqCfg ω) := by
      ext u v
      simp only [openGraph, eqCfg, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      constructor
      · rintro ⟨hne, x, hx1, hx2⟩
        exact ⟨hne, eSplit x, by simpa using hx1, hx2⟩
      · rintro ⟨hne, y, hy1, hy2⟩
        exact ⟨hne, eSplit.symm y, hy1, by simpa using hy2⟩
    unfold compCount
    let : Fintype (openGraph (ends ∘ eSplit) ω).ConnectedComponent := Fintype.ofFinite _
    let : Fintype (openGraph ends (eqCfg ω)).ConnectedComponent := Fintype.ofFinite _
    convert Fintype.card_congr (Equiv.cast (congrArg SimpleGraph.ConnectedComponent hG))
  have hW_eq : ∀ ω : E₁ → Bool,
      fkWeight (ends ∘ eSplit) p q ω = fkWeight ends p q (eqCfg ω) := by
    intro ω; unfold fkWeight bondWeight; rw [hcomp_eq ω]; congr 1
    exact (Finset.prod_congr rfl fun x _ => by simp [eqCfg]).trans
      (Equiv.prod_comp eSplit (fun y => if eqCfg ω y = true then p else 1 - p))
  have hZ_eq : (∑ ω : E₁ → Bool, fkWeight (ends ∘ eSplit) p q ω) =
      ∑ ω' : E₂ → Bool, fkWeight ends p q ω' := by
    simp_rw [hW_eq]; exact Equiv.sum_comp eqCfg _
  have hcfg_eq : ∀ ω : E₁ → Bool,
      embedConfig (edgeMap ∘ eSplit) ξ ω = embedConfig edgeMap ξ (eqCfg ω) := by
    intro ω; funext u v; unfold embedConfig; dsimp only [Function.comp_apply]
    have hex_iff : (∃ x : E₁, edgeMap (eSplit x) = (u, v) ∨ edgeMap (eSplit x) = (v, u)) ↔
        (∃ y : E₂, edgeMap y = (u, v) ∨ edgeMap y = (v, u)) :=
      ⟨fun ⟨x, hx⟩ => ⟨eSplit x, hx⟩, fun ⟨y, hy⟩ => ⟨eSplit.symm y, by simpa using hy⟩⟩
    by_cases h1 : ∃ x : E₁, edgeMap (eSplit x) = (u, v) ∨ edgeMap (eSplit x) = (v, u)
    · have h2 := hex_iff.mp h1
      rw [dif_pos h1, dif_pos h2]
      have hch : eSplit (Classical.choose h1) = Classical.choose h2 := by
        apply hinj
        have hs1 := Classical.choose_spec h1
        have hs2 := Classical.choose_spec h2
        rcases hs1 with h1a | h1b <;> rcases hs2 with h2a | h2b
        · left; exact h1a.trans h2a.symm
        · right; rw [h1a, h2b]; rfl
        · right; rw [h1b, h2a]; rfl
        · left; exact h1b.trans h2b.symm
      change ω (Classical.choose h1) = ω (eSplit.symm (Classical.choose h2))
      rw [← hch, Equiv.symm_apply_apply]
    · rw [dif_neg h1,
          dif_neg (mt hex_iff.mpr h1)]
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans
    (Equiv.sum_comp eqCfg (fun ω' =>
      if embedConfig edgeMap ξ ω' ∈ s then
        ENNReal.ofReal ((fkDist ends p q hp0 hp1 hq0).p ω') else 0))
  rw [hcfg_eq ω]; dsimp only [fkDist]; rw [hW_eq ω, hZ_eq]

/-- **Universal Free-Boundary Domain Monotonicity (`E₁ ⊆ E₂ → ϕ⁰_{E₁} ≤_st ϕ⁰_{E₂}`)**:
    for ANY two finite sets of nearest-neighbor edges `S₁ ⊆ S₂` on `ℤ^d` and `q ≥ 1`,
    the embedded free FK measure on `S₂` stochastically dominates that on `S₁` on all
    increasing cylinder events! -/
theorem freeEdgeFKMeasure_mono_edgeSet (d : ℕ) {S₁ S₂ : Finset (LatVertex d × Fin d)}
    (hsub : S₁ ⊆ S₂) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeEdgeFKMeasure d S₁ p q hp0 hp1 (by linarith))
      (freeEdgeFKMeasure d S₂ p q hp0 hp1 (by linarith)) := by
  have hq0 : 0 < q := by linarith
  let eSplit : ↥S₁ ⊕ ↥(S₂ \ S₁) ≃ ↥S₂ :=
    { toFun := fun x => match x with
        | Sum.inl e => ⟨e.1, hsub e.2⟩
        | Sum.inr e => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩
      invFun := fun e =>
        if h : e.1 ∈ S₁ then Sum.inl ⟨e.1, h⟩
        else Sum.inr ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun x => by
        cases x with
        | inl e => simp [e.2]
        | inr e => simp [(Finset.mem_sdiff.mp e.2).2]
      right_inv := fun e => by
        by_cases h : e.1 ∈ S₁ <;> simp [h] }
  let ends₂ := freeEdgeEnds d S₂ ∘ eSplit
  let edgeMap₂ := freeEdgeMap d S₂ ∘ eSplit
  have hVsub : edgeVerts d S₁ ⊆ edgeVerts d S₂ := by
    intro v hv
    unfold edgeVerts at hv ⊢
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.image_subset_image hsub h1)
    · exact Finset.mem_union_right _ (Finset.image_subset_image hsub h2)
  let ιV : ↥(edgeVerts d S₁) ↪ ↥(edgeVerts d S₂) :=
    ⟨fun v => ⟨v.1, hVsub v.2⟩, fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hembed_eq :
      embedFinDist edgeMap₂ (allClosedConfig d) (fkDist ends₂ p q hp0 hp1 hq0) =
        freeEdgeFKMeasure d S₂ p q hp0 hp1 hq0 :=
    embedFinDist_fkDist_reindex eSplit (freeEdgeEnds d S₂) (freeEdgeMap d S₂)
      (freeEdgeMap_undirectedInj d S₂) (allClosedConfig d) hp0 hp1 hq0
  rw [← hembed_eq]
  have hcomp_shift : ∀ ω : ↥S₁ → Bool,
      compCount ends₂ (Sum.elim ω (fun _ => false)) + 0 =
        compCount (freeEdgeEnds d S₁) ω +
          Fintype.card {v : ↥(edgeVerts d S₂) // v ∉ Set.range ιV} := by
    intro ω; rw [add_zero]
    exact compCount_free_inclusion ιV (freeEdgeEnds d S₁) ends₂ (fun _ => rfl) ω
  have hdom_bdry : StochDom
      (marginalIn (fkDist ends₂ p q hp0 hp1 hq0))
      (fkBdryCondDist ends₂ p q hp0 hp1 hq0 (fun _ => false)) :=
    (fk_dlr_marginal_sandwiched ends₂ hp0 hp1 hq
      (marginalOut (fkDist ends₂ p q hp0 hp1 hq0))
      (marginalIn (fkDist ends₂ p q hp0 hp1 hq0))
      (fkDist_marginal_eq_mixture ends₂ hp0 hp1 hq0)).1
  have hdom_in : StochDom
      (marginalIn (fkDist ends₂ p q hp0 hp1 hq0))
      (fkDist (freeEdgeEnds d S₁) p q hp0 hp1 hq0) := by
    intro f hf
    rw [← fkBdryCondDist_expect_eq_fkDist_expect_of_compCount_shift
      (freeEdgeEnds d S₁) ends₂ hp0 hp1 hq0 (fun _ => false) 0 _ hcomp_shift f]
    exact hdom_bdry f hf
  refine embedFinDist_free_marginal_dom (freeEdgeMap d S₁) edgeMap₂ (fun _ => rfl) ?_ _ _ hdom_in
  intro x₁ x₂ h
  exact eSplit.injective (freeEdgeMap_undirectedInj d S₂ _ _ h)

/-! #### Explicit Boxes `Λ_n = [-n, n]^d` and Slabs `S_{k, n} = [-n, n]^2 × {0,…,k-1}^{d-2}` -/

/-- Finite set of vertices in the box `Λ_n = [-n, n]^d`. -/
def boxVertFinset (d n : ℕ) : Finset (LatVertex d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ))

lemma mem_boxVertFinset_iff {d n : ℕ} {v : LatVertex d} :
    v ∈ boxVertFinset d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ v i ∧ v i ≤ (n : ℤ) := by
  simp [boxVertFinset]

lemma boxVertFinset_mono {d n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    boxVertFinset d n₁ ⊆ boxVertFinset d n₂ := by
  intro v hv
  rw [mem_boxVertFinset_iff] at hv ⊢
  intro i
  have hle : (n₁ : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast h
  exact ⟨by linarith [(hv i).1], by linarith [(hv i).2]⟩

/-- Finite set of canonical nearest-neighbor edges with BOTH endpoints in `Λ_n = [-n, n]^d`. -/
def boxEdgeFinset (d n : ℕ) : Finset (LatVertex d × Fin d) :=
  (boxVertFinset d n ×ˢ Finset.univ).filter fun ui => ui.1 ui.2 < (n : ℤ)

lemma mem_boxEdgeFinset_iff {d n : ℕ} {ui : LatVertex d × Fin d} :
    ui ∈ boxEdgeFinset d n ↔
      (∀ j : Fin d, -(n : ℤ) ≤ ui.1 j ∧ ui.1 j ≤ (n : ℤ)) ∧ ui.1 ui.2 < (n : ℤ) := by
  simp [boxEdgeFinset, mem_boxVertFinset_iff]

lemma boxEdgeFinset_mono {d n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    boxEdgeFinset d n₁ ⊆ boxEdgeFinset d n₂ := by
  intro ui hui
  rw [mem_boxEdgeFinset_iff] at hui ⊢
  have hle : (n₁ : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast h
  exact ⟨fun j => ⟨by linarith [(hui.1 j).1], by linarith [(hui.1 j).2]⟩,
         lt_of_lt_of_le hui.2 hle⟩

/-- Finite set of vertices in the truncated slab `S_{k, n} = [-n, n]^2 × {0,…,k-1}^{d-2}`. -/
def slabBoxVertFinset (d k n : ℕ) : Finset (LatVertex d) :=
  Fintype.piFinset (fun i : Fin d =>
    if i.val < 2 then Finset.Icc (-(n : ℤ)) (n : ℤ) else Finset.Ico 0 (k : ℤ))

lemma mem_slabBoxVertFinset_iff {d k n : ℕ} {v : LatVertex d} :
    v ∈ slabBoxVertFinset d k n ↔
      ∀ i : Fin d, if i.val < 2 then -(n : ℤ) ≤ v i ∧ v i ≤ (n : ℤ)
                   else 0 ≤ v i ∧ v i < (k : ℤ) := by
  rw [slabBoxVertFinset, Fintype.mem_piFinset]
  constructor <;> intro h i <;> have hi := h i <;> split_ifs at hi ⊢ <;>
    simpa [Finset.mem_Icc, Finset.mem_Ico] using hi

/-- Finite set of canonical nearest-neighbor edges with BOTH endpoints in `S_{k, n}`. -/
def slabBoxEdgeFinset (d k n : ℕ) : Finset (LatVertex d × Fin d) :=
  (slabBoxVertFinset d k n ×ˢ Finset.univ).filter fun ui =>
    stepVertex d ui.1 ui.2 ∈ slabBoxVertFinset d k n

lemma slabBoxEdgeFinset_mono_n {d k n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    slabBoxEdgeFinset d k n₁ ⊆ slabBoxEdgeFinset d k n₂ := by
  have hV : slabBoxVertFinset d k n₁ ⊆ slabBoxVertFinset d k n₂ := by
    intro v hv
    rw [mem_slabBoxVertFinset_iff] at hv ⊢
    intro i
    have hi := hv i
    have hle : (n₁ : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast h
    split_ifs at hi ⊢
    · exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · exact hi
  intro ui hui
  simp only [slabBoxEdgeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hui ⊢
  exact ⟨hV hui.1, hV hui.2⟩

lemma slabBoxEdgeFinset_mono_k {d k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) :
    slabBoxEdgeFinset d k₁ n ⊆ slabBoxEdgeFinset d k₂ n := by
  have hV : slabBoxVertFinset d k₁ n ⊆ slabBoxVertFinset d k₂ n := by
    intro v hv
    rw [mem_slabBoxVertFinset_iff] at hv ⊢
    intro i
    have hi := hv i
    have hle : (k₁ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast h
    split_ifs at hi ⊢
    · exact hi
    · exact ⟨hi.1, lt_of_lt_of_le hi.2 hle⟩
  intro ui hui
  simp only [slabBoxEdgeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true] at hui ⊢
  exact ⟨hV hui.1, hV hui.2⟩

lemma slabBoxEdgeFinset_subset_boxEdgeFinset (d k n : ℕ) :
    slabBoxEdgeFinset d k n ⊆ boxEdgeFinset d (max n k) := by
  intro ui hui
  simp only [slabBoxEdgeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true, mem_slabBoxVertFinset_iff] at hui
  rw [mem_boxEdgeFinset_iff]
  have hn : (n : ℤ) ≤ ((max n k : ℕ) : ℤ) := by exact_mod_cast le_max_left n k
  have hk : (k : ℤ) ≤ ((max n k : ℕ) : ℤ) := by exact_mod_cast le_max_right n k
  refine ⟨fun j => ?_, ?_⟩
  · have hj := hui.1 j
    split_ifs at hj
    · exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  · have hstep := hui.2 ui.2
    simp only [stepVertex, Function.update_self] at hstep
    split_ifs at hstep
    · linarith [hstep.2]
    · linarith [hstep.2]

/-! #### Canonical Infinite-Volume Free Bulk & Free Slab FK Measures (`ϕ⁰_{ℤ^d}`, `ϕ⁰_{S_k}`) -/

/-- Canonical infinite-volume **free-boundary bulk FK measure** `ϕ⁰_{ℤ^d, p, q}`:
    unique subsequence-free weak limit of `freeEdgeFKMeasure d (boxEdgeFinset d n) p q`. -/
lemma exists_freeFKMeasure (d : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ∃ μ : Measure (InfBondConfig d), IsProbabilityMeasure μ ∧
      ∀ s : Set (InfBondConfig d), IsCylinder s →
        Tendsto (fun n => freeEdgeFKMeasure d (boxEdgeFinset d n) p q hp0 hp1 (by linarith) s)
          atTop (nhds (μ s)) := by
  rcases exists_unique_monotone_cylinder_limit
    (fun n => freeEdgeFKMeasure d (boxEdgeFinset d n) p q hp0 hp1 (by linarith))
    (fun n => freeEdgeFKMeasure_mono_edgeSet d (boxEdgeFinset_mono (Nat.le_succ n)) hp0 hp1 hq)
    with ⟨μ, hprob, htend, _, _⟩
  exact ⟨μ, hprob, htend⟩

noncomputable def freeFKMeasure (d : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Measure (InfBondConfig d) :=
  Classical.choose (exists_freeFKMeasure d hp0 hp1 hq)

instance freeFKMeasure_prob (d : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    IsProbabilityMeasure (freeFKMeasure d hp0 hp1 hq) :=
  (Classical.choose_spec (exists_freeFKMeasure d hp0 hp1 hq)).1

lemma freeFKMeasure_tendsto (d : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    Tendsto (fun n => freeEdgeFKMeasure d (boxEdgeFinset d n) p q hp0 hp1 (by linarith) s)
      atTop (nhds (freeFKMeasure d hp0 hp1 hq s)) :=
  (Classical.choose_spec (exists_freeFKMeasure d hp0 hp1 hq)).2 s hs

/-- **Infinite-Volume FKG for `ϕ⁰_{ℤ^d, p, q}`**. -/
theorem freeFKMeasure_fkg (d : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderFKG (freeFKMeasure d hp0 hp1 hq) :=
  weak_limit_preserves_fkg_cylinder
    (fun s hs => freeFKMeasure_tendsto d hp0 hp1 hq hs)
    (fun n => freeEdgeFKMeasure_fkg d (boxEdgeFinset d n) hp0 hp1 hq)

/-- **Monotonicity in `p` for `ϕ⁰_{ℤ^d, p, q}`**. -/
theorem freeFKMeasure_mono_p (d : ℕ) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeFKMeasure d hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) hq)
      (freeFKMeasure d (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 hq) :=
  weak_limit_preserves_cylinder_dom
    (fun n => freeEdgeFKMeasure_mono_p d (boxEdgeFinset d n) hp₁0 hp₁2 hp₂1 hq)
    (fun s hs => freeFKMeasure_tendsto d hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) hq hs)
    (fun s hs => freeFKMeasure_tendsto d (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 hq hs)

/-- Canonical infinite-volume **free-boundary slab FK measure** `ϕ⁰_{S_k, p, q}`:
    unique subsequence-free weak limit of `freeEdgeFKMeasure d (slabBoxEdgeFinset d k n) p q`. -/
lemma exists_freeSlabFKMeasure (d k : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ∃ μ : Measure (InfBondConfig d), IsProbabilityMeasure μ ∧
      ∀ s : Set (InfBondConfig d), IsCylinder s →
        Tendsto (fun n => freeEdgeFKMeasure d (slabBoxEdgeFinset d k n) p q hp0 hp1 (by linarith) s)
          atTop (nhds (μ s)) := by
  rcases exists_unique_monotone_cylinder_limit
    (fun n => freeEdgeFKMeasure d (slabBoxEdgeFinset d k n) p q hp0 hp1 (by linarith))
    (fun n => freeEdgeFKMeasure_mono_edgeSet d (slabBoxEdgeFinset_mono_n (Nat.le_succ n)) hp0 hp1 hq)
    with ⟨μ, hprob, htend, _, _⟩
  exact ⟨μ, hprob, htend⟩

noncomputable def freeSlabFKMeasure (d k : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Measure (InfBondConfig d) :=
  Classical.choose (exists_freeSlabFKMeasure d k hp0 hp1 hq)

instance freeSlabFKMeasure_prob (d k : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    IsProbabilityMeasure (freeSlabFKMeasure d k hp0 hp1 hq) :=
  (Classical.choose_spec (exists_freeSlabFKMeasure d k hp0 hp1 hq)).1

lemma freeSlabFKMeasure_tendsto (d k : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    Tendsto (fun n => freeEdgeFKMeasure d (slabBoxEdgeFinset d k n) p q hp0 hp1 (by linarith) s)
      atTop (nhds (freeSlabFKMeasure d k hp0 hp1 hq s)) :=
  (Classical.choose_spec (exists_freeSlabFKMeasure d k hp0 hp1 hq)).2 s hs

/-- **Infinite-Volume FKG for `ϕ⁰_{S_k, p, q}`**. -/
theorem freeSlabFKMeasure_fkg (d k : ℕ) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderFKG (freeSlabFKMeasure d k hp0 hp1 hq) :=
  weak_limit_preserves_fkg_cylinder
    (fun s hs => freeSlabFKMeasure_tendsto d k hp0 hp1 hq hs)
    (fun n => freeEdgeFKMeasure_fkg d (slabBoxEdgeFinset d k n) hp0 hp1 hq)

/-- **Monotonicity in `p` for `ϕ⁰_{S_k, p, q}`**. -/
theorem freeSlabFKMeasure_mono_p (d k : ℕ) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeSlabFKMeasure d k hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) hq)
      (freeSlabFKMeasure d k (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 hq) :=
  weak_limit_preserves_cylinder_dom
    (fun n => freeEdgeFKMeasure_mono_p d (slabBoxEdgeFinset d k n) hp₁0 hp₁2 hp₂1 hq)
    (fun s hs => freeSlabFKMeasure_tendsto d k hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) hq hs)
    (fun s hs => freeSlabFKMeasure_tendsto d k (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 hq hs)

/-- **Monotonicity in slab thickness `k` for `ϕ⁰_{S_k, p, q}`**. -/
theorem freeSlabFKMeasure_mono_k (d : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeSlabFKMeasure d k₁ hp0 hp1 hq)
      (freeSlabFKMeasure d k₂ hp0 hp1 hq) :=
  weak_limit_preserves_cylinder_dom
    (fun n => freeEdgeFKMeasure_mono_edgeSet d (slabBoxEdgeFinset_mono_k hk) hp0 hp1 hq)
    (fun s hs => freeSlabFKMeasure_tendsto d k₁ hp0 hp1 hq hs)
    (fun s hs => freeSlabFKMeasure_tendsto d k₂ hp0 hp1 hq hs)

/-- **Slab-to-Bulk Domain Monotonicity (`ϕ⁰_{S_k, p, q} ≤_st ϕ⁰_{ℤ^d, p, q}`)**. -/
theorem freeSlabFKMeasure_le_freeFKMeasure (d k : ℕ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeSlabFKMeasure d k hp0 hp1 hq)
      (freeFKMeasure d hp0 hp1 hq) := by
  have hsub_tendsto : ∀ s : Set (InfBondConfig d), IsCylinder s →
      Tendsto (fun n => freeEdgeFKMeasure d (boxEdgeFinset d (max n k)) p q hp0 hp1 (by linarith) s)
        atTop (nhds (freeFKMeasure d hp0 hp1 hq s)) := by
    intro s hs
    exact (freeFKMeasure_tendsto d hp0 hp1 hq hs).comp
      (tendsto_atTop_mono (fun n => le_max_left n k) tendsto_id)
  exact weak_limit_preserves_cylinder_dom
    (fun n => freeEdgeFKMeasure_mono_edgeSet d (slabBoxEdgeFinset_subset_boxEdgeFinset d k n) hp0 hp1 hq)
    (fun s hs => freeSlabFKMeasure_tendsto d k hp0 hp1 hq hs)
    hsub_tendsto

/-! #### Explicit Wired-Boundary Box Exhaustion (`ϕ¹_{Λ_n, p, q}` → `ϕ¹_{ℤ^d, p, q}`) -/

/-- Strict interior predicate on `Λ_n`: `∀ i, -n < v i < n`. -/
def isBoxInterior (d n : ℕ) (v : LatVertex d) : Prop :=
  ∀ i : Fin d, -(n : ℤ) < v i ∧ v i < (n : ℤ)

/-- Finite set of strict interior vertices of `Λ_n`. -/
noncomputable def boxInteriorFinset (d n : ℕ) : Finset (LatVertex d) :=
  (boxVertFinset d n).filter (isBoxInterior d n)

lemma mem_boxInteriorFinset_iff {d n : ℕ} {v : LatVertex d} :
    v ∈ boxInteriorFinset d n ↔ v ∈ boxVertFinset d n ∧ isBoxInterior d n v := by
  simp [boxInteriorFinset]

/-- Wired vertex set of `Λ_n`: `none` represents the collapsed boundary `∂Λ_n`,
    while `some v` represents a strict interior vertex of `Λ_n`. -/
abbrev WiredBoxVert (d n : ℕ) := Option ↥(boxInteriorFinset d n)

/-- Collapse map from `LatVertex d` to `WiredBoxVert d n`. -/
noncomputable def wiredCollapse (d n : ℕ) (v : LatVertex d) : WiredBoxVert d n :=
  if h : v ∈ boxInteriorFinset d n then some ⟨v, h⟩ else none

/-- Wired endpoints of an edge in `boxEdgeFinset d n`. -/
noncomputable def wiredBoxEdgeEnds (d n : ℕ) :
    ↥(boxEdgeFinset d n) → WiredBoxVert d n × WiredBoxVert d n :=
  fun e => (wiredCollapse d n e.1.1, wiredCollapse d n (stepVertex d e.1.1 e.1.2))

/-- Embedded wired-boundary FK measure on `Λ_n = [-n, n]^d`. -/
noncomputable def wiredBoxFKMeasure (d n : ℕ) (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) :
    Measure (InfBondConfig d) :=
  embedFinDist (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d)
    (fkDist (wiredBoxEdgeEnds d n) p q hp0 hp1 hq0)

instance wiredBoxFKMeasure_prob (d n : ℕ) (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) :
    IsProbabilityMeasure (wiredBoxFKMeasure d n p q hp0 hp1 hq0) :=
  embedFinDist_isProbabilityMeasure _ _ _

/-- **Wired-Boundary Antitone Domain Monotonicity (`ϕ¹_{Λ_{n+1}} ≤_st ϕ¹_{Λ_n}`)**:
    for `d ≥ 1` and `q ≥ 1`, expanding the wired box strictly decreases the measure
    on all increasing cylinder events. -/
theorem wiredBoxFKMeasure_anti_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (wiredBoxFKMeasure d (n + 1) p q hp0 hp1 (by linarith))
      (wiredBoxFKMeasure d n p q hp0 hp1 (by linarith)) := by
  have hq0 : 0 < q := by linarith
  have hsub : boxEdgeFinset d n ⊆ boxEdgeFinset d (n + 1) := boxEdgeFinset_mono (Nat.le_succ n)
  let eSplit : ↥(boxEdgeFinset d n) ⊕ ↥(boxEdgeFinset d (n + 1) \ boxEdgeFinset d n) ≃
      ↥(boxEdgeFinset d (n + 1)) :=
    { toFun := fun x => match x with
        | Sum.inl e => ⟨e.1, hsub e.2⟩
        | Sum.inr e => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩
      invFun := fun e =>
        if h : e.1 ∈ boxEdgeFinset d n then Sum.inl ⟨e.1, h⟩
        else Sum.inr ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun x => by
        cases x with
        | inl e => simp [e.2]
        | inr e => simp [(Finset.mem_sdiff.mp e.2).2]
      right_inv := fun e => by by_cases h : e.1 ∈ boxEdgeFinset d n <;> simp [h] }
  let ends₂ := wiredBoxEdgeEnds d (n + 1) ∘ eSplit
  let edgeMap₂ := freeEdgeMap d (boxEdgeFinset d (n + 1)) ∘ eSplit
  let π : WiredBoxVert d (n + 1) → WiredBoxVert d n := fun w =>
    match w with
    | none => none
    | some v => wiredCollapse d n v.1
  have hπ_collapse : ∀ v : LatVertex d,
      π (wiredCollapse d (n + 1) v) = wiredCollapse d n v := by
    intro v
    unfold wiredCollapse
    by_cases h1 : v ∈ boxInteriorFinset d (n + 1)
    · rw [dif_pos h1]; rfl
    · rw [dif_neg h1]
      dsimp only [π]
      have h0 : v ∉ boxInteriorFinset d n := by
        intro hv0
        rw [mem_boxInteriorFinset_iff] at hv0
        apply h1; rw [mem_boxInteriorFinset_iff]
        refine ⟨boxVertFinset_mono (Nat.le_succ n) hv0.1, fun i => ?_⟩
        have hi := hv0.2 i; push_cast
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      rw [dif_neg h0]
  have hsurj : Function.Surjective π := by
    intro w
    cases w with
    | none => exact ⟨none, rfl⟩
    | some v =>
      have hv0 := mem_boxInteriorFinset_iff.mp v.2
      have hv1 : v.1 ∈ boxInteriorFinset d (n + 1) := by
        rw [mem_boxInteriorFinset_iff]
        refine ⟨boxVertFinset_mono (Nat.le_succ n) hv0.1, fun i => ?_⟩
        have hi := hv0.2 i; push_cast
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      refine ⟨some ⟨v.1, hv1⟩, ?_⟩
      dsimp only [π, wiredCollapse]
      rw [dif_pos v.2]
  have hinj_away : ∀ u v : WiredBoxVert d (n + 1), π u = π v → π u ≠ none → u = v := by
    intro u v hπ hne
    cases u with
    | none => exact absurd rfl hne
    | some a =>
      cases v with
      | none => exact absurd hπ hne
      | some b =>
        dsimp only [π, wiredCollapse] at hπ hne
        by_cases ha : a.1 ∈ boxInteriorFinset d n
        · rw [dif_pos ha] at hπ
          by_cases hb : b.1 ∈ boxInteriorFinset d n
          · rw [dif_pos hb] at hπ
            congr 1; exact Subtype.ext (by simpa using congrArg Subtype.val (Option.some.inj hπ))
          · rw [dif_neg hb] at hπ
            exact absurd hπ (Option.some_ne_none _)
        · rw [dif_neg ha] at hne
          exact absurd rfl hne
  have hout_fiber : ∀ e : ↥(boxEdgeFinset d (n + 1) \ boxEdgeFinset d n),
      π (ends₂ (Sum.inr e)).1 = none ∧ π (ends₂ (Sum.inr e)).2 = none := by
    intro ⟨ui, hui⟩
    have hui_not_n := (Finset.mem_sdiff.mp hui).2
    change π (wiredCollapse d (n + 1) ui.1) = none ∧
      π (wiredCollapse d (n + 1) (stepVertex d ui.1 ui.2)) = none
    rw [hπ_collapse, hπ_collapse]
    constructor
    · unfold wiredCollapse
      rw [dif_neg]
      intro hmem
      have ⟨hv, hint⟩ := mem_boxInteriorFinset_iff.mp hmem
      apply hui_not_n; rw [mem_boxEdgeFinset_iff]
      exact ⟨mem_boxVertFinset_iff.mp hv, (hint ui.2).2⟩
    · unfold wiredCollapse
      rw [dif_neg]
      intro hmem
      have ⟨hv, hint⟩ := mem_boxInteriorFinset_iff.mp hmem
      apply hui_not_n; rw [mem_boxEdgeFinset_iff]
      have hv_bounds := mem_boxVertFinset_iff.mp hv
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = ui.2
        · subst hj
          have hs := hint ui.2
          simp only [stepVertex, Function.update_self] at hs
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · simpa [stepVertex, hj] using hv_bounds j
      · have hs := hint ui.2
        simp only [stepVertex, Function.update_self] at hs
        linarith [hs.2]
  have hfiber_conn : ∀ v : WiredBoxVert d (n + 1), π v = none →
      (openGraph ends₂ (Sum.elim (fun _ => false) (fun _ => true))).Reachable v none := by
    intro v hv
    cases v with
    | none => exact SimpleGraph.Reachable.refl _
    | some w =>
      have hw_int := (mem_boxInteriorFinset_iff.mp w.2).2
      have hw_box : ∀ j : Fin d, -(n : ℤ) ≤ w.1 j ∧ w.1 j ≤ (n : ℤ) := by
        intro j; have hj := hw_int j; push_cast at hj; omega
      have hw_bdry : ¬ isBoxInterior d n w.1 := by
        intro hint
        dsimp only [π, wiredCollapse] at hv
        have hmem : w.1 ∈ boxInteriorFinset d n :=
          mem_boxInteriorFinset_iff.mpr ⟨mem_boxVertFinset_iff.mpr hw_box, hint⟩
        rw [dif_pos hmem] at hv
        exact Option.some_ne_none _ hv
      unfold isBoxInterior at hw_bdry
      push Not at hw_bdry
      rcases hw_bdry with ⟨i, hi⟩
      have hcases : w.1 i = -(n : ℤ) ∨ w.1 i = (n : ℤ) := by
        have hb := hw_box i
        by_cases hlt : -(n : ℤ) < w.1 i
        · right; have := hi hlt; omega
        · left; omega
      rcases hcases with hneg | hpos
      · let u : LatVertex d := Function.update w.1 i (w.1 i - 1)
        have hu_step : stepVertex d u i = w.1 := by
          funext j; by_cases hj : j = i
          · subst hj; simp [stepVertex, u]
          · simp [stepVertex, u, hj]
        have hu_in : (u, i) ∈ boxEdgeFinset d (n + 1) := by
          rw [mem_boxEdgeFinset_iff]
          refine ⟨fun j => ?_, ?_⟩
          · by_cases hj : j = i
            · subst hj; simp only [u, Function.update_self, hneg]; push_cast; omega
            · have hb := hw_box j; simp only [u, Function.update_of_ne hj]; push_cast; omega
          · simp only [u, Function.update_self, hneg]; push_cast; omega
        have hu_not_n : (u, i) ∉ boxEdgeFinset d n := by
          rw [mem_boxEdgeFinset_iff]
          intro ⟨hb, _⟩; have hbi := hb i
          simp only [u, Function.update_self, hneg] at hbi; omega
        have hu_coll : wiredCollapse d (n + 1) u = none := by
          unfold wiredCollapse; rw [dif_neg]
          intro hmem; have hi' := ((mem_boxInteriorFinset_iff.mp hmem).2 i).1
          simp only [u, Function.update_self, hneg] at hi'; push_cast at hi'; omega
        have hw_coll : wiredCollapse d (n + 1) w.1 = some w := by
          unfold wiredCollapse; rw [dif_pos w.2]
        let e_out : ↥(boxEdgeFinset d (n + 1) \ boxEdgeFinset d n) :=
          ⟨(u, i), Finset.mem_sdiff.mpr ⟨hu_in, hu_not_n⟩⟩
        refine ⟨SimpleGraph.Walk.cons ⟨Option.some_ne_none _, Sum.inr e_out, rfl, ?_⟩ SimpleGraph.Walk.nil⟩
        right
        change wiredCollapse d (n + 1) u = none ∧ wiredCollapse d (n + 1) (stepVertex d u i) = some w
        rw [hu_step]; exact ⟨hu_coll, hw_coll⟩
      · have hw_in : (w.1, i) ∈ boxEdgeFinset d (n + 1) := by
          rw [mem_boxEdgeFinset_iff]; dsimp only
          refine ⟨fun j => ?_, ?_⟩
          · have hb := hw_box j; push_cast; omega
          · rw [hpos]; push_cast; omega
        have hw_not_n : (w.1, i) ∉ boxEdgeFinset d n := by
          rw [mem_boxEdgeFinset_iff]; dsimp only
          intro ⟨_, hlt⟩; omega
        have hstep_coll : wiredCollapse d (n + 1) (stepVertex d w.1 i) = none := by
          unfold wiredCollapse; rw [dif_neg]
          intro hmem; have hi' := ((mem_boxInteriorFinset_iff.mp hmem).2 i).2
          simp only [stepVertex, Function.update_self, hpos] at hi'; push_cast at hi'; omega
        have hw_coll : wiredCollapse d (n + 1) w.1 = some w := by
          unfold wiredCollapse; rw [dif_pos w.2]
        let e_out : ↥(boxEdgeFinset d (n + 1) \ boxEdgeFinset d n) :=
          ⟨(w.1, i), Finset.mem_sdiff.mpr ⟨hw_in, hw_not_n⟩⟩
        refine ⟨SimpleGraph.Walk.cons ⟨Option.some_ne_none _, Sum.inr e_out, rfl, ?_⟩ SimpleGraph.Walk.nil⟩
        left
        change wiredCollapse d (n + 1) w.1 = some w ∧ wiredCollapse d (n + 1) (stepVertex d w.1 i) = none
        exact ⟨hw_coll, hstep_coll⟩
  have hembed_eq :
      embedFinDist edgeMap₂ (allOpenConfig d) (fkDist ends₂ p q hp0 hp1 hq0) =
        wiredBoxFKMeasure d (n + 1) p q hp0 hp1 hq0 :=
    embedFinDist_fkDist_reindex eSplit (wiredBoxEdgeEnds d (n + 1))
      (freeEdgeMap d (boxEdgeFinset d (n + 1)))
      (freeEdgeMap_undirectedInj d (boxEdgeFinset d (n + 1))) (allOpenConfig d) hp0 hp1 hq0
  rw [← hembed_eq]
  have hcomp_eq_wired : ∀ ω : ↥(boxEdgeFinset d n) → Bool,
      compCount ends₂ (Sum.elim ω (fun _ => true)) + 0 =
        compCount (wiredBoxEdgeEnds d n) ω + 0 := by
    intro ω; rw [add_zero, add_zero]
    exact compCount_wired_quotient π none none hsurj rfl hinj_away
      (wiredBoxEdgeEnds d n) ends₂
      (fun e => by
        dsimp only [wiredBoxEdgeEnds, ends₂, eSplit, Function.comp_apply, Equiv.coe_fn_mk]
        exact Prod.ext (hπ_collapse _).symm (hπ_collapse _).symm)
      hout_fiber hfiber_conn ω
  have hdom_bdry : StochDom
      (fkBdryCondDist ends₂ p q hp0 hp1 hq0 (fun _ => true))
      (marginalIn (fkDist ends₂ p q hp0 hp1 hq0)) :=
    (fk_dlr_marginal_sandwiched ends₂ hp0 hp1 hq
      (marginalOut (fkDist ends₂ p q hp0 hp1 hq0))
      (marginalIn (fkDist ends₂ p q hp0 hp1 hq0))
      (fkDist_marginal_eq_mixture ends₂ hp0 hp1 hq0)).2
  have hdom_in : StochDom
      (fkDist (wiredBoxEdgeEnds d n) p q hp0 hp1 hq0)
      (marginalIn (fkDist ends₂ p q hp0 hp1 hq0)) := by
    intro f hf
    rw [← fkBdryCondDist_expect_eq_fkDist_expect_of_compCount_shift
      (wiredBoxEdgeEnds d n) ends₂ hp0 hp1 hq0 (fun _ => true) 0 0 hcomp_eq_wired f]
    exact hdom_bdry f hf
  refine embedFinDist_wired_marginal_dom (freeEdgeMap d (boxEdgeFinset d n)) edgeMap₂
    (fun _ => rfl) ?_ _ _ hdom_in
  intro x₁ x₂ h
  exact eSplit.injective (freeEdgeMap_undirectedInj d (boxEdgeFinset d (n + 1)) _ _ h)

/-- **Wired Dominates Free on Every Finite Box `Λ_n` (`ϕ⁰_{Λ_n} ≤_st ϕ¹_{Λ_n}`)**. -/
theorem wiredBoxFKMeasure_dom_freeBoxFKMeasure (d n : ℕ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (freeEdgeFKMeasure d (boxEdgeFinset d n) p q hp0 hp1 (by linarith))
      (wiredBoxFKMeasure d n p q hp0 hp1 (by linarith)) := by
  have hq0 : 0 < q := by linarith
  let bdryFinset : Finset (LatVertex d) := (boxVertFinset d n).filter (fun v => ¬ isBoxInterior d n v)
  let V_aux := Option ↥(boxVertFinset d n)
  have hmem_box : ∀ e : ↥(boxEdgeFinset d n), e.1.1 ∈ boxVertFinset d n ∧
      stepVertex d e.1.1 e.1.2 ∈ boxVertFinset d n := by
    intro ⟨ui, hui⟩
    rw [mem_boxEdgeFinset_iff] at hui
    refine ⟨mem_boxVertFinset_iff.mpr hui.1, mem_boxVertFinset_iff.mpr fun j => ?_⟩
    by_cases hj : j = ui.2
    · subst hj; simp only [stepVertex, Function.update_self]; exact ⟨by linarith [(hui.1 ui.2).1], by omega⟩
    · simp only [stepVertex, Function.update_of_ne hj]; exact hui.1 j
  let ends_aux : ↥(boxEdgeFinset d n) ⊕ ↥bdryFinset → V_aux × V_aux := fun x =>
    match x with
    | Sum.inl e => (some ⟨e.1.1, (hmem_box e).1⟩, some ⟨stepVertex d e.1.1 e.1.2, (hmem_box e).2⟩)
    | Sum.inr v => (some ⟨v.1, (Finset.mem_filter.mp v.2).1⟩, none)
  have hVsub : edgeVerts d (boxEdgeFinset d n) ⊆ boxVertFinset d n := by
    intro v hv; unfold edgeVerts at hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨ui, hui, rfl⟩; exact (hmem_box ⟨ui, hui⟩).1
    · rcases Finset.mem_image.mp h2 with ⟨ui, hui, rfl⟩; exact (hmem_box ⟨ui, hui⟩).2
  let ιV : ↥(edgeVerts d (boxEdgeFinset d n)) ↪ V_aux :=
    ⟨fun v => some ⟨v.1, hVsub v.2⟩,
     fun a b h => Subtype.ext (by simpa using congrArg Subtype.val (Option.some.inj h))⟩
  have hcomp_free : ∀ ω : ↥(boxEdgeFinset d n) → Bool,
      compCount ends_aux (Sum.elim ω (fun _ => false)) + 0 =
        compCount (freeEdgeEnds d (boxEdgeFinset d n)) ω +
          Fintype.card {v : V_aux // v ∉ Set.range ιV} := by
    intro ω; rw [add_zero]
    exact compCount_free_inclusion ιV (freeEdgeEnds d (boxEdgeFinset d n)) ends_aux (fun _ => rfl) ω
  let π : V_aux → WiredBoxVert d n := fun w =>
    match w with
    | none => none
    | some v => wiredCollapse d n v.1
  have hsurj : Function.Surjective π := by
    intro w
    cases w with
    | none => exact ⟨none, rfl⟩
    | some v =>
      refine ⟨some ⟨v.1, (mem_boxInteriorFinset_iff.mp v.2).1⟩, ?_⟩
      dsimp only [π, wiredCollapse]; rw [dif_pos v.2]
  have hinj_away : ∀ u v : V_aux, π u = π v → π u ≠ none → u = v := by
    intro u v hπ hne
    cases u with
    | none => exact absurd rfl hne
    | some a =>
      cases v with
      | none => exact absurd hπ hne
      | some b =>
        dsimp only [π, wiredCollapse] at hπ hne
        by_cases ha : a.1 ∈ boxInteriorFinset d n
        · rw [dif_pos ha] at hπ
          by_cases hb : b.1 ∈ boxInteriorFinset d n
          · rw [dif_pos hb] at hπ
            congr 1; exact Subtype.ext (by simpa using congrArg Subtype.val (Option.some.inj hπ))
          · rw [dif_neg hb] at hπ
            exact absurd hπ (Option.some_ne_none _)
        · rw [dif_neg ha] at hne
          exact absurd rfl hne
  have hout_fiber : ∀ e : ↥bdryFinset,
      π (ends_aux (Sum.inr e)).1 = none ∧ π (ends_aux (Sum.inr e)).2 = none := by
    intro v
    refine ⟨?_, rfl⟩
    dsimp only [ends_aux, π, wiredCollapse]
    rw [dif_neg]
    intro hmem
    exact (Finset.mem_filter.mp v.2).2 (mem_boxInteriorFinset_iff.mp hmem).2
  have hfiber_conn : ∀ v : V_aux, π v = none →
      (openGraph ends_aux (Sum.elim (fun _ => false) (fun _ => true))).Reachable v none := by
    intro v hv
    cases v with
    | none => exact SimpleGraph.Reachable.refl _
    | some w =>
      have hw_not_int : ¬ isBoxInterior d n w.1 := by
        intro hint
        dsimp only [π, wiredCollapse] at hv
        have hmem : w.1 ∈ boxInteriorFinset d n := mem_boxInteriorFinset_iff.mpr ⟨w.2, hint⟩
        rw [dif_pos hmem] at hv
        exact Option.some_ne_none _ hv
      let e_out : ↥bdryFinset := ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw_not_int⟩⟩
      exact ⟨SimpleGraph.Walk.cons ⟨Option.some_ne_none _, Sum.inr e_out, rfl, Or.inl ⟨rfl, rfl⟩⟩
        SimpleGraph.Walk.nil⟩
  have hcomp_wired : ∀ ω : ↥(boxEdgeFinset d n) → Bool,
      compCount ends_aux (Sum.elim ω (fun _ => true)) + 0 =
        compCount (wiredBoxEdgeEnds d n) ω + 0 := by
    intro ω; rw [add_zero, add_zero]
    exact compCount_wired_quotient π none none hsurj rfl hinj_away
      (wiredBoxEdgeEnds d n) ends_aux (fun _ => rfl) hout_fiber hfiber_conn ω
  have hdom_fin : StochDom
      (fkDist (wiredBoxEdgeEnds d n) p q hp0 hp1 hq0)
      (fkDist (freeEdgeEnds d (boxEdgeFinset d n)) p q hp0 hp1 hq0) := by
    intro f hf
    rw [← fkBdryCondDist_expect_eq_fkDist_expect_of_compCount_shift
      (freeEdgeEnds d (boxEdgeFinset d n)) ends_aux hp0 hp1 hq0 (fun _ => false) 0 _ hcomp_free f,
        ← fkBdryCondDist_expect_eq_fkDist_expect_of_compCount_shift
      (wiredBoxEdgeEnds d n) ends_aux hp0 hp1 hq0 (fun _ => true) 0 0 hcomp_wired f]
    exact fk_cond_wired_dom_free ends_aux hp0 hp1 hq f hf
  intro s hs hinc
  unfold freeEdgeFKMeasure wiredBoxFKMeasure
  rw [embedFinDist_apply_eq_ofReal_expect _ (allClosedConfig d) _ hs.measurableSet,
      embedFinDist_apply_eq_ofReal_expect _ (allOpenConfig d) _ hs.measurableSet]
  apply ENNReal.ofReal_le_ofReal
  have h1 :
      (fkDist (freeEdgeEnds d (boxEdgeFinset d n)) p q hp0 hp1 hq0).expect
        (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allClosedConfig d) ω ∈ s then 1 else 0) ≤
      (fkDist (freeEdgeEnds d (boxEdgeFinset d n)) p q hp0 hp1 hq0).expect
        (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) ω ∈ s then 1 else 0) := by
    unfold FinDist.expect
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((fkDist _ _ _ _ _ _).nonneg ω)
    by_cases ha : embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allClosedConfig d) ω ∈ s
    · have hle : embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allClosedConfig d) ω ≤
          embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) ω := by
        intro u v; unfold embedConfig; split_ifs
        · exact le_rfl
        · exact Bool.false_le true
      have hb := hinc hle ha; simp [ha, hb]
    · by_cases hb : embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) ω ∈ s <;>
        simp [ha, hb]
  refine le_trans h1 (hdom_fin _ ?_)
  intro ω₁ ω₂ hle
  by_cases ha : embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) ω₁ ∈ s
  · have hb := hinc (embedConfig_mono _ _ hle) ha; simp [ha, hb]
  · by_cases hb : embedConfig (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) ω₂ ∈ s <;>
      simp [ha, hb]

/-- Canonical infinite-volume **wired-boundary bulk FK measure** `ϕ¹_{ℤ^d, p, q}`:
    unique subsequence-free weak limit of `wiredBoxFKMeasure d n p q`. -/
lemma exists_wiredFKMeasure {d : ℕ} (hd : 1 ≤ d) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ∃ μ : Measure (InfBondConfig d), IsProbabilityMeasure μ ∧
      ∀ s : Set (InfBondConfig d), IsCylinder s →
        Tendsto (fun n => wiredBoxFKMeasure d n p q hp0 hp1 (by linarith) s)
          atTop (nhds (μ s)) := by
  rcases exists_unique_antitone_cylinder_limit
    (fun n => wiredBoxFKMeasure d n p q hp0 hp1 (by linarith))
    (fun n => wiredBoxFKMeasure_anti_succ hd n hp0 hp1 hq)
    with ⟨μ, hprob, htend, _, _⟩
  exact ⟨μ, hprob, htend⟩

noncomputable def wiredFKMeasure {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) : Measure (InfBondConfig d) :=
  Classical.choose (exists_wiredFKMeasure hd hp0 hp1 hq)

instance wiredFKMeasure_prob {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    IsProbabilityMeasure (wiredFKMeasure hd hp0 hp1 hq) :=
  (Classical.choose_spec (exists_wiredFKMeasure hd hp0 hp1 hq)).1

lemma wiredFKMeasure_tendsto {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {s : Set (InfBondConfig d)} (hs : IsCylinder s) :
    Tendsto (fun n => wiredBoxFKMeasure d n p q hp0 hp1 (by linarith) s)
      atTop (nhds (wiredFKMeasure hd hp0 hp1 hq s)) :=
  (Classical.choose_spec (exists_wiredFKMeasure hd hp0 hp1 hq)).2 s hs

/-- **Infinite-Volume FKG for `ϕ¹_{ℤ^d, p, q}`**. -/
theorem wiredFKMeasure_fkg {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderFKG (wiredFKMeasure hd hp0 hp1 hq) :=
  weak_limit_preserves_fkg_cylinder
    (fun s hs => wiredFKMeasure_tendsto hd hp0 hp1 hq hs)
    (fun n => embedFinDist_fk_fkg_cylinder (wiredBoxEdgeEnds d n)
      (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) hp0 hp1 hq)

/-- **Monotonicity in `p` for `ϕ¹_{ℤ^d, p, q}`**. -/
theorem wiredFKMeasure_mono_p {d : ℕ} (hd : 1 ≤ d) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    CylinderStochDom
      (wiredFKMeasure hd hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) hq)
      (wiredFKMeasure hd (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 hq) :=
  weak_limit_preserves_cylinder_dom
    (fun n => embedFinDist_fk_monotone_in_p (wiredBoxEdgeEnds d n)
      (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d) hp₁0 hp₁2 hp₂1 hq)
    (fun s hs => wiredFKMeasure_tendsto hd hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) hq hs)
    (fun s hs => wiredFKMeasure_tendsto hd (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 hq hs)

/-- **Infinite-Volume Wired Dominates Free (`ϕ⁰_{ℤ^d, p, q} ≤_st ϕ¹_{ℤ^d, p, q}`)**. -/
theorem wiredFKMeasure_dom_freeFKMeasure {d : ℕ} (hd : 1 ≤ d) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    CylinderStochDom (freeFKMeasure d hp0 hp1 hq) (wiredFKMeasure hd hp0 hp1 hq) :=
  weak_limit_preserves_cylinder_dom
    (fun n => wiredBoxFKMeasure_dom_freeBoxFKMeasure d n hp0 hp1 hq)
    (fun s hs => freeFKMeasure_tendsto d hp0 hp1 hq hs)
    (fun s hs => wiredFKMeasure_tendsto hd hp0 hp1 hq hs)

end ConcreteLatticeBoxes

/-! ### Part 4: Concrete `CylinderFKFamily` & `PercolationModel` Instantiations -/

section ConcreteFKFamilies

open Classical

private lemma dirac_allClosed_le_prob {d : ℕ} (μ : Measure (InfBondConfig d))
    [IsProbabilityMeasure μ] :
    CylinderStochDom (Measure.dirac (allClosedConfig d)) μ := by
  intro s hs hinc
  rw [Measure.dirac_apply' _ hs.measurableSet]
  by_cases hmem : allClosedConfig d ∈ s
  · have huniv : s = Set.univ := by
      ext ω; simp only [Set.mem_univ, iff_true]
      exact hinc (fun u v => Bool.false_le (ω u v)) hmem
    rw [Set.indicator_of_mem hmem, Pi.one_apply, huniv, measure_univ]
  · rw [Set.indicator_of_notMem hmem]; exact zero_le

private lemma prob_le_dirac_allOpen {d : ℕ} (μ : Measure (InfBondConfig d))
    [IsProbabilityMeasure μ] :
    CylinderStochDom μ (Measure.dirac (allOpenConfig d)) := by
  intro s hs hinc
  rw [Measure.dirac_apply' _ hs.measurableSet]
  by_cases hmem : allOpenConfig d ∈ s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact prob_le_one
  · have hemp : s = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      exact hmem (hinc (fun u v => Bool.le_true (ω u v)) hω)
    rw [hemp, measure_empty]; exact zero_le

private lemma cylinderStochDom_trans {d : ℕ} {μ₁ μ₂ μ₃ : Measure (InfBondConfig d)}
    (h12 : CylinderStochDom μ₁ μ₂) (h23 : CylinderStochDom μ₂ μ₃) :
    CylinderStochDom μ₁ μ₃ :=
  fun s hs hinc => le_trans (h12 s hs hinc) (h23 s hs hinc)

private lemma cylinderStochDom_refl {d : ℕ} (μ : Measure (InfBondConfig d)) :
    CylinderStochDom μ μ :=
  fun _ _ _ => le_rfl

/-- Extend a family of probability measures defined on `(0, 1)` to all `p : ℝ`
    by setting `p ≤ 0 ↦ δ_{allClosed}` and `1 ≤ p ↦ δ_{allOpen}`. -/
noncomputable def extendUnitIntervalMeasure (d : ℕ)
    (μ : ∀ p : ℝ, 0 < p → p < 1 → Measure (InfBondConfig d)) (p : ℝ) :
    Measure (InfBondConfig d) :=
  if hp0 : 0 < p then
    if hp1 : p < 1 then μ p hp0 hp1 else Measure.dirac (allOpenConfig d)
  else Measure.dirac (allClosedConfig d)

private lemma extendUnitIntervalMeasure_prob (d : ℕ)
    (μ : ∀ p : ℝ, 0 < p → p < 1 → Measure (InfBondConfig d))
    (hprob : ∀ p hp0 hp1, IsProbabilityMeasure (μ p hp0 hp1)) (p : ℝ) :
    IsProbabilityMeasure (extendUnitIntervalMeasure d μ p) := by
  unfold extendUnitIntervalMeasure
  split_ifs with hp0 hp1
  · exact hprob p hp0 hp1
  · infer_instance
  · infer_instance

private lemma extendUnitIntervalMeasure_mono_p (d : ℕ)
    (μ : ∀ p : ℝ, 0 < p → p < 1 → Measure (InfBondConfig d))
    (hprob : ∀ p hp0 hp1, IsProbabilityMeasure (μ p hp0 hp1))
    (hmono : ∀ p₁ p₂ (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1),
      CylinderStochDom (μ p₁ hp₁0 (lt_of_le_of_lt hp₁2 hp₂1))
        (μ p₂ (lt_of_lt_of_le hp₁0 hp₁2) hp₂1))
    {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    CylinderStochDom (extendUnitIntervalMeasure d μ p₁) (extendUnitIntervalMeasure d μ p₂) := by
  unfold extendUnitIntervalMeasure
  by_cases h10 : 0 < p₁
  · by_cases h11 : p₁ < 1
    · by_cases h20 : 0 < p₂
      · by_cases h21 : p₂ < 1
        · simp only [h10, h11, h20, h21, ↓reduceDIte]
          exact hmono p₁ p₂ h10 hp h21
        · simp only [h10, h11, h20, h21, ↓reduceDIte]
          have := hprob p₁ h10 h11; exact prob_le_dirac_allOpen _
      · linarith
    · have h20 : 0 < p₂ := by linarith
      have h21 : ¬ p₂ < 1 := by linarith
      simp only [h10, h11, h20, h21, ↓reduceDIte]
      exact cylinderStochDom_refl _
  · by_cases h20 : 0 < p₂
    · by_cases h21 : p₂ < 1
      · simp only [h10, h20, h21, ↓reduceDIte]
        have := hprob p₂ h20 h21; exact dirac_allClosed_le_prob _
      · simp only [h10, h20, h21, ↓reduceDIte]
        exact dirac_allClosed_le_prob _
    · simp only [h10, h20, ↓reduceDIte]
      exact cylinderStochDom_refl _

/-- **Concrete Canonical Free-Boundary FK `CylinderFKFamily` on `ℤ^d` (`d ≥ 3, q ≥ 2`)**:
    uses the genuine subsequence-free infinite-volume free bulk limit `ϕ⁰_{ℤ^d, p, q}`
    and free slab limit `ϕ⁰_{S_k, p, q}`. -/
noncomputable def freeFKFamily (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) : CylinderFKFamily :=
  let hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  { d := d
    q := q
    hd := hd
    hq := hq
    μ_bulk := extendUnitIntervalMeasure d
      (fun p hp0 hp1 => freeFKMeasure d (q := (q : ℝ)) hp0 hp1 hq1)
    μ_slab := fun k => extendUnitIntervalMeasure d
      (fun p hp0 hp1 => freeSlabFKMeasure d k (q := (q : ℝ)) hp0 hp1 hq1)
    μ_bulk_prob := extendUnitIntervalMeasure_prob d _
      (fun p hp0 hp1 => freeFKMeasure_prob d (q := (q : ℝ)) hp0 hp1 hq1)
    μ_slab_prob := fun k => extendUnitIntervalMeasure_prob d _
      (fun p hp0 hp1 => freeSlabFKMeasure_prob d k (q := (q : ℝ)) hp0 hp1 hq1)
    μ_bulk_mono := fun _ _ hp => extendUnitIntervalMeasure_mono_p d _
      (fun p hp0 hp1 => freeFKMeasure_prob d (q := (q : ℝ)) hp0 hp1 hq1)
      (fun _ _ hp₁0 hp₁2 hp₂1 => freeFKMeasure_mono_p d (q := (q : ℝ)) hp₁0 hp₁2 hp₂1 hq1) hp
    μ_slab_mono_p := fun k _ _ hp => extendUnitIntervalMeasure_mono_p d _
      (fun p hp0 hp1 => freeSlabFKMeasure_prob d k (q := (q : ℝ)) hp0 hp1 hq1)
      (fun _ _ hp₁0 hp₁2 hp₂1 => freeSlabFKMeasure_mono_p d k (q := (q : ℝ)) hp₁0 hp₁2 hp₂1 hq1) hp
    μ_slab_mono_k := fun p k₁ k₂ hk => by
      unfold extendUnitIntervalMeasure
      split_ifs with hp0 hp1
      · exact freeSlabFKMeasure_mono_k d hk (q := (q : ℝ)) hp0 hp1 hq1
      · exact cylinderStochDom_refl _
      · exact cylinderStochDom_refl _
    μ_slab_le_bulk := fun k p => by
      unfold extendUnitIntervalMeasure
      split_ifs with hp0 hp1
      · exact freeSlabFKMeasure_le_freeFKMeasure d k (q := (q : ℝ)) hp0 hp1 hq1
      · exact cylinderStochDom_refl _
      · exact cylinderStochDom_refl _
    μ_bulk_zero := by unfold extendUnitIntervalMeasure; simp
    μ_bulk_one := by unfold extendUnitIntervalMeasure; simp
    μ_slab_one := by unfold extendUnitIntervalMeasure; simp }

/-- **Concrete Canonical Wired-Boundary FK `CylinderFKFamily` on `ℤ^d` (`d ≥ 3, q ≥ 2`)**:
    uses the genuine subsequence-free infinite-volume wired bulk limit `ϕ¹_{ℤ^d, p, q}`
    and free slab limit `ϕ⁰_{S_k, p, q}`. -/
noncomputable def wiredFKFamily (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) : CylinderFKFamily :=
  let hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  let hd1 : 1 ≤ d := by omega
  { d := d
    q := q
    hd := hd
    hq := hq
    μ_bulk := extendUnitIntervalMeasure d
      (fun p hp0 hp1 => wiredFKMeasure hd1 (q := (q : ℝ)) hp0 hp1 hq1)
    μ_slab := fun k => extendUnitIntervalMeasure d
      (fun p hp0 hp1 => freeSlabFKMeasure d k (q := (q : ℝ)) hp0 hp1 hq1)
    μ_bulk_prob := extendUnitIntervalMeasure_prob d _
      (fun p hp0 hp1 => wiredFKMeasure_prob hd1 (q := (q : ℝ)) hp0 hp1 hq1)
    μ_slab_prob := fun k => extendUnitIntervalMeasure_prob d _
      (fun p hp0 hp1 => freeSlabFKMeasure_prob d k (q := (q : ℝ)) hp0 hp1 hq1)
    μ_bulk_mono := fun _ _ hp => extendUnitIntervalMeasure_mono_p d _
      (fun p hp0 hp1 => wiredFKMeasure_prob hd1 (q := (q : ℝ)) hp0 hp1 hq1)
      (fun _ _ hp₁0 hp₁2 hp₂1 => wiredFKMeasure_mono_p hd1 (q := (q : ℝ)) hp₁0 hp₁2 hp₂1 hq1) hp
    μ_slab_mono_p := fun k _ _ hp => extendUnitIntervalMeasure_mono_p d _
      (fun p hp0 hp1 => freeSlabFKMeasure_prob d k (q := (q : ℝ)) hp0 hp1 hq1)
      (fun _ _ hp₁0 hp₁2 hp₂1 => freeSlabFKMeasure_mono_p d k (q := (q : ℝ)) hp₁0 hp₁2 hp₂1 hq1) hp
    μ_slab_mono_k := fun p k₁ k₂ hk => by
      unfold extendUnitIntervalMeasure
      split_ifs with hp0 hp1
      · exact freeSlabFKMeasure_mono_k d hk (q := (q : ℝ)) hp0 hp1 hq1
      · exact cylinderStochDom_refl _
      · exact cylinderStochDom_refl _
    μ_slab_le_bulk := fun k p => by
      unfold extendUnitIntervalMeasure
      split_ifs with hp0 hp1
      · exact cylinderStochDom_trans
          (freeSlabFKMeasure_le_freeFKMeasure d k (q := (q : ℝ)) hp0 hp1 hq1)
          (wiredFKMeasure_dom_freeFKMeasure hd1 (q := (q : ℝ)) hp0 hp1 hq1)
      · exact cylinderStochDom_refl _
      · exact cylinderStochDom_refl _
    μ_bulk_zero := by unfold extendUnitIntervalMeasure; simp
    μ_bulk_one := by unfold extendUnitIntervalMeasure; simp
    μ_slab_one := by unfold extendUnitIntervalMeasure; simp }

/-- **Concrete Domain Monotonicity (`p_c ≤ p_hat_c`)** for the genuine `ℤ^d` free FK model. -/
theorem freeFKFamily_p_c_le_p_hat_c (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (freeFKFamily d q hd hq).toPercolationModel.p_c ≤
      (freeFKFamily d q hd hq).toPercolationModel.p_hat_c :=
  (freeFKFamily d q hd hq).p_c_le_p_hat_c

/-- **Concrete Domain Monotonicity (`p_c ≤ p_hat_c`)** for the genuine `ℤ^d` wired FK model. -/
theorem wiredFKFamily_p_c_le_p_hat_c (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (wiredFKFamily d q hd hq).toPercolationModel.p_c ≤
      (wiredFKFamily d q hd hq).toPercolationModel.p_hat_c :=
  (wiredFKFamily d q hd hq).p_c_le_p_hat_c

/-- **Wired vs. Free Bulk Percolation Ordering (`θ⁰_bulk(p) ≤ θ¹_bulk(p)`)** on `ℤ^d`. -/
theorem free_bulk_percolation_le_wired_bulk_percolation {d : ℕ} (hd : 1 ≤ d)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeFKMeasure d hp0 hp1 hq (bulkPercolationEvent d) ≤
      wiredFKMeasure hd hp0 hp1 hq (bulkPercolationEvent d) :=
  cylinder_dom_implies_bulk_percolation_le (wiredFKMeasure_dom_freeFKMeasure hd hp0 hp1 hq)

end ConcreteFKFamilies

end SlabPercolation
