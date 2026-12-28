/-
  SlabPercolation/ConcreteSectionBindings.lean
  =============================================================================
  Direct zero-axiom bindings from Sections 2, 3, and 8 of the paper to concrete
  finite-volume Random-Cluster distributions `fkDist` (from `FiniteFKG.lean`),
  finite-space relative entropy `klDiv` (from `FiniteEntropy.lean`), and
  infinite-volume weak limits `embedFinDist` / `exists_joint_weak_subseq_limit`
  (from `WeakLimitCompactness.lean`).

  Contents:
    1. Concrete Section 2 (Finite-Volume FK Cluster-Reward Supermultiplicativity & FKG):
       - `clusterReward ends q h w ω`: exact Edwards–Sokal cluster-reward product
         `∏_{C ∈ C(ω)} (exp(h · ∑_{v ∈ C} w v) + q - 1) / q`
       - `clusterFactor_prod_le_sum`: multi-cluster supermultiplicativity
       - `clusterReward_pos`, `clusterReward_ge_one`, `clusterReward_le_exp_sum`
       - `clusterReward_mul_le_add`: pointwise supermultiplicativity in the field `w`
       - `clusterReward_eq_mul_of_disjoint_components`: exact factorization on
         the disconnection event `D(A₁, A₂)` (Lemma 2.1 mechanism)
       - `clusterReward_isIncreasing`: `clusterReward` is monotone increasing on `E → Bool`
       - `fk_fkg_clusterReward_le`: positive correlation of cluster rewards under `fkDist`
    2. Concrete Section 3 (Tilted FK Measure `fkTiltedDist`, KL Divergence & Pinsker):
       - `fkTiltedDist ends p q h w : FinDist (E → Bool)`
       - `fkTiltedDist_klDiv_le`: `klDiv (fkTiltedDist ...) (fkDist ...) ≤ h * ∑ v, w v`
       - `fkTiltedDist_event_diff_sq_le`: concrete Pinsker deviation bound
         `2 * (P_tilted(A) - P_fk(A))^2 ≤ h * ∑ v, w v` for every event `A`
    3. Concrete Section 8 (Unconditional Finite & Infinite-Volume Sprinkling):
       - `singleEdgeLB_sub_ge`: `r_{p'} - r_p ≥ (p' - p) / q`
       - `fkCondDist`: finite-volume FK distribution conditioned on a subset `A ⊆ E`
       - `fkCondDist_holley_cond`: Holley condition preserved under arbitrary conditioning
       - `bernoulliOn` & `sprinkleOn` / `sprinkleDist`: exact Bernoulli(ε) sprinkling on `E → Bool`
       - `fk_sprinkling_stochDom`: UNCONDITIONAL finite-volume sprinkling stochastic
         dominance `StochDom (fkDist p' q) (sprinkleDist (fkDist p q) ε)` for `0 ≤ ε ≤ (p' - p) / q`
       - `fk_weak_limit_sprinkling_dom`: lifts finite-volume sprinkling directly to
         infinite-volume weak limits (`CylinderStochDom`, bulk & slab percolation monotonicity)
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import SlabPercolation.FiniteFK
import SlabPercolation.FiniteFKG
import SlabPercolation.Section2_Comparison
import SlabPercolation.Section3_Entropy
import SlabPercolation.Section8_Sprinkling
import SlabPercolation.WeakLimitCompactness

open scoped BigOperators ENNReal
open Finset Real MeasureTheory Set Filter Topology

namespace SlabPercolation

/-! ### Part 1: Concrete Section 2 — FK Cluster-Reward Supermultiplicativity & Monotonicity -/

section ConcreteSection2

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self a t))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (le_trans (hf a (Finset.mem_cons_self a t)) (hfg a (Finset.mem_cons_self a t)))

/-- Multi-cluster supermultiplicativity of `clusterFactor q h`:
    for `q ≥ 1`, `h ≥ 0`, and nonnegative `x : ι → ℝ`,
    `∏ i ∈ s, clusterFactor q h (x i) ≤ clusterFactor q h (∑ i ∈ s, x i)`. -/
theorem clusterFactor_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, clusterFactor q h (x i) ≤ clusterFactor q h (∑ i ∈ s, x i) := by
  induction s using Finset.induction with
  | empty =>
    simp [clusterFactor]
    have hq0 : 0 < q := by linarith
    rw [le_div_iff₀ hq0]
    linarith
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    have hfa0 : 0 ≤ clusterFactor q h (x a) := by
      unfold clusterFactor
      have hexp : 1 ≤ Real.exp (h * x a) := Real.one_le_exp (mul_nonneg hh ha0)
      exact div_nonneg (by linarith) (by linarith)
    calc
      clusterFactor q h (x a) * ∏ i ∈ t, clusterFactor q h (x i)
          ≤ clusterFactor q h (x a) * clusterFactor q h (∑ i ∈ t, x i) :=
            mul_le_mul_of_nonneg_left (ih ht0) hfa0
      _ ≤ clusterFactor q h (x a + ∑ i ∈ t, x i) :=
            clusterFactor_supermultiplicative q h (x a) (∑ i ∈ t, x i) hq hh ha0 hsum0

/-- Exact single-cluster factor bounds: `1 ≤ clusterFactor q h x ≤ exp(h * x)`
    for `q ≥ 1`, `h ≥ 0`, `x ≥ 0`. -/
lemma clusterFactor_ge_one {q h x : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    1 ≤ clusterFactor q h x := by
  unfold clusterFactor
  have hqpos : 0 < q := by linarith
  rw [one_le_div hqpos]
  have hexp : 1 ≤ Real.exp (h * x) := Real.one_le_exp (mul_nonneg hh hx)
  linarith

lemma clusterFactor_le_exp {q h x : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    clusterFactor q h x ≤ Real.exp (h * x) := by
  unfold clusterFactor
  have hqpos : 0 < q := by linarith
  rw [div_le_iff₀ hqpos]
  have hexp : 1 ≤ Real.exp (h * x) := Real.one_le_exp (mul_nonneg hh hx)
  nlinarith

private noncomputable def ccFintype {V E : Type*} [Fintype V]
    (ends : E → V × V) (ω : E → Bool) :
    Fintype (openGraph ends ω).ConnectedComponent :=
  @Fintype.ofFinite _ (Finite.of_surjective (openGraph ends ω).connectedComponentMk
    (fun C => C.ind (fun v => ⟨v, rfl⟩)))

/-- Concrete Edwards–Sokal cluster-reward functional on a finite graph `(V, E, ends)`
    with external field `h` and nonnegative vertex weight `w : V → ℝ`:
    `clusterReward ends q h w ω = ∏_{C ∈ C(ω)} clusterFactor q h (∑_{v ∈ C} w v)`. -/
noncomputable def clusterReward {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) (q h : ℝ) (w : V → ℝ) (ω : E → Bool) : ℝ :=
  letI := Classical.decEq (openGraph ends ω).ConnectedComponent
  letI : Fintype (openGraph ends ω).ConnectedComponent := ccFintype ends ω
  ∏ C : (openGraph ends ω).ConnectedComponent,
    clusterFactor q h
      (∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w v)

lemma clusterReward_ge_one {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (ω : E → Bool) :
    1 ≤ clusterReward ends q h w ω := by
  classical
  unfold clusterReward
  letI := Classical.decEq (openGraph ends ω).ConnectedComponent
  letI : Fintype (openGraph ends ω).ConnectedComponent := ccFintype ends ω
  calc
    (1 : ℝ) = ∏ _C : (openGraph ends ω).ConnectedComponent, (1 : ℝ) := by simp
    _ ≤ ∏ C : (openGraph ends ω).ConnectedComponent,
          clusterFactor q h
            (∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w v) :=
        real_prod_le_prod (fun _ _ => zero_le_one) fun C _ =>
          clusterFactor_ge_one hq hh (Finset.sum_nonneg fun v _ => hw v)

lemma clusterReward_pos {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (ω : E → Bool) :
    0 < clusterReward ends q h w ω :=
  lt_of_lt_of_le zero_lt_one (clusterReward_ge_one ends hq hh hw ω)

/-- Upper bound `clusterReward ends q h w ω ≤ exp(h * ∑ v, w v)`. -/
theorem clusterReward_le_exp_sum {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (ω : E → Bool) :
    clusterReward ends q h w ω ≤ Real.exp (h * ∑ v : V, w v) := by
  classical
  unfold clusterReward
  letI := Classical.decEq (openGraph ends ω).ConnectedComponent
  letI : Fintype (openGraph ends ω).ConnectedComponent := ccFintype ends ω
  calc
    ∏ C : (openGraph ends ω).ConnectedComponent,
        clusterFactor q h
          (∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w v)
        ≤ ∏ C : (openGraph ends ω).ConnectedComponent,
            Real.exp (h * ∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w v) := by
          refine real_prod_le_prod (fun C _ => ?_) (fun C _ => ?_)
          · exact le_trans zero_le_one (clusterFactor_ge_one hq hh (Finset.sum_nonneg fun v _ => hw v))
          · exact clusterFactor_le_exp hq hh (Finset.sum_nonneg fun v _ => hw v)
    _ = Real.exp (∑ C : (openGraph ends ω).ConnectedComponent,
          h * ∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w v) := by
          rw [← Real.exp_sum]
    _ = Real.exp (h * ∑ v : V, w v) := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]

/-- Pointwise supermultiplicativity of `clusterReward` in the vertex weight `w`:
    `clusterReward ends q h w₁ ω * clusterReward ends q h w₂ ω ≤ clusterReward ends q h (w₁ + w₂) ω`. -/
theorem clusterReward_mul_le_add {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w₁ w₂ : V → ℝ} (hw₁ : ∀ v, 0 ≤ w₁ v) (hw₂ : ∀ v, 0 ≤ w₂ v) (ω : E → Bool) :
    clusterReward ends q h w₁ ω * clusterReward ends q h w₂ ω ≤
      clusterReward ends q h (fun v => w₁ v + w₂ v) ω := by
  classical
  unfold clusterReward
  letI := Classical.decEq (openGraph ends ω).ConnectedComponent
  letI : Fintype (openGraph ends ω).ConnectedComponent := ccFintype ends ω
  rw [← Finset.prod_mul_distrib]
  refine real_prod_le_prod (fun C _ => ?_) (fun C _ => ?_)
  · exact mul_nonneg
      (le_trans zero_le_one (clusterFactor_ge_one hq hh (Finset.sum_nonneg fun v _ => hw₁ v)))
      (le_trans zero_le_one (clusterFactor_ge_one hq hh (Finset.sum_nonneg fun v _ => hw₂ v)))
  · rw [Finset.sum_add_distrib]
    exact clusterFactor_supermultiplicative q h _ _ hq hh
      (Finset.sum_nonneg fun v _ => hw₁ v) (Finset.sum_nonneg fun v _ => hw₂ v)

/-- **Exact Factorization on the Disconnection Event (Lemma 2.1)**:
    if no connected component of `openGraph ends ω` intersects both `{v | w₁ v ≠ 0}` and `{v | w₂ v ≠ 0}`,
    then `clusterReward ends q h (w₁ + w₂) ω = clusterReward ends q h w₁ ω * clusterReward ends q h w₂ ω`. -/
theorem clusterReward_eq_mul_of_disjoint_components {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) {q h : ℝ} (hq : q ≠ 0) (w₁ w₂ : V → ℝ) (ω : E → Bool)
    (hdisj : ∀ u v : V, w₁ u ≠ 0 → w₂ v ≠ 0 → ¬ (openGraph ends ω).Reachable u v) :
    clusterReward ends q h (fun v => w₁ v + w₂ v) ω =
      clusterReward ends q h w₁ ω * clusterReward ends q h w₂ ω := by
  classical
  unfold clusterReward
  letI := Classical.decEq (openGraph ends ω).ConnectedComponent
  letI : Fintype (openGraph ends ω).ConnectedComponent := ccFintype ends ω
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C _ => ?_
  rw [Finset.sum_add_distrib]
  by_cases h1 : ∃ u : V, (openGraph ends ω).connectedComponentMk u = C ∧ w₁ u ≠ 0
  · rcases h1 with ⟨u, huC, hu1⟩
    have hw2_zero : ∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w₂ v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvC : (openGraph ends ω).connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
      by_contra hv2
      have hreach : (openGraph ends ω).Reachable u v :=
        SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)
      exact hdisj u v hu1 hv2 hreach
    rw [hw2_zero, add_zero]
    have hcf0 : clusterFactor q h 0 = 1 := by
      unfold clusterFactor
      simp [hq]
    rw [hcf0, mul_one]
  · push_neg at h1
    have hw1_zero : ∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), w₁ v = 0 := by
      refine Finset.sum_eq_zero fun v hv => h1 v (Finset.mem_filter.mp hv).2
    rw [hw1_zero, zero_add]
    have hcf0 : clusterFactor q h 0 = 1 := by
      unfold clusterFactor
      simp [hq]
    rw [hcf0, one_mul]

/-- **Monotonicity of `clusterReward` on `E → Bool`**:
    opening additional edges merges connected components, which increases `clusterReward`
    by `clusterFactor_prod_le_sum`. -/
theorem clusterReward_isIncreasing {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → V × V) {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    IsIncreasing (clusterReward ends q h w) := by
  classical
  intro ω₁ ω₂ hle
  unfold clusterReward
  letI := Classical.decEq (openGraph ends ω₁).ConnectedComponent
  letI := Classical.decEq (openGraph ends ω₂).ConnectedComponent
  letI : Fintype (openGraph ends ω₁).ConnectedComponent := ccFintype ends ω₁
  letI : Fintype (openGraph ends ω₂).ConnectedComponent := ccFintype ends ω₂
  let hhom : openGraph ends ω₁ →g openGraph ends ω₂ :=
    { toFun := id
      map_rel' := by
        intro u v huv
        rcases huv with ⟨hne, e, he, hpair⟩
        refine ⟨hne, e, ?_, hpair⟩
        have hle_e := hle e
        rw [he] at hle_e
        cases h2 : ω₂ e with
        | false => rw [h2] at hle_e; exact absurd hle_e (by decide : ¬ ((true : Bool) ≤ false))
        | true => rfl }
  let φ : (openGraph ends ω₁).ConnectedComponent → (openGraph ends ω₂).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map hhom
  rw [← Finset.prod_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine real_prod_le_prod (fun D _ => ?_) (fun D _ => ?_)
  · refine Finset.prod_nonneg fun C _ => ?_
    exact le_trans zero_le_one (clusterFactor_ge_one hq hh (Finset.sum_nonneg fun v _ => hw v))
  · calc
      ∏ C ∈ Finset.univ.filter (fun C => φ C = D),
          clusterFactor q h
            (∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω₁).connectedComponentMk v = C), w v)
          ≤ clusterFactor q h
              (∑ C ∈ Finset.univ.filter (fun C => φ C = D),
                ∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω₁).connectedComponentMk v = C), w v) :=
            clusterFactor_prod_le_sum _ hq hh (fun C _ => Finset.sum_nonneg fun v _ => hw v)
      _ = clusterFactor q h
            (∑ v ∈ Finset.univ.filter (fun v => (openGraph ends ω₂).connectedComponentMk v = D), w v) := by
          congr 1
          rw [← Finset.sum_biUnion]
          · congr 1
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨C, hCD, hvC⟩
              rw [← hCD, ← hvC]
              change (openGraph ends ω₂).connectedComponentMk (hhom v) = SimpleGraph.ConnectedComponent.map hhom ((openGraph ends ω₁).connectedComponentMk v)
              exact (SimpleGraph.ConnectedComponent.map_mk hhom v).symm
            · intro hvD
              refine ⟨(openGraph ends ω₁).connectedComponentMk v, ?_, rfl⟩
              change SimpleGraph.ConnectedComponent.map hhom ((openGraph ends ω₁).connectedComponentMk v) = D
              rw [SimpleGraph.ConnectedComponent.map_mk hhom v]
              exact hvD
          · intro C₁ _ C₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            have h1 := (Finset.mem_filter.mp hv1).2
            have h2 := (Finset.mem_filter.mp hv2).2
            exact hne (h1.symm.trans h2)

/-- **Positive Correlation of Cluster Rewards under `fkDist`** (direct FKG consequence):
    `E_{fk}[R_h(w₁)] * E_{fk}[R_h(w₂)] ≤ E_{fk}[R_h(w₁) * R_h(w₂)] ≤ E_{fk}[R_h(w₁ + w₂)]`. -/
theorem fk_fkg_clusterReward_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p q h : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w₁ w₂ : V → ℝ} (hw₁ : ∀ v, 0 ≤ w₁ v) (hw₂ : ∀ v, 0 ≤ w₂ v) :
    let μ := fkDist ends p q hp0 hp1 (by linarith)
    μ.expect (clusterReward ends q h w₁) * μ.expect (clusterReward ends q h w₂) ≤
      μ.expect (clusterReward ends q h (fun v => w₁ v + w₂ v)) := by
  intro μ
  have hfkg := fk_fkg_inequality ends hp0 hp1 hq
    (clusterReward ends q h w₁) (clusterReward ends q h w₂)
    (clusterReward_isIncreasing ends hq hh hw₁) (clusterReward_isIncreasing ends hq hh hw₂)
  refine le_trans hfkg ?_
  unfold FinDist.expect
  refine Finset.sum_le_sum fun ω _ => ?_
  exact mul_le_mul_of_nonneg_left (clusterReward_mul_le_add ends hq hh hw₁ hw₂ ω) (μ.nonneg ω)

end ConcreteSection2

/-! ### Part 2: Concrete Section 3 — Tilted FK Measure `fkTiltedDist`, KL Divergence & Pinsker -/

section ConcreteSection3

/-- Unnormalized weight of the field-tilted Random-Cluster measure `ϕ_{G, p, q}^{h, w}`. -/
noncomputable def fkTiltedWeight {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (p q h : ℝ) (w : V → ℝ) (ω : E → Bool) : ℝ :=
  fkWeight ends p q ω * clusterReward ends q h w ω

lemma fkTiltedWeight_pos {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p q h : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hh : 0 ≤ h)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (ω : E → Bool) :
    0 < fkTiltedWeight ends p q h w ω :=
  mul_pos (fkWeight_pos ends hp0 hp1 (by linarith) ω) (clusterReward_pos ends hq hh hw ω)

/-- Concrete normalized field-tilted Random-Cluster distribution `ϕ_{G, p, q}^{h, w}` on `E → Bool`. -/
noncomputable def fkTiltedDist {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (p q h : ℝ) (w : V → ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hh : 0 ≤ h) (hw : ∀ v, 0 ≤ w v) :
    FinDist (E → Bool) where
  p := fun ω => fkTiltedWeight ends p q h w ω / ∑ ω' : E → Bool, fkTiltedWeight ends p q h w ω'
  nonneg := fun ω => div_nonneg (fkTiltedWeight_pos ends hp0 hp1 hq hh hw ω).le
    (Finset.sum_nonneg fun ω' _ => (fkTiltedWeight_pos ends hp0 hp1 hq hh hw ω').le)
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hZ : 0 < ∑ ω' : E → Bool, fkTiltedWeight ends p q h w ω' :=
      lt_of_lt_of_le (fkTiltedWeight_pos ends hp0 hp1 hq hh hw (fun _ => false))
        (Finset.single_le_sum (f := fun ω' => fkTiltedWeight ends p q h w ω')
          (fun ω' _ => (fkTiltedWeight_pos ends hp0 hp1 hq hh hw ω').le) (Finset.mem_univ _))
    exact div_self hZ.ne'

/-- **Concrete Section 3 Relative-Entropy Upper Bound on `fkTiltedDist` vs `fkDist`**:
    `KL(ϕ_{G, p, q}^{h, w} ‖ ϕ_{G, p, q}) ≤ h * ∑_{v ∈ V} w(v)`. -/
theorem fkTiltedDist_klDiv_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p q h : ℝ} {w : V → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hh : 0 ≤ h) (hw : ∀ v, 0 ≤ w v) :
    klDiv (fkTiltedDist ends p q h w hp0 hp1 hq hh hw).p
          (fkDist ends p q hp0 hp1 (by linarith)).p ≤
      h * ∑ v : V, w v := by
  let Q := fkTiltedDist ends p q h w hp0 hp1 hq hh hw
  let P := fkDist ends p q hp0 hp1 (by linarith)
  set Z := ∑ ω' : E → Bool, fkWeight ends p q ω'
  set Zt := ∑ ω' : E → Bool, fkTiltedWeight ends p q h w ω'
  have hZ : 0 < Z := lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 (by linarith) (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkWeight ends p q ω')
      (fun ω' _ => (fkWeight_pos ends hp0 hp1 (by linarith) ω').le) (Finset.mem_univ _))
  have hZt : 0 < Zt := lt_of_lt_of_le (fkTiltedWeight_pos ends hp0 hp1 hq hh hw (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkTiltedWeight ends p q h w ω')
      (fun ω' _ => (fkTiltedWeight_pos ends hp0 hp1 hq hh hw ω').le) (Finset.mem_univ _))
  have hq0 : 0 < q := by linarith
  have hZ_le_Zt : Z ≤ Zt := by
    refine Finset.sum_le_sum fun ω _ => ?_
    unfold fkTiltedWeight
    have hge1 := clusterReward_ge_one ends hq hh hw ω
    have hwpos := (fkWeight_pos ends hp0 hp1 hq0 ω).le
    nlinarith
  have hbound := field_entropy_bound Q.p P.p (h / 2) (∑ v : V, w v) Q.nonneg Q.sum_eq_one (by
    intro ω _
    have hPpos : 0 < P.p ω := div_pos (fkWeight_pos ends hp0 hp1 hq0 ω) hZ
    refine ⟨hPpos, ?_⟩
    have hratio : Q.p ω / P.p ω = clusterReward ends q h w ω * (Z / Zt) := by
      change (fkWeight ends p q ω * clusterReward ends q h w ω / Zt) /
        (fkWeight ends p q ω / Z) = clusterReward ends q h w ω * (Z / Zt)
      have hfw : fkWeight ends p q ω ≠ 0 := (fkWeight_pos ends hp0 hp1 hq0 ω).ne'
      field_simp [hZ.ne', hZt.ne', hfw]
    rw [hratio]
    have hdiv_le : Z / Zt ≤ 1 := (div_le_one hZt).mpr hZ_le_Zt
    have hcr_pos := (clusterReward_pos ends hq hh hw ω).le
    calc
      clusterReward ends q h w ω * (Z / Zt)
          ≤ clusterReward ends q h w ω * 1 := mul_le_mul_of_nonneg_left hdiv_le hcr_pos
      _ = clusterReward ends q h w ω := mul_one _
      _ ≤ Real.exp (h * ∑ v : V, w v) := clusterReward_le_exp_sum ends hq hh hw ω
      _ = Real.exp (2 * (h / 2) * ∑ v : V, w v) := by ring_nf)
  linarith

/-- Helper: KL divergence of the binary event-indicator pushforward is bounded by full KL divergence. -/
private theorem klDiv_event_indicator_le {α : Type*} [Fintype α] [DecidableEq α]
    (Q P : FinDist α) (hac : AbsCont Q P) (A : α → Prop) [DecidablePred A] :
    let a := ∑ x ∈ Finset.univ.filter A, Q.p x
    let b := ∑ x ∈ Finset.univ.filter A, P.p x
    (if a = 0 then 0 else a * Real.log (a / b)) +
      (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) ≤
      klDiv Q.p P.p := by
  intro a b
  let pairQ : FinDist (Bool × α) :=
    { p := fun p => if p.1 = decide (A p.2) then Q.p p.2 else 0
      nonneg := fun p => by split_ifs <;> [exact Q.nonneg p.2; exact le_rfl]
      sum_eq_one := by
        rw [Fintype.sum_prod_type_right]
        have h : ∀ x : α, (∑ c : Bool, if c = decide (A x) then Q.p x else 0) = Q.p x := fun x => by
          rw [Finset.sum_ite_eq' Finset.univ (decide (A x))]
          simp
        simp_rw [h]
        exact Q.sum_eq_one }
  let pairP : FinDist (Bool × α) :=
    { p := fun p => if p.1 = decide (A p.2) then P.p p.2 else 0
      nonneg := fun p => by split_ifs <;> [exact P.nonneg p.2; exact le_rfl]
      sum_eq_one := by
        rw [Fintype.sum_prod_type_right]
        have h : ∀ x : α, (∑ c : Bool, if c = decide (A x) then P.p x else 0) = P.p x := fun x => by
          rw [Finset.sum_ite_eq' Finset.univ (decide (A x))]
          simp
        simp_rw [h]
        exact P.sum_eq_one }
  have hac_pair : AbsCont pairQ pairP := by
    intro ⟨c, x⟩ hQ0
    dsimp [pairP, pairQ] at hQ0 ⊢
    split_ifs at hQ0 ⊢
    · exact hac x hQ0
    · exact False.elim (hQ0 rfl)
  have hmarg := klDiv_marginal_le pairQ pairP hac_pair
  have hkl_pair : klDiv pairQ.p pairP.p = klDiv Q.p P.p := by
    unfold klDiv
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool]
    cases hd : decide (A x) <;> simp [pairQ, pairP, hd]
  have hfstQ_true : pairQ.fst.p true = a := by
    dsimp [FinDist.fst, pairQ, a]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : A x <;> simp [hx]
  have hfstQ_false : pairQ.fst.p false = 1 - a := by
    have hsum := pairQ.fst.sum_eq_one
    rw [Fintype.sum_bool, hfstQ_true] at hsum
    linarith
  have hfstP_true : pairP.fst.p true = b := by
    dsimp [FinDist.fst, pairP, b]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : A x <;> simp [hx]
  have hfstP_false : pairP.fst.p false = 1 - b := by
    have hsum := pairP.fst.sum_eq_one
    rw [Fintype.sum_bool, hfstP_true] at hsum
    linarith
  have hkl_fst : klDiv pairQ.fst.p pairP.fst.p =
      (if a = 0 then 0 else a * Real.log (a / b)) +
        (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
    unfold klDiv
    rw [Fintype.sum_bool, hfstQ_true, hfstQ_false, hfstP_true, hfstP_false]
  rw [← hkl_fst, ← hkl_pair]
  exact hmarg

/-- **Concrete Section 3 Pinsker Event-Deviation Bound on `fkTiltedDist` vs `fkDist`**:
    for ANY event `A : (E → Bool) → Prop` on `E → Bool`,
    `2 * (P_tilted(A) - P_fk(A))^2 ≤ h * ∑_{v ∈ V} w(v)`. -/
theorem fkTiltedDist_event_diff_sq_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p q h : ℝ} {w : V → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hh : 0 ≤ h) (hw : ∀ v, 0 ≤ w v)
    (A : (E → Bool) → Prop) [DecidablePred A] :
    let Q := fkTiltedDist ends p q h w hp0 hp1 hq hh hw
    let P := fkDist ends p q hp0 hp1 (by linarith)
    2 * (∑ ω ∈ Finset.univ.filter A, Q.p ω - ∑ ω ∈ Finset.univ.filter A, P.p ω) ^ 2 ≤
      h * ∑ v : V, w v := by
  intro Q P
  set a := ∑ ω ∈ Finset.univ.filter A, Q.p ω
  set b := ∑ ω ∈ Finset.univ.filter A, P.p ω
  have hPpos_all : ∀ ω : E → Bool, 0 < P.p ω := fun ω => by
    dsimp [P, fkDist]
    have hZ : 0 < ∑ ω' : E → Bool, fkWeight ends p q ω' :=
      lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 (by linarith) (fun _ => false))
        (Finset.single_le_sum (f := fun ω' => fkWeight ends p q ω')
          (fun ω' _ => (fkWeight_pos ends hp0 hp1 (by linarith) ω').le) (Finset.mem_univ _))
    exact div_pos (fkWeight_pos ends hp0 hp1 (by linarith) ω) hZ
  have hac : AbsCont Q P := fun ω _ => hPpos_all ω
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun ω _ => Q.nonneg ω
  have ha1 : a ≤ 1 := by
    calc a ≤ ∑ ω : E → Bool, Q.p ω :=
          Finset.sum_le_univ_sum_of_nonneg Q.nonneg
      _ = 1 := Q.sum_eq_one
  by_cases hA_empty : (Finset.univ.filter A) = ∅
  · have ha : a = 0 := by simp [a, hA_empty]
    have hb : b = 0 := by simp [b, hA_empty]
    rw [ha, hb]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg hh (Finset.sum_nonneg fun v _ => hw v)
  · by_cases hA_univ : (Finset.univ.filter A) = Finset.univ
    · have ha : a = 1 := by simp [a, hA_univ, Q.sum_eq_one]
      have hb : b = 1 := by simp [b, hA_univ, P.sum_eq_one]
      rw [ha, hb]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg hh (Finset.sum_nonneg fun v _ => hw v)
    · have hb0 : 0 < b := by
        rcases Finset.nonempty_iff_ne_empty.mpr hA_empty with ⟨ω₀, hω₀⟩
        exact lt_of_lt_of_le (hPpos_all ω₀)
          (Finset.single_le_sum (f := P.p) (fun ω _ => P.nonneg ω) hω₀)
      have hb1 : b < 1 := by
        have hcomp_ne : (Finset.univ \ Finset.univ.filter A).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hce
          apply hA_univ
          ext ω
          simp only [Finset.mem_univ, iff_true]
          by_contra hnot
          have hmem : ω ∈ Finset.univ \ Finset.univ.filter A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ ω, hnot⟩
          rw [hce] at hmem
          exact Finset.notMem_empty ω hmem
        rcases hcomp_ne with ⟨ω₁, hω₁⟩
        have hsum_split : b + ∑ ω ∈ Finset.univ \ Finset.univ.filter A, P.p ω = 1 := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
          exact P.sum_eq_one
        have hcomp_pos : 0 < ∑ ω ∈ Finset.univ \ Finset.univ.filter A, P.p ω :=
          lt_of_lt_of_le (hPpos_all ω₁)
            (Finset.single_le_sum (f := P.p) (fun ω _ => P.nonneg ω) hω₁)
        linarith
      calc
        2 * (a - b) ^ 2
            ≤ (if a = 0 then 0 else a * Real.log (a / b)) +
                (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) :=
              by have h1a : (1 - a = 0) ↔ (a = 1) := by constructor <;> intro h <;> linarith
                 simpa [klBin, h1a] using binary_pinsker a b ha0 ha1 hb0 hb1
        _ ≤ klDiv Q.p P.p := klDiv_event_indicator_le Q P hac A
        _ ≤ h * ∑ v : V, w v := fkTiltedDist_klDiv_le ends hp0 hp1 hq hh hw

end ConcreteSection3

/-! ### Part 3: Concrete Section 8 — Unconditional Finite & Infinite-Volume Sprinkling -/

section ConcreteSection8

/-- Exact algebraic lower bound on the gap of `singleEdgeLB`:
    for `0 < p₁ ≤ p₂ < 1` and `q ≥ 1`,
    `singleEdgeLB p₂ q - singleEdgeLB p₁ q ≥ (p₂ - p₁) / q`. -/
theorem singleEdgeLB_sub_ge {p₁ p₂ q : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    (p₂ - p₁) / q ≤ singleEdgeLB p₂ q - singleEdgeLB p₁ q := by
  unfold singleEdgeLB
  have hd1_pos : 0 < p₁ + q * (1 - p₁) := by nlinarith
  have hd2_pos : 0 < p₂ + q * (1 - p₂) := by nlinarith
  have hd1_le : p₁ + q * (1 - p₁) ≤ q := by nlinarith
  have hd2_le : p₂ + q * (1 - p₂) ≤ q := by nlinarith
  have hqpos : 0 < q := by linarith
  have hident :
      p₂ / (p₂ + q * (1 - p₂)) - p₁ / (p₁ + q * (1 - p₁)) =
        q * (p₂ - p₁) / ((p₂ + q * (1 - p₂)) * (p₁ + q * (1 - p₁))) := by
    field_simp [hd1_pos.ne', hd2_pos.ne']
    ring
  rw [hident, div_le_div_iff₀ hqpos (mul_pos hd2_pos hd1_pos)]
  have hprod_le : (p₂ + q * (1 - p₂)) * (p₁ + q * (1 - p₁)) ≤ q * q :=
    mul_le_mul hd2_le hd1_le hd1_pos.le hqpos.le
  have hdiff : 0 ≤ p₂ - p₁ := sub_nonneg.mpr hp₁2
  nlinarith

/-- Single-edge lower bound is at most `p` for `0 < p < 1`, `q ≥ 1`. -/
lemma singleEdgeLB_le_self {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    singleEdgeLB p q ≤ p := by
  unfold singleEdgeLB
  have hd : 1 ≤ p + q * (1 - p) := by nlinarith
  exact div_le_self hp0.le hd

/-- For `0 < p < 1` and `q ≥ 1`, `0 ≤ singleEdgeLB p q ≤ 1`. -/
lemma singleEdgeLB_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    0 ≤ singleEdgeLB p q := by
  unfold singleEdgeLB
  exact div_nonneg hp0.le (by nlinarith)

/-- Finite-volume FK distribution conditioned on fixing the edges in `A ⊆ E` to agree with `ξ`. -/
noncomputable def fkCondDist {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (A : Finset E) (ξ : E → Bool) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) : FinDist (E → Bool) where
  p := fun ω =>
    (if ∀ e ∈ A, ω e = ξ e then fkWeight ends p q ω else 0) /
      ∑ ω' : E → Bool, (if ∀ e ∈ A, ω' e = ξ e then fkWeight ends p q ω' else 0)
  nonneg := fun ω => div_nonneg
    (by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω).le; exact le_rfl])
    (Finset.sum_nonneg fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω').le; exact le_rfl])
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hZ : 0 < ∑ ω' : E → Bool, (if ∀ e ∈ A, ω' e = ξ e then fkWeight ends p q ω' else 0) := by
      have hξ := Finset.single_le_sum
        (f := fun ω' => if ∀ e ∈ A, ω' e = ξ e then fkWeight ends p q ω' else 0)
        (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω').le; exact le_rfl])
        (Finset.mem_univ ξ)
      simp only [implies_true, ↓reduceIte] at hξ
      exact lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq ξ) hξ
    exact div_self hZ.ne'

/-- When `A = ∅`, `fkCondDist` equals `fkDist`. -/
lemma fkCondDist_empty {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (ξ : E → Bool) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    fkCondDist ends ∅ ξ p q hp0 hp1 hq = fkDist ends p q hp0 hp1 hq := by
  unfold fkCondDist fkDist
  congr 1
  funext ω
  simp

/-- **Holley Condition for Conditioned FK Measures**:
    if `p₁ ≤ p₂`, `q ≥ 1`, and `∀ e ∈ A, ξ₁ e ≤ ξ₂ e`, then
    `HolleyCond (fkCondDist ends A ξ₂ p₂ q) (fkCondDist ends A ξ₁ p₁ q)`. -/
theorem fkCondDist_holley_cond {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (A : Finset E) {ξ₁ ξ₂ : E → Bool}
    (hξ : ∀ e ∈ A, ξ₁ e ≤ ξ₂ e)
    {p₁ p₂ q : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    HolleyCond
      (fkCondDist ends A ξ₂ p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
      (fkCondDist ends A ξ₁ p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)) := by
  intro ω₁ ω₂
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le hp₁0 hp₁2
  have hp₁1 : p₁ < 1 := lt_of_le_of_lt hp₁2 hp₂1
  have hq0 : 0 < q := by linarith
  dsimp [fkCondDist]
  set Z₂ := ∑ ω' : E → Bool, (if ∀ e ∈ A, ω' e = ξ₂ e then fkWeight ends p₂ q ω' else 0)
  set Z₁ := ∑ ω' : E → Bool, (if ∀ e ∈ A, ω' e = ξ₁ e then fkWeight ends p₁ q ω' else 0)
  have hZ₂ : 0 < Z₂ := by
    have h := Finset.single_le_sum
      (f := fun ω' => if ∀ e ∈ A, ω' e = ξ₂ e then fkWeight ends p₂ q ω' else 0)
      (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp₂0 hp₂1 hq0 ω').le; exact le_rfl])
      (Finset.mem_univ ξ₂)
    simp only [implies_true, ↓reduceIte] at h
    exact lt_of_lt_of_le (fkWeight_pos ends hp₂0 hp₂1 hq0 ξ₂) h
  have hZ₁ : 0 < Z₁ := by
    have h := Finset.single_le_sum
      (f := fun ω' => if ∀ e ∈ A, ω' e = ξ₁ e then fkWeight ends p₁ q ω' else 0)
      (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp₁0 hp₁1 hq0 ω').le; exact le_rfl])
      (Finset.mem_univ ξ₁)
    simp only [implies_true, ↓reduceIte] at h
    exact lt_of_lt_of_le (fkWeight_pos ends hp₁0 hp₁1 hq0 ξ₁) h
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos hZ₂ hZ₁).le
  by_cases h1 : ∀ e ∈ A, ω₁ e = ξ₂ e
  · by_cases h2 : ∀ e ∈ A, ω₂ e = ξ₁ e
    · have hsup : ∀ e ∈ A, (ω₁ e || ω₂ e) = ξ₂ e := fun e he => by
        rw [h1 e he, h2 e he]
        have hle := hξ e he
        cases hξ1 : ξ₁ e <;> cases hξ2 : ξ₂ e
        · simp
        · simp
        · rw [hξ1, hξ2] at hle; exact absurd hle (by decide)
        · simp
      have hinf : ∀ e ∈ A, (ω₁ e && ω₂ e) = ξ₁ e := fun e he => by
        rw [h1 e he, h2 e he]
        have hle := hξ e he
        cases hξ1 : ξ₁ e <;> cases hξ2 : ξ₂ e
        · simp
        · simp
        · rw [hξ1, hξ2] at hle; exact absurd hle (by decide)
        · simp
      rw [if_pos h1, if_pos h2, if_pos hsup, if_pos hinf]
      have hfull := fk_holley_cond ends hp₁0 hp₁2 hp₂1 hq ω₁ ω₂
      dsimp [fkDist] at hfull
      set W₂ := ∑ ω' : E → Bool, fkWeight ends p₂ q ω'
      set W₁ := ∑ ω' : E → Bool, fkWeight ends p₁ q ω'
      have hW₂ : 0 < W₂ := lt_of_lt_of_le (fkWeight_pos ends hp₂0 hp₂1 hq0 (fun _ => false))
        (Finset.single_le_sum (f := fun ω' => fkWeight ends p₂ q ω')
          (fun ω' _ => (fkWeight_pos ends hp₂0 hp₂1 hq0 ω').le) (Finset.mem_univ _))
      have hW₁ : 0 < W₁ := lt_of_lt_of_le (fkWeight_pos ends hp₁0 hp₁1 hq0 (fun _ => false))
        (Finset.single_le_sum (f := fun ω' => fkWeight ends p₁ q ω')
          (fun ω' _ => (fkWeight_pos ends hp₁0 hp₁1 hq0 ω').le) (Finset.mem_univ _))
      rw [div_mul_div_comm, div_mul_div_comm] at hfull
      exact (div_le_div_iff_of_pos_right (mul_pos hW₂ hW₁)).mp hfull
    · simp only [h2, ↓reduceIte, mul_zero]
      exact mul_nonneg
        (by split_ifs <;> [exact (fkWeight_pos ends hp₂0 hp₂1 hq0 _).le; exact le_rfl])
        (by split_ifs <;> [exact (fkWeight_pos ends hp₁0 hp₁1 hq0 _).le; exact le_rfl])
  · simp only [h1, ↓reduceIte, zero_mul]
    exact mul_nonneg
      (by split_ifs <;> [exact (fkWeight_pos ends hp₂0 hp₂1 hq0 _).le; exact le_rfl])
      (by split_ifs <;> [exact (fkWeight_pos ends hp₁0 hp₁1 hq0 _).le; exact le_rfl])

open Classical in
/-- Helper: single-edge probability under `fkCondDist ends A ξ p q` for `e ∉ A`
    equals the expectation of the conditional probability given all edges outside `e`. -/
private lemma fkCondDist_edge_prob_eq_expect_cond {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (A : Finset E) (ξ : E → Bool) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) {e : E} (he : e ∉ A) :
    let μ := fkCondDist ends A ξ p q hp0 hp1 hq
    μ.expect (fun ω => if ω e then 1 else 0) =
      μ.expect (fun ω =>
        if (openGraph ends (closeEdge ω e)).Reachable (ends e).1 (ends e).2 then p
        else singleEdgeLB p q) := by
  intro μ
  unfold FinDist.expect
  -- Pair every configuration `ω` with its flipped partner at `e`
  set Z := ∑ ω' : E → Bool, (if ∀ e' ∈ A, ω' e' = ξ e' then fkWeight ends p q ω' else 0)
  have hZ : 0 < Z := by
    have h := Finset.single_le_sum
      (f := fun ω' => if ∀ e' ∈ A, ω' e' = ξ e' then fkWeight ends p q ω' else 0)
      (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω').le; exact le_rfl])
      (Finset.mem_univ ξ)
    simp only [implies_true, ↓reduceIte] at h
    exact lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq ξ) h
  -- Split both sums over `ω e = false` vs `ω e = true` via the bijection `openEdge · e`
  have hsplit : ∀ g : (E → Bool) → ℝ,
      ∑ ω : E → Bool, g ω =
        ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ω e = false), (g ω + g (openEdge ω e)) := by
    intro g
    rw [Finset.sum_add_distrib]
    have hpart : (Finset.univ : Finset (E → Bool)) =
        Finset.univ.filter (fun ω => ω e = false) ∪ Finset.univ.filter (fun ω => ω e = true) := by
      ext ω; simp [Bool.eq_false_or_eq_true]
    have hdisj : Disjoint (Finset.univ.filter (fun ω : E → Bool => ω e = false))
        (Finset.univ.filter (fun ω : E → Bool => ω e = true)) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; exact Bool.false_ne_true h2'
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    congr 1
    symm
    refine Finset.sum_bij (fun ω _ => openEdge ω e) ?_ ?_ ?_ ?_
    · intro ω _
      simp [openEdge]
    · intro ω₁ h₁ ω₂ h₂ heq
      funext e'
      by_cases he' : e' = e
      · rw [he', (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
      · have := congrFun heq e'
        simpa [openEdge, he'] using this
    · intro ω hω
      refine ⟨closeEdge ω e, by simp [closeEdge], ?_⟩
      funext e'
      by_cases he' : e' = e
      · rw [he', (Finset.mem_filter.mp hω).2]; simp [openEdge]
      · simp [openEdge, closeEdge, he']
    · intro ω _; rfl
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have hωe : ω e = false := (Finset.mem_filter.mp hω).2
  have hclose_eq : closeEdge ω e = ω := by
    funext e'
    by_cases he' : e' = e
    · subst he'; simp [closeEdge, hωe]
    · simp [closeEdge, he']
  have hclose_open : closeEdge (openEdge ω e) e = ω := by
    funext e'
    by_cases he' : e' = e
    · subst he'; simp [closeEdge, openEdge, hωe]
    · simp [closeEdge, openEdge, he']
  have hA_iff : (∀ e' ∈ A, openEdge ω e e' = ξ e') ↔ (∀ e' ∈ A, ω e' = ξ e') := by
    refine forall₂_congr fun e' he' => ?_
    have hne : e' ≠ e := fun h => he (h ▸ he')
    simp [openEdge, hne]
  by_cases hA : ∀ e' ∈ A, ω e' = ξ e'
  · have hA1 : ∀ e' ∈ A, openEdge ω e e' = ξ e' := hA_iff.mpr hA
    have hcond := fk_single_edge_cond_prob ends hp0 hp1 hq ω e
    dsimp only at hcond
    dsimp only
    rw [hclose_eq] at hcond ⊢
    rw [hclose_open]
    set c := if (openGraph ends ω).Reachable (ends e).1 (ends e).2 then p else singleEdgeLB p q
    set w0 := fkWeight ends p q ω
    set w1 := fkWeight ends p q (openEdge ω e)
    have hw01 : 0 < w1 + w0 := add_pos (fkWeight_pos ends hp0 hp1 hq _) (fkWeight_pos ends hp0 hp1 hq _)
    have hw1_eq : w1 = c * (w1 + w0) := by
      have := (div_eq_iff hw01.ne').mp hcond
      linarith
    have hopen_e : openEdge ω e e = true := by simp [openEdge]
    change (if ∀ e' ∈ A, ω e' = ξ e' then fkWeight ends p q ω else 0) / Z * (if ω e = true then 1 else 0) +
        (if ∀ e' ∈ A, openEdge ω e e' = ξ e' then fkWeight ends p q (openEdge ω e) else 0) / Z *
          (if openEdge ω e e = true then 1 else 0) =
      (if ∀ e' ∈ A, ω e' = ξ e' then fkWeight ends p q ω else 0) / Z * c +
        (if ∀ e' ∈ A, openEdge ω e e' = ξ e' then fkWeight ends p q (openEdge ω e) else 0) / Z * c
    rw [if_pos hA, if_pos hA1, hωe, hopen_e]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
    change w1 / Z = w0 / Z * c + w1 / Z * c
    field_simp [hZ.ne']
    linarith [hw1_eq]
  · have hA1 : ¬ ∀ e' ∈ A, openEdge ω e e' = ξ e' := fun h => hA (hA_iff.mp h)
    dsimp [μ, fkCondDist]
    simp [hA, hA1]

/-- **Single-Edge Sprinkling Gap under Conditioned FK Measures**:
    for `0 < p₁ ≤ p₂ < 1`, `q ≥ 1`, `0 ≤ ε ≤ (p₂ - p₁) / q`, `∀ e ∈ A, ξ₁ e ≤ ξ₂ e`, and `e ∉ A`:
    `a + (1 - a) * ε ≤ b`, where `a = P_{fkCond(A,ξ₁,p₁)}(e open)` and `b = P_{fkCond(A,ξ₂,p₂)}(e open)`. -/
theorem fkCondDist_edge_sprinkling_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (A : Finset E) {ξ₁ ξ₂ : E → Bool}
    (hξ : ∀ e' ∈ A, ξ₁ e' ≤ ξ₂ e')
    {p₁ p₂ q ε : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (hε0 : 0 ≤ ε) (hε : ε ≤ (p₂ - p₁) / q) {e : E} (he : e ∉ A) :
    let μ₁ := fkCondDist ends A ξ₁ p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)
    let μ₂ := fkCondDist ends A ξ₂ p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith)
    let a := μ₁.expect (fun ω => if ω e then 1 else 0)
    let b := μ₂.expect (fun ω => if ω e then 1 else 0)
    a + (1 - a) * ε ≤ b := by
  classical
  intro μ₁ μ₂ a b
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le hp₁0 hp₁2
  have hp₁1 : p₁ < 1 := lt_of_le_of_lt hp₁2 hp₂1
  have hq0 : 0 < q := by linarith
  -- Express `a` and `b` via `fkCondDist_edge_prob_eq_expect_cond`
  let c₁ : (E → Bool) → ℝ := fun ω =>
    if (openGraph ends (closeEdge ω e)).Reachable (ends e).1 (ends e).2 then p₁ else singleEdgeLB p₁ q
  let c₂ : (E → Bool) → ℝ := fun ω =>
    if (openGraph ends (closeEdge ω e)).Reachable (ends e).1 (ends e).2 then p₂ else singleEdgeLB p₂ q
  have ha_eq : a = μ₁.expect c₁ := fkCondDist_edge_prob_eq_expect_cond ends A ξ₁ hp₁0 hp₁1 hq0 he
  have hb_eq : b = μ₂.expect c₂ := fkCondDist_edge_prob_eq_expect_cond ends A ξ₂ hp₂0 hp₂1 hq0 he
  -- Step 1: pointwise `c₁ ω + (1 - c₁ ω) * ε ≤ c₂ ω`
  have hpt : ∀ ω : E → Bool, c₁ ω + (1 - c₁ ω) * ε ≤ c₂ ω := by
    intro ω
    dsimp [c₁, c₂]
    split_ifs
    · have hgap : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
      exact sec_8_sprinkling_coupling p₁ p₂ p₁ p₂ q ε hp₁0.le hp₁1.le hε0 hε (by linarith)
    · have hgap := singleEdgeLB_sub_ge hp₁0 hp₁2 hp₂1 hq
      have hr0 := singleEdgeLB_nonneg hp₁0 hp₁1 hq
      have hr1 : singleEdgeLB p₁ q ≤ 1 := le_trans (singleEdgeLB_le_self hp₁0 hp₁1 hq) hp₁1.le
      exact sec_8_sprinkling_coupling (singleEdgeLB p₁ q) (singleEdgeLB p₂ q) p₁ p₂ q ε
        hr0 hr1 hε0 hε (by linarith)
  -- Step 2: `c₂` is increasing on `E → Bool`
  have hc₂_inc : IsIncreasing c₂ := by
    intro ω₁ ω₂ hle
    dsimp [c₂]
    have hclose_le : closeEdge ω₁ e ≤ closeEdge ω₂ e := fun e' => by
      by_cases he' : e' = e
      · subst he'; simp [closeEdge]
      · simp [closeEdge, he']; exact hle e'
    have hreach_mono : (openGraph ends (closeEdge ω₁ e)).Reachable (ends e).1 (ends e).2 →
        (openGraph ends (closeEdge ω₂ e)).Reachable (ends e).1 (ends e).2 := by
      intro hr
      let hhom : openGraph ends (closeEdge ω₁ e) →g openGraph ends (closeEdge ω₂ e) :=
        { toFun := id
          map_rel' := by
            intro u v ⟨hne, e', he', hpair⟩
            refine ⟨hne, e', ?_, hpair⟩
            have h := hclose_le e'; rw [he'] at h; cases h2 : closeEdge ω₂ e e' with
            | false => rw [h2] at h; exact absurd h (by decide : ¬ ((true : Bool) ≤ false))
            | true => rfl }
      change (openGraph ends (closeEdge ω₂ e)).Reachable (hhom (ends e).1) (hhom (ends e).2)
      exact hr.map hhom
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (hreach_mono h1))
    · exact singleEdgeLB_le_self hp₂0 hp₂1 hq
    · exact le_rfl
  -- Step 3: `μ₁.expect c₂ ≤ μ₂.expect c₂` by Holley's theorem on `fkCondDist`
  have hdom := holley_theorem μ₂ μ₁ (fkCondDist_holley_cond ends A hξ hp₁0 hp₁2 hp₂1 hq)
  have h2 : μ₁.expect c₂ ≤ b := by rw [hb_eq]; exact hdom c₂ hc₂_inc
  -- Combine Steps 1 & 3 using linearity of `μ₁.expect`
  have hlin : a + (1 - a) * ε = μ₁.expect (fun ω => c₁ ω + (1 - c₁ ω) * ε) := by
    rw [ha_eq]
    unfold FinDist.expect
    have h1 : (∑ ω : E → Bool, μ₁.p ω * (c₁ ω + (1 - c₁ ω) * ε)) =
        (∑ ω : E → Bool, μ₁.p ω * c₁ ω) +
          (∑ ω : E → Bool, μ₁.p ω) * ε - (∑ ω : E → Bool, μ₁.p ω * c₁ ω) * ε := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, μ₁.sum_eq_one]
    ring
  rw [hlin]
  refine le_trans ?_ h2
  unfold FinDist.expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (μ₁.nonneg ω)

/-- Product Bernoulli(`ε`) weight on edges outside `A` (edges in `A` are forced `false`). -/
noncomputable def bernoulliOnWeight {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (ε : ℝ) (η : E → Bool) : ℝ :=
  if ∀ e ∈ A, η e = false then
    ∏ e ∈ Finset.univ \ A, if η e then ε else 1 - ε
  else 0

lemma bernoulliOnWeight_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (η : E → Bool) :
    0 ≤ bernoulliOnWeight A ε η := by
  unfold bernoulliOnWeight
  split_ifs
  · exact Finset.prod_nonneg fun e _ => by cases η e <;> simp <;> linarith
  · exact le_rfl

lemma sum_bernoulliOnWeight {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (ε : ℝ) :
    ∑ η : E → Bool, bernoulliOnWeight A ε η = 1 := by
  -- Induction on `(Finset.univ \ A).card`
  suffices ∀ n : ℕ, ∀ B : Finset E, (Finset.univ \ B).card = n →
      ∑ η : E → Bool, bernoulliOnWeight B ε η = 1 from this _ A rfl
  intro n
  induction n with
  | zero =>
    intro B hcard
    have hB : B = Finset.univ := by
      ext e; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : e ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩
      have hne := Finset.card_pos.mpr ⟨e, this⟩
      omega
    subst hB
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [bernoulliOnWeight]
    · intro η _ hne
      unfold bernoulliOnWeight
      have hnot : ¬ ∀ e ∈ (Finset.univ : Finset E), η e = false := by
        intro h; apply hne; funext e; exact h e (Finset.mem_univ e)
      rw [if_neg hnot]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ k ih =>
    intro B hcard
    have hnonempty : (Finset.univ \ B).Nonempty := Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨e, he_sdiff⟩
    have heB : e ∉ B := (Finset.mem_sdiff.mp he_sdiff).2
    let B' := insert e B
    have hcard' : (Finset.univ \ B').card = k := by
      have hsub : Finset.univ \ B' = (Finset.univ \ B).erase e := by
        ext x; simp [B', Finset.mem_sdiff, Finset.mem_erase, and_comm, not_or]
      rw [hsub, Finset.card_erase_of_mem he_sdiff, hcard]; omega
    -- Split sum by `η e = false` vs `η e = true`
    have hsplit : ∑ η : E → Bool, bernoulliOnWeight B ε η =
        ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = false),
          (bernoulliOnWeight B ε η + bernoulliOnWeight B ε (openEdge η e)) := by
      rw [Finset.sum_add_distrib]
      have hpart : (Finset.univ : Finset (E → Bool)) =
          Finset.univ.filter (fun η => η e = false) ∪ Finset.univ.filter (fun η => η e = true) := by
        ext η; simp [Bool.eq_false_or_eq_true]
      have hdisj : Disjoint (Finset.univ.filter (fun η : E → Bool => η e = false))
          (Finset.univ.filter (fun η : E → Bool => η e = true)) := by
        rw [Finset.disjoint_left]
        intro η h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; exact Bool.false_ne_true h2'
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
      congr 1
      symm
      refine Finset.sum_bij (fun η _ => openEdge η e) ?_ ?_ ?_ ?_
      · intro η _; simp [openEdge]
      · intro η₁ h₁ η₂ h₂ heq
        funext e'
        by_cases he' : e' = e
        · rw [he', (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
        · have := congrFun heq e'; simpa [openEdge, he'] using this
      · intro η hη
        refine ⟨closeEdge η e, by simp [closeEdge], ?_⟩
        funext e'
        by_cases he' : e' = e
        · rw [he', (Finset.mem_filter.mp hη).2]; simp [openEdge]
        · simp [openEdge, closeEdge, he']
      · intro η _; rfl
    rw [hsplit]
    have hsum_eq : ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = false),
        (bernoulliOnWeight B ε η + bernoulliOnWeight B ε (openEdge η e)) =
        ∑ η : E → Bool, bernoulliOnWeight B' ε η := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hηe : η e = false
      · simp only [hηe, ↓reduceIte]
        have hB'_iff : (∀ x ∈ B', η x = false) ↔ (∀ x ∈ B, η x = false) := by
          simp [B', hηe]
        have hopenB : (∀ x ∈ B, openEdge η e x = false) ↔ (∀ x ∈ B, η x = false) := by
          refine forall₂_congr fun x hx => ?_
          have hne : x ≠ e := fun h => heB (h ▸ hx)
          simp [openEdge, hne]
        unfold bernoulliOnWeight
        by_cases hB0 : ∀ x ∈ B, η x = false
        · have hB'0 : ∀ x ∈ B', η x = false := hB'_iff.mpr hB0
          have hopen0 : ∀ x ∈ B, openEdge η e x = false := hopenB.mpr hB0
          rw [if_pos hB0, if_pos hopen0, if_pos hB'0]
          have hsub : Finset.univ \ B' = (Finset.univ \ B).erase e := by
            ext x; simp [B', Finset.mem_sdiff, Finset.mem_erase, and_comm, not_or]
          rw [← Finset.mul_prod_erase (Finset.univ \ B) _ he_sdiff,
              ← Finset.mul_prod_erase (Finset.univ \ B) _ he_sdiff, hsub]
          have hprod_eq : ∏ x ∈ (Finset.univ \ B).erase e, (if openEdge η e x then ε else 1 - ε) =
              ∏ x ∈ (Finset.univ \ B).erase e, (if η x then ε else 1 - ε) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ e := (Finset.mem_erase.mp hx).1
            simp [openEdge, hne]
          rw [hprod_eq, hηe]
          have hopen_e : openEdge η e e = true := by simp [openEdge]
          rw [hopen_e]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · have hB'0 : ¬ ∀ x ∈ B', η x = false := fun h => hB0 (hB'_iff.mp h)
          have hopen0 : ¬ ∀ x ∈ B, openEdge η e x = false := fun h => hB0 (hopenB.mp h)
          simp [hB0, hB'0, hopen0]
      · simp only [hηe, ↓reduceIte]
        unfold bernoulliOnWeight
        have : ¬ ∀ x ∈ B', η x = false := fun h => hηe (h e (Finset.mem_insert_self e B))
        simp [this]
    rw [hsum_eq]
    exact ih B' hcard'

/-- Exact Bernoulli(`ε`) sprinkling of a finite distribution `μ : FinDist (E → Bool)`
    on edges outside `A`: the pushforward of `ω ⊔ η` where `ω ~ μ` and `η ~ bernoulliOn A ε`. -/
noncomputable def sprinkleOn {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (μ : FinDist (E → Bool)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    FinDist (E → Bool) where
  p := fun τ => ∑ ω : E → Bool, ∑ η : E → Bool,
    if ω ⊔ η = τ then μ.p ω * bernoulliOnWeight A ε η else 0
  nonneg := fun τ => Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun η _ => by
    split_ifs
    · exact mul_nonneg (μ.nonneg ω) (bernoulliOnWeight_nonneg A hε0 hε1 η)
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hswap : ∀ ω : E → Bool,
        (∑ τ : E → Bool, ∑ η : E → Bool, if ω ⊔ η = τ then μ.p ω * bernoulliOnWeight A ε η else 0) =
          ∑ η : E → Bool, ∑ τ : E → Bool, if ω ⊔ η = τ then μ.p ω * bernoulliOnWeight A ε η else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    have hinner : ∀ ω η : E → Bool,
        (∑ τ : E → Bool, if ω ⊔ η = τ then μ.p ω * bernoulliOnWeight A ε η else 0) =
          μ.p ω * bernoulliOnWeight A ε η := fun ω η => by
      rw [Finset.sum_ite_eq Finset.univ (ω ⊔ η)]
      simp
    simp_rw [hinner, ← Finset.mul_sum, sum_bernoulliOnWeight, mul_one, μ.sum_eq_one]

/-- Full Bernoulli(`ε`) sprinkling of `μ` on all edges `E`. -/
noncomputable def sprinkleDist {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : FinDist (E → Bool) :=
  sprinkleOn ∅ μ ε hε0 hε1

/-- Expectation identity for `sprinkleOn`:
    `(sprinkleOn A μ ε).expect f = ∑ ω, ∑ η, μ.p ω * bernoulliOnWeight A ε η * f (ω ⊔ η)`. -/
lemma sprinkleOn_expect {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (μ : FinDist (E → Bool)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (f : (E → Bool) → ℝ) :
    (sprinkleOn A μ ε hε0 hε1).expect f =
      ∑ ω : E → Bool, ∑ η : E → Bool, μ.p ω * bernoulliOnWeight A ε η * f (ω ⊔ η) := by
  unfold FinDist.expect sprinkleOn
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  have h : (∑ τ : E → Bool, (if ω ⊔ η = τ then μ.p ω * bernoulliOnWeight A ε η else 0) * f τ) =
      ∑ τ : E → Bool, if ω ⊔ η = τ then μ.p ω * bernoulliOnWeight A ε η * f τ else 0 := by
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [h, Finset.sum_ite_eq Finset.univ (ω ⊔ η)]
  simp

/-- Conditioning decomposition of `fkCondDist ends A ξ p q` at an unfixed edge `e ∉ A`:
    for any observable `g : (E → Bool) → ℝ`,
    `E_{A, ξ}[g] = a * E_{A ∪ {e}, openEdge ξ e}[g] + (1 - a) * E_{A ∪ {e}, closeEdge ξ e}[g]`,
    where `a = P_{A, ξ}(e open)`. -/
private lemma fkCondDist_expect_decomp {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (A : Finset E) (ξ : E → Bool) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) {e : E} (he : e ∉ A)
    (g : (E → Bool) → ℝ) :
    let μ := fkCondDist ends A ξ p q hp0 hp1 hq
    let a := μ.expect (fun ω => if ω e then 1 else 0)
    let μ₁ := fkCondDist ends (insert e A) (openEdge ξ e) p q hp0 hp1 hq
    let μ₀ := fkCondDist ends (insert e A) (closeEdge ξ e) p q hp0 hp1 hq
    μ.expect g = a * μ₁.expect g + (1 - a) * μ₀.expect g := by
  intro μ a μ₁ μ₀
  set Z := ∑ ω' : E → Bool, (if ∀ x ∈ A, ω' x = ξ x then fkWeight ends p q ω' else 0)
  set Z₁ := ∑ ω' : E → Bool, (if ∀ x ∈ insert e A, ω' x = openEdge ξ e x then fkWeight ends p q ω' else 0)
  set Z₀ := ∑ ω' : E → Bool, (if ∀ x ∈ insert e A, ω' x = closeEdge ξ e x then fkWeight ends p q ω' else 0)
  have hZ : 0 < Z := by
    have h := Finset.single_le_sum
      (f := fun ω' => if ∀ x ∈ A, ω' x = ξ x then fkWeight ends p q ω' else 0)
      (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω').le; exact le_rfl])
      (Finset.mem_univ ξ)
    simp only [implies_true, ↓reduceIte] at h
    exact lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq ξ) h
  have hZ₁ : 0 < Z₁ := by
    have h := Finset.single_le_sum
      (f := fun ω' => if ∀ x ∈ insert e A, ω' x = openEdge ξ e x then fkWeight ends p q ω' else 0)
      (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω').le; exact le_rfl])
      (Finset.mem_univ (openEdge ξ e))
    simp only [implies_true, ↓reduceIte] at h
    exact lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq _) h
  have hZ₀ : 0 < Z₀ := by
    have h := Finset.single_le_sum
      (f := fun ω' => if ∀ x ∈ insert e A, ω' x = closeEdge ξ e x then fkWeight ends p q ω' else 0)
      (fun ω' _ => by split_ifs <;> [exact (fkWeight_pos ends hp0 hp1 hq ω').le; exact le_rfl])
      (Finset.mem_univ (closeEdge ξ e))
    simp only [implies_true, ↓reduceIte] at h
    exact lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq _) h
  have hcond1 : ∀ ω : E → Bool,
      (∀ x ∈ insert e A, ω x = openEdge ξ e x) ↔ (ω e = true ∧ ∀ x ∈ A, ω x = ξ x) := fun ω => by
    constructor
    · intro h
      refine ⟨by simpa [openEdge] using h e (Finset.mem_insert_self e A), fun x hx => ?_⟩
      have hne : x ≠ e := fun hxe => he (hxe ▸ hx)
      simpa [openEdge, hne] using h x (Finset.mem_insert_of_mem hx)
    · rintro ⟨hωe, hA⟩ x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [openEdge, hωe]
      · have hne : x ≠ e := fun hxe => he (hxe ▸ hxA)
        simp [openEdge, hne, hA x hxA]
  have hcond0 : ∀ ω : E → Bool,
      (∀ x ∈ insert e A, ω x = closeEdge ξ e x) ↔ (ω e = false ∧ ∀ x ∈ A, ω x = ξ x) := fun ω => by
    constructor
    · intro h
      refine ⟨by simpa [closeEdge] using h e (Finset.mem_insert_self e A), fun x hx => ?_⟩
      have hne : x ≠ e := fun hxe => he (hxe ▸ hx)
      simpa [closeEdge, hne] using h x (Finset.mem_insert_of_mem hx)
    · rintro ⟨hωe, hA⟩ x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [closeEdge, hωe]
      · have hne : x ≠ e := fun hxe => he (hxe ▸ hxA)
        simp [closeEdge, hne, hA x hxA]
  have hZ_sum : Z = Z₁ + Z₀ := by
    dsimp [Z, Z₁, Z₀]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hcond1, hcond0]
    cases hωe : ω e <;> by_cases hA : ∀ x ∈ A, ω x = ξ x <;> simp [hωe, hA, Z]
  have ha_eq : a = Z₁ / Z := by
    dsimp [a, μ, FinDist.expect, fkCondDist, Z₁, Z]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hcond1]
    cases hωe : ω e <;> by_cases hA : ∀ x ∈ A, ω x = ξ x <;> simp [hωe, hA, Z]
  have h1a_eq : 1 - a = Z₀ / Z := by
    rw [ha_eq]
    have : Z₁ / Z + Z₀ / Z = 1 := by rw [← add_div, ← hZ_sum, div_self hZ.ne']
    linarith
  rw [h1a_eq, ha_eq]
  unfold FinDist.expect
  dsimp [μ, μ₁, μ₀, fkCondDist]
  have hmul1 : Z₁ / Z * ∑ ω : E → Bool,
      (if ∀ x ∈ insert e A, ω x = openEdge ξ e x then fkWeight ends p q ω else 0) / Z₁ * g ω =
      ∑ ω : E → Bool,
        (if ∀ x ∈ insert e A, ω x = openEdge ξ e x then fkWeight ends p q ω else 0) / Z * g ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · field_simp [hZ.ne', hZ₁.ne']
    · simp
  have hmul0 : Z₀ / Z * ∑ ω : E → Bool,
      (if ∀ x ∈ insert e A, ω x = closeEdge ξ e x then fkWeight ends p q ω else 0) / Z₀ * g ω =
      ∑ ω : E → Bool,
        (if ∀ x ∈ insert e A, ω x = closeEdge ξ e x then fkWeight ends p q ω else 0) / Z * g ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · field_simp [hZ.ne', hZ₀.ne']
    · simp
  rw [hmul1, hmul0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [hcond1, hcond0]
  cases hωe : ω e <;> by_cases hA : ∀ x ∈ A, ω x = ξ x <;> simp [hωe, hA, Z]

/-- Inductive core for finite-volume sprinkling stochastic dominance:
    for ANY `A ⊆ E`, `∀ e ∈ A, ξ₁ e ≤ ξ₂ e`, `0 < p₁ ≤ p₂ < 1`, `q ≥ 1`, `0 ≤ ε ≤ (p₂ - p₁) / q`,
    and ANY increasing observable `f : (E → Bool) → ℝ`:
    `(sprinkleOn A (fkCondDist ends A ξ₁ p₁ q) ε).expect f ≤ (fkCondDist ends A ξ₂ p₂ q).expect f`. -/
private theorem fkCondDist_sprinkleOn_expect_le {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p₁ p₂ q ε : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (hε0 : 0 ≤ ε) (hε : ε ≤ (p₂ - p₁) / q) :
    have hε1 : ε ≤ 1 := by
      have : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
      linarith
    ∀ (n : ℕ) (A : Finset E), (Finset.univ \ A).card = n →
      ∀ (ξ₁ ξ₂ : E → Bool), (∀ e ∈ A, ξ₁ e ≤ ξ₂ e) →
      ∀ (f : (E → Bool) → ℝ), IsIncreasing f →
        (sprinkleOn A (fkCondDist ends A ξ₁ p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)) ε hε0 hε1).expect f ≤
          (fkCondDist ends A ξ₂ p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith)).expect f := by
  intro hε1 n
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le hp₁0 hp₁2
  have hp₁1 : p₁ < 1 := lt_of_le_of_lt hp₁2 hp₂1
  have hq0 : 0 < q := by linarith
  induction n with
  | zero =>
    intro A hcard ξ₁ ξ₂ hξ f hf
    have hA : A = Finset.univ := by
      ext e; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hne := Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩⟩
      omega
    subst hA
    rw [sprinkleOn_expect]
    -- On `A = Finset.univ`, `fkCondDist` is point-mass at `ξ`, and `bernoulliOnWeight` is point-mass at `fun _ => false`
    have hdirac : ∀ (ξ : E → Bool) (p : ℝ) (hp0' : 0 < p) (hp1' : p < 1) (g : (E → Bool) → ℝ),
        (fkCondDist ends Finset.univ ξ p q hp0' hp1' hq0).expect g = g ξ := by
      intro ξ p hp0' hp1' g
      unfold FinDist.expect fkCondDist
      dsimp only
      have hZ : ∑ ω' : E → Bool, (if ∀ e ∈ (Finset.univ : Finset E), ω' e = ξ e then fkWeight ends p q ω' else 0) =
          fkWeight ends p q ξ := by
        rw [Finset.sum_eq_single ξ]
        · simp
        · intro ω' _ hne
          have hnot : ¬ ∀ e ∈ (Finset.univ : Finset E), ω' e = ξ e := by
            intro h; apply hne; funext e; exact h e (Finset.mem_univ e)
          rw [if_neg hnot]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hZ, Finset.sum_eq_single ξ]
      · simp [(fkWeight_pos ends hp0' hp1' hq0 ξ).ne']
      · intro ω' _ hne
        have hnot : ¬ ∀ e ∈ (Finset.univ : Finset E), ω' e = ξ e := by
          intro h; apply hne; funext e; exact h e (Finset.mem_univ e)
        rw [if_neg hnot]; simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hdirac ξ₂ p₂ hp₂0 hp₂1 f]
    have hinner : ∀ ω : E → Bool,
        (∑ η : E → Bool,
          (fkCondDist ends Finset.univ ξ₁ p₁ q hp₁0 hp₁1 hq0).p ω *
            bernoulliOnWeight Finset.univ ε η * f (ω ⊔ η)) =
        (fkCondDist ends Finset.univ ξ₁ p₁ q hp₁0 hp₁1 hq0).p ω * f ω := by
      intro ω
      rw [Finset.sum_eq_single (fun _ => false)]
      · have hsup : ω ⊔ (fun _ => false) = ω := by funext e; simp
        simp [bernoulliOnWeight, hsup]
      · intro η _ hne
        unfold bernoulliOnWeight
        have hnot : ¬ ∀ e ∈ (Finset.univ : Finset E), η e = false := by
          intro h; apply hne; funext e; exact h e (Finset.mem_univ e)
        rw [if_neg hnot]; simp
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hinner]
    change (fkCondDist ends Finset.univ ξ₁ p₁ q hp₁0 hp₁1 hq0).expect f ≤ f ξ₂
    rw [hdirac ξ₁ p₁ hp₁0 hp₁1 f]
    exact hf ξ₁ ξ₂ (fun e => hξ e (Finset.mem_univ e))
  | succ k ih =>
    intro A hcard ξ₁ ξ₂ hξ f hf
    have hnonempty : (Finset.univ \ A).Nonempty := Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨e, he_sdiff⟩
    have heA : e ∉ A := (Finset.mem_sdiff.mp he_sdiff).2
    let A' := insert e A
    have hcard' : (Finset.univ \ A').card = k := by
      have hsub : Finset.univ \ A' = (Finset.univ \ A).erase e := by
        ext x; simp [A', Finset.mem_sdiff, Finset.mem_erase, and_comm, not_or]
      rw [hsub, Finset.card_erase_of_mem he_sdiff, hcard]; omega
    -- Rewrite LHS as `μ₁.expect (fun ω => ∑ η, bernoulliOnWeight A ε η * f (ω ⊔ η))`
    let μ₁ := fkCondDist ends A ξ₁ p₁ q hp₁0 hp₁1 hq0
    let μ₂ := fkCondDist ends A ξ₂ p₂ q hp₂0 hp₂1 hq0
    let a := μ₁.expect (fun ω => if ω e then 1 else 0)
    let b := μ₂.expect (fun ω => if ω e then 1 else 0)
    let g_spr : (E → Bool) → ℝ := fun ω => ∑ η : E → Bool, bernoulliOnWeight A ε η * f (ω ⊔ η)
    have hlhs_eq : (sprinkleOn A μ₁ ε hε0 hε1).expect f = μ₁.expect g_spr := by
      rw [sprinkleOn_expect]
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [g_spr]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hlhs_eq, fkCondDist_expect_decomp ends A ξ₁ hp₁0 hp₁1 hq0 heA g_spr,
        fkCondDist_expect_decomp ends A ξ₂ hp₂0 hp₂1 hq0 heA f]
    -- Split `g_spr ω` over `η e = false` vs `η e = true`
    have hgspr_split : ∀ ω : E → Bool,
        g_spr ω = (1 - ε) * (∑ η : E → Bool, bernoulliOnWeight A' ε η * f (ω ⊔ η)) +
          ε * (∑ η : E → Bool, bernoulliOnWeight A' ε η * f (openEdge (ω ⊔ η) e)) := by
      intro ω
      dsimp [g_spr]
      have hsplit_η : ∀ hfun : (E → Bool) → ℝ,
          ∑ η : E → Bool, hfun η =
            ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = false),
              (hfun η + hfun (openEdge η e)) := by
        intro hfun
        rw [Finset.sum_add_distrib]
        have hpart : (Finset.univ : Finset (E → Bool)) =
            Finset.univ.filter (fun η => η e = false) ∪ Finset.univ.filter (fun η => η e = true) := by
          ext η; simp [Bool.eq_false_or_eq_true]
        have hdisj : Disjoint (Finset.univ.filter (fun η : E → Bool => η e = false))
            (Finset.univ.filter (fun η : E → Bool => η e = true)) := by
          rw [Finset.disjoint_left]
          intro η h1 h2
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          rw [h1'] at h2'; exact Bool.false_ne_true h2'
        conv_lhs => rw [hpart, Finset.sum_union hdisj]
        congr 1
        symm
        refine Finset.sum_bij (fun η _ => openEdge η e) ?_ ?_ ?_ ?_
        · intro η _; simp [openEdge]
        · intro η₁ h₁ η₂ h₂ heq
          funext e'
          by_cases he' : e' = e
          · rw [he', (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
          · have := congrFun heq e'; simpa [openEdge, he'] using this
        · intro η hη
          refine ⟨closeEdge η e, by simp [closeEdge], ?_⟩
          funext e'
          by_cases he' : e' = e
          · rw [he', (Finset.mem_filter.mp hη).2]; simp [openEdge]
          · simp [openEdge, closeEdge, he']
        · intro η _; rfl
      rw [hsplit_η, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hηe : η e = false
      · simp only [hηe, ↓reduceIte]
        have hA'_iff : (∀ x ∈ A', η x = false) ↔ (∀ x ∈ A, η x = false) := by simp [A', hηe]
        have hopenA : (∀ x ∈ A, openEdge η e x = false) ↔ (∀ x ∈ A, η x = false) := by
          refine forall₂_congr fun x hx => ?_
          have hne : x ≠ e := fun h => heA (h ▸ hx)
          simp [openEdge, hne]
        unfold bernoulliOnWeight
        by_cases hA0 : ∀ x ∈ A, η x = false
        · have hA'0 : ∀ x ∈ A', η x = false := hA'_iff.mpr hA0
          have hopen0 : ∀ x ∈ A, openEdge η e x = false := hopenA.mpr hA0
          rw [if_pos hA0, if_pos hopen0, if_pos hA'0]
          have hsub : Finset.univ \ A' = (Finset.univ \ A).erase e := by
            ext x; simp [A', Finset.mem_sdiff, Finset.mem_erase, and_comm, not_or]
          rw [← Finset.mul_prod_erase (Finset.univ \ A) _ he_sdiff,
              ← Finset.mul_prod_erase (Finset.univ \ A) _ he_sdiff, hsub]
          have hprod_eq : ∏ x ∈ (Finset.univ \ A).erase e, (if openEdge η e x then ε else 1 - ε) =
              ∏ x ∈ (Finset.univ \ A).erase e, (if η x then ε else 1 - ε) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ e := (Finset.mem_erase.mp hx).1
            simp [openEdge, hne]
          have hsup_open : ω ⊔ openEdge η e = openEdge (ω ⊔ η) e := by
            funext x
            by_cases hx : x = e
            · subst hx; simp [openEdge]
            · simp [openEdge, hx]
          rw [hprod_eq, hηe, hsup_open]
          have hopen_e : openEdge η e e = true := by simp [openEdge]
          rw [hopen_e]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · have hA'0 : ¬ ∀ x ∈ A', η x = false := fun h => hA0 (hA'_iff.mp h)
          have hopen0 : ¬ ∀ x ∈ A, openEdge η e x = false := fun h => hA0 (hopenA.mp h)
          simp [hA0, hA'0, hopen0]
      · simp only [hηe, ↓reduceIte]
        unfold bernoulliOnWeight
        have : ¬ ∀ x ∈ A', η x = false := fun h => hηe (h e (Finset.mem_insert_self e A))
        simp [this]
    -- Apply `hgspr_split` on the `μ₁₁` (`e=true`) and `μ₁₀` (`e=false`) branches
    let μ₁₁ := fkCondDist ends A' (openEdge ξ₁ e) p₁ q hp₁0 hp₁1 hq0
    let μ₁₀ := fkCondDist ends A' (closeEdge ξ₁ e) p₁ q hp₁0 hp₁1 hq0
    let μ₂₁ := fkCondDist ends A' (openEdge ξ₂ e) p₂ q hp₂0 hp₂1 hq0
    let μ₂₀ := fkCondDist ends A' (closeEdge ξ₂ e) p₂ q hp₂0 hp₂1 hq0
    let f_open : (E → Bool) → ℝ := fun τ => f (openEdge τ e)
    have hf_open : IsIncreasing f_open := fun τ₁ τ₂ hle =>
      hf _ _ (fun x => by
        by_cases hx : x = e
        · subst hx; simp [openEdge]
        · simp [openEdge, hx]; exact hle x)
    -- Helper: for any `ν : FinDist (E → Bool)` and `g`, `ν.expect (fun ω => ∑ η, bernoulliOnWeight A' ε η * g (ω ⊔ η)) = (sprinkleOn A' ν ε).expect g`
    have hspr_eq : ∀ (ν : FinDist (E → Bool)) (g : (E → Bool) → ℝ),
        ν.expect (fun ω => ∑ η : E → Bool, bernoulliOnWeight A' ε η * g (ω ⊔ η)) =
          (sprinkleOn A' ν ε hε0 hε1).expect g := by
      intro ν g
      rw [sprinkleOn_expect]
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => by ring
    -- Branch 1 (`μ₁₁`): since `ω e = true` a.s., `openEdge (ω ⊔ η) e = ω ⊔ η`
    have hL1_eq : μ₁₁.expect g_spr = (sprinkleOn A' μ₁₁ ε hε0 hε1).expect f := by
      rw [← hspr_eq μ₁₁ f]
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hωA' : ∀ x ∈ A', ω x = openEdge ξ₁ e x
      · have hωe : ω e = true := by simpa [openEdge] using hωA' e (Finset.mem_insert_self e A)
        rw [hgspr_split ω]
        have hopen_id : ∀ η : E → Bool, openEdge (ω ⊔ η) e = ω ⊔ η := fun η => by
          funext x
          by_cases hx : x = e
          · subst hx; simp [openEdge, hωe]
          · simp [openEdge, hx]
        simp_rw [hopen_id]
        ring
      · dsimp [μ₁₁, fkCondDist]
        simp [hωA']
    -- Branch 0 (`μ₁₀`): splits into `(1 - ε) * (sprinkleOn A' μ₁₀ ε).expect f + ε * (sprinkleOn A' μ₁₀ ε).expect f_open`
    have hL0_eq : μ₁₀.expect g_spr =
        (1 - ε) * (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f +
          ε * (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f_open := by
      rw [← hspr_eq μ₁₀ f, ← hspr_eq μ₁₀ f_open]
      unfold FinDist.expect
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [hgspr_split ω]
      dsimp [f_open]
      ring
    -- Apply inductive hypothesis on the 3 terms!
    have hξ_11 : ∀ x ∈ A', openEdge ξ₁ e x ≤ openEdge ξ₂ e x := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [openEdge]
      · have hne : x ≠ e := fun h => heA (h ▸ hxA)
        simp [openEdge, hne, hξ x hxA]
    have hξ_00 : ∀ x ∈ A', closeEdge ξ₁ e x ≤ closeEdge ξ₂ e x := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [closeEdge]
      · have hne : x ≠ e := fun h => heA (h ▸ hxA)
        simp [closeEdge, hne, hξ x hxA]
    have hξ_01 : ∀ x ∈ A', closeEdge ξ₁ e x ≤ openEdge ξ₂ e x := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp [closeEdge, openEdge]
      · have hne : x ≠ e := fun h => heA (h ▸ hxA)
        simp [closeEdge, openEdge, hne, hξ x hxA]
    have hIH1 : (sprinkleOn A' μ₁₁ ε hε0 hε1).expect f ≤ μ₂₁.expect f :=
      ih A' hcard' (openEdge ξ₁ e) (openEdge ξ₂ e) hξ_11 f hf
    have hIH0 : (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f ≤ μ₂₀.expect f :=
      ih A' hcard' (closeEdge ξ₁ e) (closeEdge ξ₂ e) hξ_00 f hf
    have hIH01 : (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f_open ≤ μ₂₁.expect f := by
      have htmp := ih A' hcard' (closeEdge ξ₁ e) (openEdge ξ₂ e) hξ_01 f_open hf_open
      -- On `μ₂₁`, `ω e = true` a.s., so `μ₂₁.expect f_open = μ₂₁.expect f`
      have h21_eq : μ₂₁.expect f_open = μ₂₁.expect f := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hωA' : ∀ x ∈ A', ω x = openEdge ξ₂ e x
        · have hωe : ω e = true := by simpa [openEdge] using hωA' e (Finset.mem_insert_self e A)
          have hopen_id : openEdge ω e = ω := by
            funext x
            by_cases hx : x = e
            · subst hx; simp [openEdge, hωe]
            · simp [openEdge, hx]
          simp [f_open, hopen_id]
        · dsimp [μ₂₁, fkCondDist]; simp [hωA']
      rwa [h21_eq] at htmp
    -- `μ₂₀.expect f ≤ μ₂₁.expect f` by Holley's theorem on `A'`
    have hR0_le_R1 : μ₂₀.expect f ≤ μ₂₁.expect f := by
      have hξ_2 : ∀ x ∈ A', closeEdge ξ₂ e x ≤ openEdge ξ₂ e x := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · simp [closeEdge, openEdge]
        · have hne : x ≠ e := fun h => heA (h ▸ hxA)
          simp [closeEdge, openEdge, hne]
      exact holley_theorem μ₂₁ μ₂₀ (fkCondDist_holley_cond ends A' hξ_2 hp₂0 le_rfl hp₂1 hq) f hf
    -- Single-edge sprinkling inequality: `a + (1 - a) * ε ≤ b`
    have hgap : a + (1 - a) * ε ≤ b :=
      fkCondDist_edge_sprinkling_le ends A hξ hp₁0 hp₁2 hp₂1 hq hε0 hε heA
    -- Bounds `0 ≤ a ≤ 1`
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun ω _ =>
      mul_nonneg (μ₁.nonneg ω) (by dsimp only; split_ifs <;> norm_num)
    have ha1 : a ≤ 1 := by
      calc a ≤ ∑ ω : E → Bool, μ₁.p ω * 1 :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num) (μ₁.nonneg ω)
        _ = 1 := by simp [μ₁.sum_eq_one]
    -- Final convex combination inequality!
    rw [hL1_eq, hL0_eq]
    change a * (sprinkleOn A' μ₁₁ ε hε0 hε1).expect f +
        (1 - a) * ((1 - ε) * (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f +
          ε * (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f_open) ≤
      b * μ₂₁.expect f + (1 - b) * μ₂₀.expect f
    have h1a : 0 ≤ 1 - a := by linarith
    have h1e : 0 ≤ 1 - ε := by linarith
    calc
      a * (sprinkleOn A' μ₁₁ ε hε0 hε1).expect f +
          (1 - a) * ((1 - ε) * (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f +
            ε * (sprinkleOn A' μ₁₀ ε hε0 hε1).expect f_open)
          ≤ a * μ₂₁.expect f + (1 - a) * ((1 - ε) * μ₂₀.expect f + ε * μ₂₁.expect f) := by
            gcongr
      _ = (a + (1 - a) * ε) * μ₂₁.expect f + (1 - (a + (1 - a) * ε)) * μ₂₀.expect f := by ring
      _ ≤ b * μ₂₁.expect f + (1 - b) * μ₂₀.expect f := by
            have hdiff : (b - (a + (1 - a) * ε)) * (μ₂₁.expect f - μ₂₀.expect f) ≥ 0 :=
              mul_nonneg (sub_nonneg.mpr hgap) (sub_nonneg.mpr hR0_le_R1)
            linarith

/-- **Unconditional Finite-Volume FK Sprinkling Stochastic Dominance (Section 8)**:
    for ANY finite graph `(V, E, ends)`, ANY `0 < p₁ ≤ p₂ < 1`, ANY `q ≥ 1`, and ANY
    `0 ≤ ε ≤ (p₂ - p₁) / q`, the Random-Cluster measure `fkDist ends p₂ q` stochastically
    dominates `sprinkleDist (fkDist ends p₁ q) ε`. -/
theorem fk_sprinkling_stochDom {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p₁ p₂ q ε : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (hε0 : 0 ≤ ε) (hε : ε ≤ (p₂ - p₁) / q) :
    have hε1 : ε ≤ 1 := by
      have : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
      linarith
    StochDom
      (fkDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
      (sprinkleDist (fkDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)) ε hε0 hε1) := by
  intro hε1 f hf
  have hmain := fkCondDist_sprinkleOn_expect_le ends hp₁0 hp₁2 hp₂1 hq hε0 hε
    (Finset.univ \ (∅ : Finset E)).card ∅ rfl (fun _ => false) (fun _ => false)
    (fun _ h => False.elim (Finset.notMem_empty _ h)) f hf
  rw [fkCondDist_empty, fkCondDist_empty] at hmain
  exact hmain

/-- **End-to-End Infinite-Volume Weak-Limit Sprinkling Dominance**:
    lifts `fk_sprinkling_stochDom` directly through `embedFinDist` and Round 13's
    `exists_joint_weak_subseq_limit` + `weak_limit_preserves_cylinder_dom` +
    `cylinder_dom_implies_bulk_percolation_le` / `cylinder_dom_implies_slab_percolation_le`
    to genuine infinite-volume measures in `MeasureTheory.Measure (InfBondConfig d)`. -/
theorem fk_weak_limit_sprinkling_dom {d : ℕ}
    (V E : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    (ends : ∀ n, E n → V n × V n)
    (edgeMap : ∀ n, E n → LatVertex d × LatVertex d)
    (ξ : ℕ → InfBondConfig d)
    {p₁ p₂ q ε : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (hε0 : 0 ≤ ε) (hε : ε ≤ (p₂ - p₁) / q) :
    have hε1 : ε ≤ 1 := by
      have : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
      linarith
    let μ_spr_seq : ℕ → Measure (InfBondConfig d) := fun n =>
      embedFinDist (edgeMap n) (ξ n)
        (sprinkleDist (fkDist (ends n) p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)) ε hε0 hε1)
    let μ₂_seq : ℕ → Measure (InfBondConfig d) := fun n =>
      embedFinDist (edgeMap n) (ξ n)
        (fkDist (ends n) p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
    ∃ (φ : ℕ → ℕ) (μ_spr μ₂ : Measure (InfBondConfig d)),
      StrictMono φ ∧
      IsProbabilityMeasure μ_spr ∧
      IsProbabilityMeasure μ₂ ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ_spr_seq (φ n) s) atTop (nhds (μ_spr s))) ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ₂_seq (φ n) s) atTop (nhds (μ₂ s))) ∧
      CylinderStochDom μ_spr μ₂ ∧
      μ_spr (bulkPercolationEvent d) ≤ μ₂ (bulkPercolationEvent d) ∧
      ∀ k : ℕ, μ_spr (slabPercolationEvent d k) ≤ μ₂ (slabPercolationEvent d k) := by
  intro hε1 μ_spr_seq μ₂_seq
  obtain ⟨φ, μ_spr, μ₂, hφ_mono, hμs_prob, hμ₂_prob, hμs_tend, hμ₂_tend⟩ :=
    exists_joint_weak_subseq_limit μ_spr_seq μ₂_seq
  have hdom_seq : ∀ n, CylinderStochDom (μ_spr_seq (φ n)) (μ₂_seq (φ n)) := fun n =>
    embedFinDist_stochDom_of_fin_stochDom (edgeMap (φ n)) (ξ (φ n))
      (fk_sprinkling_stochDom (ends (φ n)) hp₁0 hp₁2 hp₂1 hq hε0 hε)
  have hdom : CylinderStochDom μ_spr μ₂ :=
    weak_limit_preserves_cylinder_dom hdom_seq hμs_tend hμ₂_tend
  exact ⟨φ, μ_spr, μ₂, hφ_mono, hμs_prob, hμ₂_prob, hμs_tend, hμ₂_tend, hdom,
    cylinder_dom_implies_bulk_percolation_le hdom,
    fun k => cylinder_dom_implies_slab_percolation_le hdom⟩

end ConcreteSection8

end SlabPercolation
