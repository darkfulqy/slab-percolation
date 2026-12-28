/-
  SlabPercolation/FiniteFK.lean
  =============================================================================
  Zero-axiom, complete finite-graph Edwards–Sokal coupling and marginal
  identities underlying Sections 1–2, 4, 7, and 10:
    1. Open subgraph `openGraph ends ω : SimpleGraph V`
    2. Edwards–Sokal joint weight `esWeight ends p σ ω`
    3. Potts marginal identity (`es_potts_marginal`):
       `∑ ω, esWeight ends p σ ω = (1 - p)^|E| * exp (b * ∑ e, 1_{σ(u_e) = σ(v_e)})`
       with `b = -log (1 - p)`
    4. Random-cluster marginal identity (`es_fk_marginal`):
       `∑ σ, esWeight ends p σ ω = (∏ e, p^{ω e} (1 - p)^{1 - ω e}) * q^{k(ω)}`
    5. Exact conditional cluster-reward product identity (Lemma 2.1, `es_conditional_reward_prod`):
       `q^{-k(ω)} ∑_{c : Comp → Fin q} exp (h ∑_{v ∈ M} 1_{c([v]) = a})
          = ∏_{C : Comp} ((q - 1)/q + (1/q) * exp (h * |M ∩ C|))`
-/

import SlabPercolation.Basic
import SlabPercolation.Section2_Comparison
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

open scoped BigOperators
open Finset Real

namespace SlabPercolation

section FiniteEdwardsSokal

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A spin configuration `σ : V → Fin q` is compatible with bond configuration `ω : E → Bool`
    if every open edge connects two vertices of the same spin. -/
def esCompat {q : ℕ} (ends : E → V × V) (σ : V → Fin q) (ω : E → Bool) : Prop :=
  ∀ e : E, ω e = true → σ (ends e).1 = σ (ends e).2

instance {q : ℕ} (ends : E → V × V) (σ : V → Fin q) (ω : E → Bool) :
    Decidable (esCompat ends σ ω) := by
  unfold esCompat
  infer_instance

/-- Product Bernoulli bond weight `∏_{e ∈ E} p^{ω(e)} (1 - p)^{1 - ω(e)}`. -/
def bondWeight (p : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p else 1 - p

/-- Unnormalized Edwards–Sokal joint weight `1_{compat(σ, ω)} · bondWeight p ω`. -/
def esWeight {q : ℕ} (ends : E → V × V) (p : ℝ) (σ : V → Fin q) (ω : E → Bool) : ℝ :=
  if esCompat ends σ ω then bondWeight p ω else 0

/-- Edgewise factorization of `esWeight`. -/
theorem esWeight_eq_prod {q : ℕ} (ends : E → V × V) (p : ℝ) (σ : V → Fin q) (ω : E → Bool) :
    esWeight ends p σ ω =
      ∏ e : E, (if ω e then (if σ (ends e).1 = σ (ends e).2 then p else 0) else 1 - p) := by
  unfold esWeight bondWeight
  by_cases h : esCompat ends σ ω
  · simp only [h, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro e _
    cases hω : ω e
    · simp
    · simp [h e hω]
  · simp only [h, ↓reduceIte]
    unfold esCompat at h
    push_neg at h
    rcases h with ⟨e₀, hω₀, hne₀⟩
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ e₀)
    simp [hω₀, hne₀]

/-- **Potts Marginal Identity**: summing the Edwards–Sokal joint weight over all bond
    configurations `ω : E → Bool` recovers the `q`-state Potts Gibbs weight at inverse
    temperature `b = -log (1 - p)`. -/
theorem es_potts_marginal {q : ℕ} (ends : E → V × V) (p : ℝ) (hp1 : p < 1) (σ : V → Fin q) :
    ∑ ω : E → Bool, esWeight ends p σ ω =
      (1 - p) ^ (Fintype.card E) *
        Real.exp ((-Real.log (1 - p)) *
          ∑ e : E, (if σ (ends e).1 = σ (ends e).2 then (1 : ℝ) else 0)) := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  simp_rw [esWeight_eq_prod]
  -- Swap sum over (E → Bool) and product over E
  have hswap := (Fintype.prod_sum (fun (e : E) (b : Bool) =>
      if b then (if σ (ends e).1 = σ (ends e).2 then p else 0) else 1 - p)).symm
  rw [hswap]
  -- Evaluate each edge factor as (1 - p) * exp (b * 1_{σ u = σ v})
  have hedge : ∀ e : E,
      (∑ b : Bool, if b then (if σ (ends e).1 = σ (ends e).2 then p else 0) else 1 - p) =
      (1 - p) * Real.exp ((-Real.log (1 - p)) *
        (if σ (ends e).1 = σ (ends e).2 then (1 : ℝ) else 0)) := by
    intro e
    rw [Fintype.sum_bool]
    by_cases hσ : σ (ends e).1 = σ (ends e).2
    · simp only [hσ, ↓reduceIte, Bool.false_eq_true, mul_one, Real.exp_neg, Real.exp_log h1mp]
      field_simp [h1mp.ne']
      ring
    · simp [hσ]
  simp_rw [hedge, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
           ← Real.exp_sum, ← Finset.mul_sum]

/-- The open simple graph on `V` induced by bond configuration `ω : E → Bool`. -/
def openGraph (ends : E → V × V) (ω : E → Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, ω e = true ∧
    (((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u))
  symm := ⟨fun u v h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨e, hω, h1 | h2⟩
    · exact ⟨e, hω, Or.inr h1⟩
    · exact ⟨e, hω, Or.inl h2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Compatibility with `ω` is equivalent to being constant on connected components of `openGraph`. -/
lemma esCompat_iff_reachable {q : ℕ} (ends : E → V × V) (σ : V → Fin q) (ω : E → Bool) :
    esCompat ends σ ω ↔ ∀ u v : V, (openGraph ends ω).Reachable u v → σ u = σ v := by
  constructor
  · intro h u v hreach
    rcases hreach with ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      rcases hadj.2 with ⟨e, hω, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (h e hω).trans ih
      · exact (h e hω).symm.trans ih
  · intro h e hω
    by_cases heq : (ends e).1 = (ends e).2
    · rw [heq]
    · apply h
      exact SimpleGraph.Adj.reachable ⟨heq, e, hω, Or.inl ⟨rfl, rfl⟩⟩

/-- Bijection between `ω`-compatible colourings `σ : V → Fin q` and component colourings
    `c : (openGraph ends ω).ConnectedComponent → Fin q`. -/
def esCompatEquiv {q : ℕ} (ends : E → V × V) (ω : E → Bool) :
    {σ : V → Fin q // esCompat ends σ ω} ≃ ((openGraph ends ω).ConnectedComponent → Fin q) where
  toFun s := fun C =>
    Quot.liftOn C s.1 (fun u v h => (esCompat_iff_reachable ends s.1 ω).mp s.2 u v h)
  invFun c := ⟨fun v => c ((openGraph ends ω).connectedComponentMk v), by
    rw [esCompat_iff_reachable]
    intro u v h
    congr 1
    exact SimpleGraph.ConnectedComponent.eq.mpr h⟩
  left_inv s := by
    ext v
    rfl
  right_inv c := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl

/-- **Random-Cluster (FK) Marginal Identity**: summing the Edwards–Sokal joint weight over all
    spin configurations `σ : V → Fin q` gives `bondWeight p ω · q^{k(ω)}`, where `k(ω)` is the
    number of connected components of `openGraph ends ω`. -/
theorem es_fk_marginal {q : ℕ} (ends : E → V × V) (p : ℝ) (ω : E → Bool)
    [Fintype (openGraph ends ω).ConnectedComponent]
    [DecidableEq (openGraph ends ω).ConnectedComponent] :
    ∑ σ : V → Fin q, esWeight ends p σ ω =
      bondWeight p ω * (q : ℝ) ^ (Fintype.card (openGraph ends ω).ConnectedComponent) := by
  unfold esWeight
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.univ.filter (fun σ : V → Fin q => esCompat ends σ ω)).card =
      Fintype.card {σ : V → Fin q // esCompat ends σ ω} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr (esCompatEquiv ends ω), Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

/-- **Exact Conditional Cluster-Reward Identity (Lemma 2.1)**:
    Given `ω`, a finite vertex subset `M`, a target spin `a : Fin q`, and magnetic field `h : ℝ`,
    averaging `exp(h · ∑_{v ∈ M} 1_{σ_v = a})` uniformly over all `q^{k(ω)}` compatible colourings
    factors over connected components `C` of `openGraph ends ω` as
    `∏_C ((q - 1)/q + (1/q) * exp(h · |M ∩ C|))`. -/
theorem es_conditional_reward_prod {q : ℕ} (hq : 0 < q)
    (ends : E → V × V) (ω : E → Bool)
    [Fintype (openGraph ends ω).ConnectedComponent]
    [DecidableEq (openGraph ends ω).ConnectedComponent]
    (M : Finset V) (a : Fin q) (h : ℝ) :
    ((q : ℝ) ^ (Fintype.card (openGraph ends ω).ConnectedComponent))⁻¹ *
      ∑ c : (openGraph ends ω).ConnectedComponent → Fin q,
        Real.exp (h * ∑ v ∈ M, if c ((openGraph ends ω).connectedComponentMk v) = a then (1 : ℝ) else 0) =
      ∏ C : (openGraph ends ω).ConnectedComponent,
        clusterFactor (q : ℝ) h
          ((M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C)).card : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Cleaner direct grouping proof:
  have hgroup' : ∀ c : (openGraph ends ω).ConnectedComponent → Fin q,
      Real.exp (h * ∑ v ∈ M, if c ((openGraph ends ω).connectedComponentMk v) = a then (1 : ℝ) else 0) =
      ∏ C : (openGraph ends ω).ConnectedComponent,
        Real.exp (if c C = a then
          h * ((M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C)).card : ℝ)
        else 0) := by
    intro c
    rw [← Real.exp_sum, ← Finset.sum_fiberwise_of_maps_to (s := M) (t := Finset.univ)
      (g := (openGraph ends ω).connectedComponentMk) (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro C _
    by_cases hc : c C = a
    · simp only [hc, ↓reduceIte]
      have hcongr : ∑ x ∈ M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C),
          (if c ((openGraph ends ω).connectedComponentMk x) = a then (1 : ℝ) else 0) =
          ∑ _x ∈ M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hmx : (openGraph ends ω).connectedComponentMk x = C := (Finset.mem_filter.mp hx).2
        simp [hmx, hc]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [hc, ↓reduceIte]
      have hzero : ∑ x ∈ M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C),
          (if c ((openGraph ends ω).connectedComponentMk x) = a then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hmx : (openGraph ends ω).connectedComponentMk x = C := (Finset.mem_filter.mp hx).2
        simp [hmx, hc]
      rw [hzero, mul_zero]
  simp_rw [hgroup']
  -- Swap sum over component colourings and product over components
  have hswap := (Fintype.prod_sum (fun (C : (openGraph ends ω).ConnectedComponent) (col : Fin q) =>
      Real.exp (if col = a then
        h * ((M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C)).card : ℝ)
      else 0))).symm
  rw [hswap]
  -- Pull q^{-k(ω)} inside the product as ∏_C (1 / q)
  have hinv : ((q : ℝ) ^ (Fintype.card (openGraph ends ω).ConnectedComponent))⁻¹ =
      ∏ _C : (openGraph ends ω).ConnectedComponent, ((q : ℝ)⁻¹) := by
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
  rw [hinv, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro C _
  -- Evaluate single-component colour sum: exp(h |M ∩ C|) + (q - 1)
  have hcol_sum :
      (∑ col : Fin q,
        Real.exp (if col = a then
          h * ((M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C)).card : ℝ)
        else 0)) =
      Real.exp (h * ((M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C)).card : ℝ)) +
        ((q : ℝ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [↓reduceIte]
    congr 1
    have hrest : ∑ col ∈ Finset.univ.erase a,
        Real.exp (if col = a then
          h * ((M.filter (fun v => (openGraph ends ω).connectedComponentMk v = C)).card : ℝ)
        else 0) = ∑ _col ∈ Finset.univ.erase a, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro col hcol
      have hne : col ≠ a := Finset.ne_of_mem_erase hcol
      simp [hne]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hq, Nat.cast_one]
  rw [hcol_sum]
  unfold clusterFactor
  field_simp [hqpos.ne']
  ring

end FiniteEdwardsSokal

end SlabPercolation
