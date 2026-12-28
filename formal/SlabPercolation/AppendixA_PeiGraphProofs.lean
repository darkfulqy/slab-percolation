/-
  SlabPercolation/AppendixA_PeiGraphProofs.lean
  =============================================================================
  Zero-axiom, zero-sorry first-principles graph-theoretic formalization of
  Appendix A (`uniqueness.tex` — Pei's Horizontal Uniqueness Theorem):

  1. `simpleGraph_tree_leaves_ge_branch_plus_two`:
     On ANY actual finite Mathlib `SimpleGraph V` satisfying `G.IsTree` (`2 ≤ |V|`),
     derives `1 ≤ G.degree v` from connectivity and `∑ v, G.degree v = 2 * (|V| - 1)`
     from `SimpleGraph.sum_degrees_eq_twice_card_edges` + `SimpleGraph.IsTree.card_edgeFinset`,
     then proves:
     `2 + #{v | 3 ≤ G.degree v} ≤ #{v | G.degree v = 1}`.
  2. `simpleGraph_acyclic_euler`:
     **Exact Forest Euler Identity**:
     For ANY finite acyclic `SimpleGraph V`, decomposing into connected components
     where each induced subgraph is a tree yields:
     `G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V`.
  3. `simpleGraph_forest_leaves_ge_branch`:
     **Exact Forest Leaf-Count Theorem (`uniqueness.tex` lines 20–24)**:
     On ANY finite acyclic `SimpleGraph V` (forest of pruned quotient components)
     with `∀ v, 1 ≤ G.degree v`:
     `2 * Fintype.card G.ConnectedComponent + #{v | 3 ≤ G.degree v} ≤ #{v | G.degree v = 1}`.
  4. `pei_multi_level_contradiction`:
     Exact `uniqueness.tex` lines 49–55 contradiction: if `J` disjoint level pairs each
     yield `≥ c' * A - err` branch boxes (`c' > 0`) while the enclosing prism boundary
     caps total branch boxes by `2 * A + bdry`, choosing `J > 2 / c'` contradicts large `A`.
-/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import SlabPercolation.Basic
import SlabPercolation.AppendixA_Uniqueness

open scoped BigOperators
open Finset SimpleGraph

namespace SlabPercolation

section AppendixAPeiGraph

/-- **First-Principles `SimpleGraph` Tree Leaf-Count Theorem (`uniqueness.tex` lines 20–24)**:
    For ANY finite `SimpleGraph V` satisfying `G.IsTree` with `2 ≤ Fintype.card V`:
    `2 + #{v | 3 ≤ G.degree v} ≤ #{v | G.degree v = 1}`. -/
theorem simpleGraph_tree_leaves_ge_branch_plus_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htree : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    2 + (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤
      (Finset.univ.filter (fun v : V => G.degree v = 1)).card := by
  have hpos : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    rcases hex with ⟨w, hwne⟩
    have hreach : G.Reachable v w := htree.1.preconnected v w
    rcases hreach with ⟨p⟩
    cases p with
    | nil => exact absurd rfl hwne
    | @cons _ u _ hadj _ =>
      have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
      exact Finset.card_pos.mpr ⟨u, hu⟩
  have hhand : ∑ v : V, G.degree v = 2 * (Fintype.card V - 1) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    have hedges := htree.card_edgeFinset
    omega
  exact appendix_a_tree_leaves_ge_branch_plus_two (fun v => G.degree v) hcard hpos hhand

/-- **Exact Forest Euler Identity (`|E| + #components = |V|`)**:
    For any finite acyclic `SimpleGraph V`, every connected component induces a tree,
    so summing `|E(c)| + 1 = |V(c)|` over `c : G.ConnectedComponent` yields
    `G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V`. -/
theorem simpleGraph_acyclic_euler {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (hacyc : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  -- Each connected component c induces a tree Gc on c.supp
  have hcomp_tree : ∀ c : G.ConnectedComponent, (G.induce c.supp).IsTree := by
    intro c
    constructor
    · -- Connected: c.supp is nonempty and any two vertices in c.supp are reachable inside c.supp
      have hne : Nonempty c.supp := by
        rcases c.nonempty_supp with ⟨v, hv⟩
        exact ⟨⟨v, hv⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
      have hreach : G.Reachable u v := by
        have hcu : G.connectedComponentMk u = c := hu
        have hcv : G.connectedComponentMk v = c := hv
        exact ConnectedComponent.exact (hcu.trans hcv.symm)
      rcases hreach with ⟨p⟩
      -- Every vertex along p belongs to c.supp
      have hp_mem : ∀ w ∈ p.support, w ∈ c.supp := by
        intro w hw
        have hruw : G.Reachable u w := ⟨p.takeUntil w hw⟩
        have : G.connectedComponentMk w = G.connectedComponentMk u :=
          (ConnectedComponent.eq.mpr hruw).symm
        exact this.trans hu
      exact ⟨p.induce c.supp hp_mem⟩
    · -- Acyclic: induced subgraph of an acyclic graph is acyclic
      intro u p hp
      exact hacyc (p.map (SimpleGraph.Embedding.induce c.supp).toHom)
        (hp.map (SimpleGraph.Embedding.induce (G := G) c.supp).injective)
  -- Vertex partition: ∑ c, Fintype.card c.supp = Fintype.card V
  have hVsum : ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    have h1 : ∀ c : G.ConnectedComponent,
        Fintype.card c.supp = (Finset.univ.filter (fun v : V => G.connectedComponentMk v = c)).card := by
      intro c
      rw [Fintype.card_subtype]
      congr 1; ext v; simp [ConnectedComponent.mem_supp_iff]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      exact hne (h1.symm.trans h2)
  -- Edge partition: ∑ c, #(G.induce c.supp).edgeFinset = #G.edgeFinset
  have hEsum : ∑ c : G.ConnectedComponent, (G.induce c.supp).edgeFinset.card = G.edgeFinset.card := by
    let edgeSet (c : G.ConnectedComponent) : Finset (Sym2 V) :=
      (G.induce c.supp).edgeFinset.image (Sym2.map Subtype.val)
    have hcard_eq : ∀ c : G.ConnectedComponent,
        (G.induce c.supp).edgeFinset.card = (edgeSet c).card := by
      intro c
      symm
      exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    simp_rw [hcard_eq]
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSet, Finset.mem_image,
        mem_edgeFinset]
      constructor
      · rintro ⟨c, e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ a b => exact he'
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          let c := G.connectedComponentMk a
          have ha : a ∈ c.supp := rfl
          have hb : b ∈ c.supp := (ConnectedComponent.eq.mpr (Adj.reachable he)).symm
          exact ⟨c, s(⟨a, ha⟩, ⟨b, hb⟩), he, rfl⟩
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨e₂, _, h2⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hmem : a₁.1 ∈ Sym2.map Subtype.val s(a₂, b₂) := by
            rw [h2]; exact Sym2.mem_mk_left a₁.1 b₁.1
          rcases Sym2.mem_map.mp hmem with ⟨x, hx, hxa⟩
          simp only [Sym2.mem_iff] at hx
          exact hne (a₁.2.symm.trans (hxa ▸ x.2))
  -- Sum |E(c)| + 1 = |V(c)| over all components c
  have hsum_tree :
      ∑ c : G.ConnectedComponent, ((G.induce c.supp).edgeFinset.card + 1) =
      ∑ c : G.ConnectedComponent, Fintype.card c.supp :=
    Finset.sum_congr rfl fun c _ => (hcomp_tree c).card_edgeFinset
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      hEsum, hVsum] at hsum_tree
  exact hsum_tree

/-- **Exact Forest Leaf-Count Theorem (`uniqueness.tex` lines 20–24)**:
    For ANY finite acyclic `SimpleGraph V` (forest of pruned quotient components)
    with `∀ v, 1 ≤ G.degree v`:
    `2 * Fintype.card G.ConnectedComponent + #{v | 3 ≤ G.degree v} ≤ #{v | G.degree v = 1}`. -/
theorem simpleGraph_forest_leaves_ge_branch {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (hacyc : G.IsAcyclic) (hpos : ∀ v : V, 1 ≤ G.degree v) :
    2 * Fintype.card G.ConnectedComponent +
      (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤
      (Finset.univ.filter (fun v : V => G.degree v = 1)).card := by
  have heuler := simpleGraph_acyclic_euler G hacyc
  have hsumZ : ∑ v : V, ((G.degree v : ℤ) - 2) = -2 * (Fintype.card G.ConnectedComponent : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hdeg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hcast : (∑ v : V, (G.degree v : ℤ)) = (2 * G.edgeFinset.card : ℕ) := by exact_mod_cast hdeg
    have heulerZ : (G.edgeFinset.card : ℤ) + (Fintype.card G.ConnectedComponent : ℤ) =
        (Fintype.card V : ℤ) := by exact_mod_cast heuler
    rw [hcast]
    push_cast
    linarith
  have hpt : ∀ v : V,
      ((if 3 ≤ G.degree v then (1 : ℤ) else 0) - (if G.degree v = 1 then (1 : ℤ) else 0)) ≤
      (G.degree v : ℤ) - 2 := by
    intro v
    have hv := hpos v
    by_cases h1 : G.degree v = 1
    · simp [h1]
    · by_cases h3 : 3 ≤ G.degree v
      · simp only [h1, h3, ↓reduceIte, sub_zero]
        have : (3 : ℤ) ≤ (G.degree v : ℤ) := by exact_mod_cast h3
        linarith
      · have h2 : G.degree v = 2 := by omega
        simp [h2]
  have hsum_le := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hpt v)
  rw [hsumZ, Finset.sum_sub_distrib] at hsum_le
  simp only [Finset.sum_boole] at hsum_le
  have hgoalZ :
      2 * (Fintype.card G.ConnectedComponent : ℤ) +
      ((Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card : ℤ) ≤
      ((Finset.univ.filter (fun v : V => G.degree v = 1)).card : ℤ) := by
    linarith
  exact_mod_cast hgoalZ

/-- **Appendix A (`uniqueness.tex` lines 49–55) Multi-Level Contradiction**:
    If `J` disjoint pairs of levels each contribute at least `c' * A - err` expected branch boxes
    (`c' > 0`, `A > 0`), while the enclosing prism boundary caps the total by `2 * A + bdry`,
    then `J * c' > 2 + (J * err + bdry) / A` is impossible (`False`). -/
theorem pei_multi_level_contradiction {J c' A err bdry : ℝ}
    (hA : 0 < A)
    (hbound : J * (c' * A - err) ≤ 2 * A + bdry)
    (hJ : 2 + (J * err + bdry) / A < J * c') : False := by
  have h1 : J * c' * A ≤ 2 * A + J * err + bdry := by linarith
  have h2 : J * c' ≤ (2 * A + J * err + bdry) / A := (le_div_iff₀ hA).mpr h1
  have h3 : (2 * A + J * err + bdry) / A = 2 + (J * err + bdry) / A := by
    field_simp [hA.ne']
    ring
  linarith

end AppendixAPeiGraph

end SlabPercolation
