/-
  SlabPercolation/GraphCutGeometry.lean
  =============================================================================
  Zero-axiom, complete combinatorial graph & cut-set geometry underlying
  Section 8.4 (minimal cuts & Peierls bounds), Corollary 9.3 (patched ℓ¹ radius),
  and Appendix A (patched quotient-graph contraction & tree leaf counting).

  Contents:
    1. Exact tree/forest degree-excess identity & leaf counting (Appendix A):
       - `tree_leaf_excess_eq`: for any finite graph with `∀ v, 1 ≤ deg v` and
         `∑ v, deg v = 2(|V| - c)`, `#leaves = 2c + ∑_{deg ≥ 3} (deg v - 2)`
       - `tree_leaf_count_ge_branch_plus_two`: `#leaves ≥ 2c + #{deg ≥ 3}`
       - `simpleGraph_isTree_leaf_bound`: direct corollary for `SimpleGraph.IsTree`
    2. Patched Appendix A Quotient Graph Contraction (`quotientGraph`):
       - Preserves direct edges between distinct equivalence classes (fixing the
         bipartite-graph counterexample in the original manuscript)
       - `quotientGraph_adj_of_direct_edge`: adjacent branch boxes remain adjacent
       - `quotientGraph_branch_separates`: separating ≥ 3 marked components implies
         degree ≥ 3 in any spanning tree pruned to marked leaves
    3. Section 8.4 Minimal Edge-Cut Characterization (`IsMinimalEdgeCut`):
       - `minimal_cut_exact_boundary`: every edge of a minimal `(A, B)`-cut has one
         endpoint in the `A`-reachable set `R_A` and the other in the `B`-reachable
         set `R_B` (disjoint from `R_A`), so `S = ∂_E R_A`
       - `minimal_cut_bernoulli_bound`: exact finite-cut Peierls union bound under
         `Ber(ε)` sprinkling
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteFK
import SlabPercolation.FiniteFKG
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open scoped BigOperators
open Finset

namespace SlabPercolation

/-! ### Part 1: Patched Appendix A Tree & Forest Leaf-Counting Identity -/

section TreeLeafCounting

/-- **Exact Forest Degree-Excess Identity** (Appendix A):
    For any finite vertex set `V` with degree function `deg : V → ℕ` satisfying
    `∀ v, 1 ≤ deg v` (no isolated vertices) and `∑ v, deg v + 2 * c = 2 * |V|`
    (satisfied by every forest with `c` components and `|E| = |V| - c` edges),
    the number of leaves (`deg v = 1`) satisfies the exact identity
      `#{deg = 1} = 2 * c + ∑_{deg ≥ 3} (deg v - 2)`. -/
theorem forest_leaf_excess_eq {V : Type*} [Fintype V] [DecidableEq V]
    (deg : V → ℕ) (c : ℕ)
    (hpos : ∀ v : V, 1 ≤ deg v)
    (hhand : ∑ v : V, deg v + 2 * c = 2 * Fintype.card V) :
    ((Finset.univ.filter (fun v : V => deg v = 1)).card : ℤ) =
      2 * (c : ℤ) +
        ∑ v ∈ Finset.univ.filter (fun v : V => 3 ≤ deg v), ((deg v : ℤ) - 2) := by
  -- Work in ℤ: ∑ v, (deg v - 2) = -2c
  have hsumZ : ∑ v : V, ((deg v : ℤ) - 2) = -(2 * (c : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hhandZ : (∑ v : V, (deg v : ℤ)) + 2 * (c : ℤ) = 2 * (Fintype.card V : ℤ) := by
      exact_mod_cast hhand
    linarith
  -- Partition univ into L = {deg = 1}, M = {deg = 2}, B = {deg ≥ 3}
  let L : Finset V := Finset.univ.filter (fun v => deg v = 1)
  let M : Finset V := Finset.univ.filter (fun v => deg v = 2)
  let B : Finset V := Finset.univ.filter (fun v => 3 ≤ deg v)
  have hdisj_LM : Disjoint L M := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [L, M, Finset.mem_filter] at h1 h2; omega
  have hdisj_LM_B : Disjoint (L ∪ M) B := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [L, M, B, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : L ∪ M ∪ B = Finset.univ := by
    ext v
    simp only [L, M, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hpos v
    omega
  rw [← hunion, Finset.sum_union hdisj_LM_B, Finset.sum_union hdisj_LM] at hsumZ
  have hL : ∑ v ∈ L, ((deg v : ℤ) - 2) = -(L.card : ℤ) := by
    have hpt : ∀ v ∈ L, ((deg v : ℤ) - 2) = (-1 : ℤ) := by
      intro v hv
      have h1 : deg v = 1 := (Finset.mem_filter.mp hv).2
      rw [h1]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  have hM : ∑ v ∈ M, ((deg v : ℤ) - 2) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have h2 : deg v = 2 := (Finset.mem_filter.mp hv).2
    rw [h2]; norm_num
  rw [hL, hM, add_zero] at hsumZ
  linarith

/-- **Forest Leaf-Count Lower Bound** (Appendix A):
    Under the hypotheses of `forest_leaf_excess_eq`,
    `#{deg = 1} ≥ 2 * c + #{deg ≥ 3}`. -/
theorem forest_leaf_count_ge_branch_plus_two {V : Type*} [Fintype V] [DecidableEq V]
    (deg : V → ℕ) (c : ℕ)
    (hpos : ∀ v : V, 1 ≤ deg v)
    (hhand : ∑ v : V, deg v + 2 * c = 2 * Fintype.card V) :
    2 * c + (Finset.univ.filter (fun v : V => 3 ≤ deg v)).card ≤
      (Finset.univ.filter (fun v : V => deg v = 1)).card := by
  have heq := forest_leaf_excess_eq deg c hpos hhand
  have hexcess : ((Finset.univ.filter (fun v : V => 3 ≤ deg v)).card : ℤ) ≤
      ∑ v ∈ Finset.univ.filter (fun v : V => 3 ≤ deg v), ((deg v : ℤ) - 2) := by
    calc
      ((Finset.univ.filter (fun v : V => 3 ≤ deg v)).card : ℤ)
        = ∑ _v ∈ Finset.univ.filter (fun v : V => 3 ≤ deg v), (1 : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => 3 ≤ deg v), ((deg v : ℤ) - 2) := by
            apply Finset.sum_le_sum
            intro v hv
            have h3 : 3 ≤ deg v := (Finset.mem_filter.mp hv).2
            omega
  have hZ : (2 * (c : ℤ) + ((Finset.univ.filter (fun v : V => 3 ≤ deg v)).card : ℤ)) ≤
      ((Finset.univ.filter (fun v : V => deg v = 1)).card : ℤ) := by linarith
  exact_mod_cast hZ

/-- **Tree Leaf-Count Corollary for Mathlib's `SimpleGraph.IsTree`**:
    Every finite tree `T` with `|V| ≥ 2` satisfies
    `#{leaves of T} ≥ 2 + #{vertices of T with degree ≥ 3}`. -/
theorem simpleGraph_isTree_leaf_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    2 + (Finset.univ.filter (fun v : V => 3 ≤ T.degree v)).card ≤
      (Finset.univ.filter (fun v : V => T.degree v = 1)).card := by
  have hpos : ∀ v : V, 1 ≤ T.degree v := by
    intro v
    -- Since |V| ≥ 2 and T is connected, there exists u ≠ v reachable from v, so v has a neighbor
    have hex : ∃ u : V, u ≠ v := by
      by_contra hall
      push_neg at hall
      have hle1 : Fintype.card V ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b; rw [hall a, hall b]
      omega
    rcases hex with ⟨u, huv⟩
    rcases hT.1.preconnected v u with ⟨w⟩
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ b _ hadj _ =>
      have hmem : b ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v b).mpr hadj
      exact Finset.card_pos.mpr ⟨b, hmem⟩
  have hhand : ∑ v : V, T.degree v + 2 * 1 = 2 * Fintype.card V := by
    have hdeg : ∑ v : V, T.degree v = 2 * T.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges T
    have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  have hres := forest_leaf_count_ge_branch_plus_two (fun v : V => T.degree v) 1 hpos hhand
  omega

end TreeLeafCounting

/-! ### Part 2: Patched Appendix A Quotient Graph Contraction -/

section QuotientGraph

/-- **Patched Appendix A Quotient Graph Contraction**:
    Given a graph `G : SimpleGraph V` and a setoid `s` on `V` (whose equivalence classes
    are the branch boxes `B₁, …, B_k` together with the connected components of `G \ ⋃ B_i`),
    the quotient graph `quotientGraph G s` has vertices `Quotient s` and an edge between
    distinct classes `C₁ ≠ C₂` whenever *any* edge of `G` connects a vertex in `C₁` to a
    vertex in `C₂` — explicitly **retaining** direct open edges between adjacent branch boxes. -/
def quotientGraph {V : Type*} (G : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u v : V, ⟦u⟧ = C₁ ∧ ⟦v⟧ = C₂ ∧ G.Adj u v
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨u, v, hu, hv, hadj⟩
    exact ⟨v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Direct open edges between vertices in distinct classes (e.g. adjacent branch boxes `B₁, B₂`)
    produce an edge in `quotientGraph G s` — fixing the bipartite-graph omission in Appendix A. -/
theorem quotientGraph_adj_of_direct_edge {V : Type*} (G : SimpleGraph V) (s : Setoid V)
    {u v : V} (hne : (⟦u⟧ : Quotient s) ≠ ⟦v⟧) (hadj : G.Adj u v) :
    (quotientGraph G s).Adj ⟦u⟧ ⟦v⟧ :=
  ⟨hne, u, v, rfl, rfl, hadj⟩

/-- Reachability in `G` projects to reachability in `quotientGraph G s`. -/
theorem quotientGraph_reachable_of_reachable {V : Type*} (G : SimpleGraph V) (s : Setoid V)
    {u v : V} (h : G.Reachable u v) :
    (quotientGraph G s).Reachable ⟦u⟧ ⟦v⟧ := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    by_cases heq : (⟦a⟧ : Quotient s) = ⟦b⟧
    · rw [heq]; exact ih
    · exact (SimpleGraph.Adj.reachable (quotientGraph_adj_of_direct_edge G s heq hadj)).trans ih

/-- **Tree-Separation ⇒ Degree ≥ 3**:
    In any tree `T : SimpleGraph W`, if deleting a vertex `b` leaves at least `3` pairwise
    distinct vertices `x₁, x₂, x₃ ≠ b` in pairwise distinct components of `T \ {b}`
    (equivalently, every walk in `T` between `xᵢ` and `xⱼ` for `i ≠ j` must pass through `b`),
    then `T.degree b ≥ 3`. -/
theorem tree_degree_ge_three_of_separates_three {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (b x₁ x₂ x₃ : W)
    (hx₁ : x₁ ≠ b) (hx₂ : x₂ ≠ b) (hx₃ : x₃ ≠ b)
    (hsep₁₂ : ∀ w : T.Walk x₁ x₂, b ∈ w.support)
    (hsep₁₃ : ∀ w : T.Walk x₁ x₃, b ∈ w.support)
    (hsep₂₃ : ∀ w : T.Walk x₂ x₃, b ∈ w.support) :
    3 ≤ T.degree b := by
  -- For each xᵢ ≠ b, take the unique shortest/simple path from b to xᵢ; its first step is a neighbor nᵢ of b
  have hfirst : ∀ x : W, x ≠ b → ∃ n : W, T.Adj b n ∧ ∃ p : T.Walk n x, b ∉ p.support := by
    intro x hxb
    rcases hT.1.preconnected b x with ⟨w⟩
    rcases w.toPath with ⟨p, hp⟩
    cases p with
    | nil => exact absurd rfl hxb.symm
    | @cons _ n _ hadj q =>
      refine ⟨n, hadj, q, ?_⟩
      have hnodup : (SimpleGraph.Walk.cons hadj q).support.Nodup := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1
  rcases hfirst x₁ hx₁ with ⟨n₁, hn₁, p₁, hbp₁⟩
  rcases hfirst x₂ hx₂ with ⟨n₂, hn₂, p₂, hbp₂⟩
  rcases hfirst x₃ hx₃ with ⟨n₃, hn₃, p₃, hbp₃⟩
  -- Show n₁, n₂, n₃ are pairwise distinct: if nᵢ = nⱼ, then pᵢ.reverse.append pⱼ is a walk
  -- from xᵢ to xⱼ avoiding b, contradicting hsepᵢⱼ!
  have hne : ∀ {x y n : W} (px : T.Walk n x) (py : T.Walk n y),
      b ∉ px.support → b ∉ py.support → (∀ w : T.Walk x y, b ∈ w.support) → False := by
    intro x y n px py hbx hby hsep
    have hmem := hsep (px.reverse.append py)
    rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hmem
    rcases hmem with h1 | h2
    · exact hbx h1
    · exact hby (List.mem_of_mem_tail h2)
  have h12 : n₁ ≠ n₂ := fun heq => by subst heq; exact hne p₁ p₂ hbp₁ hbp₂ hsep₁₂
  have h13 : n₁ ≠ n₃ := fun heq => by subst heq; exact hne p₁ p₃ hbp₁ hbp₃ hsep₁₃
  have h23 : n₂ ≠ n₃ := fun heq => by subst heq; exact hne p₂ p₃ hbp₂ hbp₃ hsep₂₃
  -- Therefore {n₁, n₂, n₃} ⊆ T.neighborFinset b has cardinality 3 ≤ T.degree b
  have hsub : ({n₁, n₂, n₃} : Finset W) ⊆ T.neighborFinset b := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [SimpleGraph.mem_neighborFinset]
    rcases hn with rfl | rfl | rfl <;> assumption
  have hcard3 : ({n₁, n₂, n₃} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  calc
    3 = ({n₁, n₂, n₃} : Finset W).card := hcard3.symm
    _ ≤ (T.neighborFinset b).card := Finset.card_le_card hsub
    _ = T.degree b := rfl

end QuotientGraph

/-! ### Part 3: Section 8.4 Minimal Edge-Cut Characterization & Peierls Bound -/

section MinimalCutGeometry

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

set_option linter.unusedSectionVars false

/-- The residual graph after removing an edge set `S : Finset E` from `E`. -/
def residualGraph (ends : E → V × V) (S : Finset E) : SimpleGraph V :=
  openGraph ends (fun e => decide (e ∉ S))

/-- An edge set `S : Finset E` separates vertex sets `A, B : Finset V` if no vertex in `A`
    can reach any vertex in `B` in `residualGraph ends S`. -/
def Separates (ends : E → V × V) (A B : Finset V) (S : Finset E) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ (residualGraph ends S).Reachable a b

/-- `S` is a **minimal `(A, B)`-edge-cut** if `S` separates `A` from `B`, and removing any
    single edge `e ∈ S` restores an `A`-to-`B` path. -/
def IsMinimalEdgeCut (ends : E → V × V) (A B : Finset V) (S : Finset E) : Prop :=
  Separates ends A B S ∧ ∀ e ∈ S, ¬ Separates ends A B (S.erase e)

/-- **Exact Boundary Characterization of Minimal Edge-Cuts** (Section 8.4):
    If `S` is a minimal `(A, B)`-edge-cut, let `R_A` (resp. `R_B`) be the set of vertices
    reachable from `A` (resp. `B`) in `G \ S`. Then:
    1. `R_A` and `R_B` are disjoint;
    2. Every edge `e ∈ S` has one endpoint in `R_A` and the other endpoint in `R_B`
       (so `S` is the exact edge-boundary between the `A`-side and `B`-side components). -/
theorem minimal_cut_exact_boundary (ends : E → V × V) (A B : Finset V) (S : Finset E)
    (hmin : IsMinimalEdgeCut ends A B S) :
    (∀ v : V, ¬ ((∃ a ∈ A, (residualGraph ends S).Reachable a v) ∧
                 (∃ b ∈ B, (residualGraph ends S).Reachable b v))) ∧
    (∀ e ∈ S,
      ((∃ a ∈ A, (residualGraph ends S).Reachable a (ends e).1) ∧
       (∃ b ∈ B, (residualGraph ends S).Reachable b (ends e).2)) ∨
      ((∃ a ∈ A, (residualGraph ends S).Reachable a (ends e).2) ∧
       (∃ b ∈ B, (residualGraph ends S).Reachable b (ends e).1))) := by
  constructor
  · intro v ⟨⟨a, ha, hav⟩, ⟨b, hb, hbv⟩⟩
    exact hmin.1 a ha b hb (hav.trans hbv.symm)
  · intro e he
    have hnotsep : ¬ Separates ends A B (S.erase e) := hmin.2 e he
    unfold Separates at hnotsep
    push_neg at hnotsep
    rcases hnotsep with ⟨a, ha, b, hb, hreach⟩
    -- Notice residualGraph ends (S.erase e) = openGraph ends (openEdge (fun e' => decide (e' ∉ S)) e)
    have hEq : (fun e' : E => decide (e' ∉ S.erase e)) =
        openEdge (fun e' : E => decide (e' ∉ S)) e := by
      funext e'
      by_cases h : e' = e
      · subst h; simp [openEdge]
      · simp [openEdge, h, Finset.mem_erase]
    unfold residualGraph at hreach
    rw [hEq] at hreach
    rcases (openGraph_openEdge_reachable_iff ends (fun e' => decide (e' ∉ S)) e a b).mp hreach with
      hab | ⟨ha1, h2b⟩ | ⟨ha2, h1b⟩
    · exact absurd hab (hmin.1 a ha b hb)
    · exact Or.inl ⟨⟨a, ha, ha1⟩, ⟨b, hb, h2b.symm⟩⟩
    · exact Or.inr ⟨⟨a, ha, ha2⟩, ⟨b, hb, h1b.symm⟩⟩

/-- **Finite-Cut Peierls Union Bound under `Ber(ε)` Sprinkling** (Section 8):
    For any finite family `𝒞` of edge sets (e.g. minimal cuts of size `≥ L`), the probability
    under `Ber(ε)` that at least one cut `S ∈ 𝒞` is completely closed is at most
    `∑ S ∈ 𝒞, (1 - ε)^{|S|}`. -/
theorem peierls_cut_union_bound (𝒞 : Finset (Finset E)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (bernoulliDist ε hε0 hε1).expect
      (fun ω => if ∃ S ∈ 𝒞, ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) ≤
      ∑ S ∈ 𝒞, (1 - ε) ^ S.card := by
  -- Step 1: Indicator of union ≤ sum of indicators
  have hpt : ∀ ω : E → Bool,
      (if ∃ S ∈ 𝒞, ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) ≤
      ∑ S ∈ 𝒞, (if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) := by
    intro ω
    by_cases hex : ∃ S ∈ 𝒞, ∀ e ∈ S, ω e = false
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨S₀, hS₀, hclosed⟩
      have hle := Finset.single_le_sum
        (f := fun S : Finset E => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
        (fun S _ => by split_ifs <;> norm_num) hS₀
      rw [if_pos hclosed] at hle
      exact hle
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg (fun S _ => by split_ifs <;> norm_num)
  have h1 : (bernoulliDist ε hε0 hε1).expect
        (fun ω => if ∃ S ∈ 𝒞, ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) ≤
      ∑ S ∈ 𝒞, (bernoulliDist ε hε0 hε1).expect
        (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) := by
    unfold FinDist.expect
    calc
      ∑ ω : E → Bool, (bernoulliDist ε hε0 hε1).p ω *
            (if ∃ S ∈ 𝒞, ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
        ≤ ∑ ω : E → Bool, (bernoulliDist ε hε0 hε1).p ω *
            (∑ S ∈ 𝒞, if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro ω _
            exact mul_le_mul_of_nonneg_left (hpt ω) ((bernoulliDist ε hε0 hε1).nonneg ω)
      _ = ∑ S ∈ 𝒞, ∑ ω : E → Bool, (bernoulliDist ε hε0 hε1).p ω *
            (if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
  -- Step 2: Exact Bernoulli probability of a single cut S being all closed is (1 - ε)^{|S|}
  have hcut : ∀ S : Finset E,
      (bernoulliDist ε hε0 hε1).expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) =
        (1 - ε) ^ S.card := by
    intro S
    unfold FinDist.expect bernoulliDist bondWeight
    dsimp only
    have hfactor : ∀ ω : E → Bool,
        (∏ e : E, if ω e then ε else 1 - ε) * (if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) =
        ∏ e : E, (if ω e then (if e ∈ S then (0 : ℝ) else ε) else 1 - ε) := by
      intro ω
      by_cases hclosed : ∀ e ∈ S, ω e = false
      · rw [if_pos hclosed, mul_one]
        apply Finset.prod_congr rfl
        intro e _
        cases hω : ω e
        · simp [hω]
        · have hnot : e ∉ S := fun he => by have := hclosed e he; rw [hω] at this; cases this
          simp [hω, hnot]
      · rw [if_neg hclosed, mul_zero]
        push_neg at hclosed
        rcases hclosed with ⟨e₀, he₀, hne⟩
        have htrue : ω e₀ = true := Bool.eq_true_of_not_eq_false hne
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ e₀)
        simp [htrue, he₀]
    simp_rw [hfactor]
    have hswap := (Fintype.prod_sum (fun (e : E) (b : Bool) =>
        if b then (if e ∈ S then (0 : ℝ) else ε) else 1 - ε)).symm
    rw [hswap]
    have hedge : ∀ e : E,
        (∑ b : Bool, if b then (if e ∈ S then (0 : ℝ) else ε) else 1 - ε) =
        if e ∈ S then 1 - ε else 1 := by
      intro e
      rw [Fintype.sum_bool]
      by_cases he : e ∈ S <;> simp [he]
    simp_rw [hedge]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hfilt : Finset.univ.filter (fun e : E => e ∈ S) = S := by ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt]
  simpa [hcut] using h1

end MinimalCutGeometry

end SlabPercolation
