import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import SlabPercolation.GridCutAndTwoArmProofs
import SlabPercolation.BernoulliPhaseBounds

/-!
# Peierls Upper Bound on Slab Percolation (`p̂_c ≤ 215q / (215q + 1) < 1`) and Nontrivial Phase Transition

This file proves the **supercritical slab percolation** half of the nontrivial phase transition
on the genuine `ℤ^d` random-cluster families `freeFKFamily` and `wiredFKFamily` (`d ≥ 3, q ≥ 2`):

1. **General Max-Degree Connected-Finset Counting (`card_connected_finsets_le`)**:
   In any finite simple graph `G` of maximum degree `≤ Δ`, the number of `G`-connected vertex
   subsets of size `m + 1` containing a fixed root `r` is at most `(Δ ^ 2) ^ m`.
   Proved by induction on `m` via a closed covering walk of length `2 * m`: remove a vertex
   maximizing shortest-path distance from `r` (a non-cut vertex) and splice a 2-step excursion
   `[y, x, y]` into the inductive covering walk.
2. **2D Unit-Square Adjacency Degree `≤ 6` (`sqAdjGraph_degree_le_six`)**:
   On the 2D grid box `GridBox 2 (fun _ => 2 * R + 2)`, every edge shares a unit square with
   at most `6` other edges, and each `SqAdj`-step changes the `x`-coordinate by at most `1`.
3. **Outer-Perimeter-Open Minimal Cut & Peierls Bound (`bernoulli_2d_conn_ge_half`)**:
   Combining `minimal_grid_cut_sq_connected` (`GridCutAndTwoArmProofs.lean`) with the
   outer-perimeter-open configuration `F_raw e = if isPerimEdge e then false else !(ω e)`,
   any separation between the center `(R + 1, R + 1)` and the corner `(0, 0)` produces a
   minimal `SqAdj`-connected set `S` of closed interior edges hitting both the left and right
   horizontal rays from `(R + 1, R + 1)`, hence containing `leftRayEdge R k` with `k + 2 ≤ S.card`.
   For i.i.d. Bernoulli(`r`) with `1 - r ≤ 1 / 216`, the Peierls union bound gives
   `ℙ_r(GridConnOff F_raw center origin) ≥ 1 / 2`.
4. **Embedding into the `k = 1` Slab & Transfer to FK (`freeSlabFKMeasure_percolates_of_large_p`)**:
   For `d ≥ 2`, `1 ≤ q`, and `215 * q / (215 * q + 1) ≤ p < 1`, we have
   `r = p / (p + q * (1 - p)) ≥ 215 / 216`. By `fk_dom_bernoulli_lb` and
   `freeSlabFKMeasure_tendsto`, `ϕ⁰_{S_1, p, q}(slabReachFar d 1 R) ≥ 1 / 2` for every `R : ℕ`,
   whence `ϕ⁰_{S_1, p, q}(slabPercolationEvent d 1) ≥ 1 / 2 > 0`.
5. **Unified Nontrivial Phase Transition (`nontrivial_phase_transition_fk`)**:
   For both `freeFKFamily d q hd hq` and `wiredFKFamily d q hd hq` (`d ≥ 3, q ≥ 2`),
   `0 < 1 / (2 * d) ≤ p_c ≤ p̂_c ≤ 215 * q / (215 * q + 1) < 1`.
-/

namespace SlabPercolation

open MeasureTheory Filter Topology

/-! ## Section 1: General Max-Degree Connected-Finset Counting -/

section ConnectedFinsetCounting

open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k`-step walks in a simple graph `G` starting at `r`, encoded as `Fin (k + 1) → V`. -/
noncomputable def WalksFrom (G : SimpleGraph V) (r : V) (k : ℕ) : Finset (Fin (k + 1) → V) :=
  by
    classical
    exact Finset.univ.filter fun f =>
      f 0 = r ∧ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)

lemma mem_walksFrom_iff {G : SimpleGraph V} {r : V} {k : ℕ} {f : Fin (k + 1) → V} :
    f ∈ WalksFrom G r k ↔ f 0 = r ∧ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  classical
  simp [WalksFrom]

/-- The number of `k`-step walks in `G` starting at `r` is at most `Δ ^ k` when every vertex
    has degree `≤ Δ`. -/
theorem card_walksFrom_le {G : SimpleGraph V} {Δ : ℕ}
    (hdeg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ Δ) (r : V) :
    ∀ k : ℕ, (WalksFrom G r k).card ≤ Δ ^ k
  | 0 => by
      classical
      have hsub : WalksFrom G r 0 ⊆ {fun _ : Fin 1 => r} := by
        intro f hf
        rw [mem_walksFrom_iff] at hf
        rw [Finset.mem_singleton]
        funext i
        have hi : i = 0 := Fin.eq_zero i
        rw [hi, hf.1]
      calc (WalksFrom G r 0).card
          ≤ ({fun _ : Fin 1 => r} : Finset (Fin 1 → V)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = Δ ^ 0 := by simp
  | k + 1 => by
      classical
      let fiber : (Fin (k + 1) → V) → Finset (Fin (k + 2) → V) := fun g =>
        (Finset.univ.filter (G.Adj (g (Fin.last k)))).image fun v =>
          Fin.snoc g v
      have hsub : WalksFrom G r (k + 1) ⊆ (WalksFrom G r k).biUnion fiber := by
        intro f hf
        rw [mem_walksFrom_iff] at hf
        rw [Finset.mem_biUnion]
        let g : Fin (k + 1) → V := fun i => f i.castSucc
        have hg : g ∈ WalksFrom G r k := by
          rw [mem_walksFrom_iff]
          refine ⟨by simpa [g] using hf.1, fun i => ?_⟩
          have hstep := hf.2 i.castSucc
          simpa [g] using hstep
        refine ⟨g, hg, ?_⟩
        rw [Finset.mem_image]
        refine ⟨f (Fin.last (k + 1)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hstep := hf.2 (Fin.last k)
          have h1 : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
          have h2 : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
          simpa [g, h2] using hstep
        · funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j
            simp [Fin.snoc_castSucc, g]
      calc (WalksFrom G r (k + 1)).card
          ≤ ((WalksFrom G r k).biUnion fiber).card := Finset.card_le_card hsub
        _ ≤ ∑ g ∈ WalksFrom G r k, (fiber g).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ WalksFrom G r k, Δ := by
            apply Finset.sum_le_sum
            intro g _
            exact le_trans Finset.card_image_le (hdeg (g (Fin.last k)))
        _ = (WalksFrom G r k).card * Δ := by simp
        _ ≤ Δ ^ k * Δ := Nat.mul_le_mul_right Δ (card_walksFrom_le hdeg r k)
        _ = Δ ^ (k + 1) := by rw [pow_succ]

/-- `G`-connectedness of a vertex finset `S`: every two vertices in `S` are linked by a
    `G`-walk staying entirely inside `S`. -/
def IsFinsetConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u v

/-- Connected vertex finsets of size `m + 1` containing `r`. -/
noncomputable def ConnSubsets (G : SimpleGraph V) (r : V) (m : ℕ) : Finset (Finset V) :=
  by
    classical
    exact Finset.univ.filter fun S => r ∈ S ∧ S.card = m + 1 ∧ IsFinsetConnected G S

/-- Walk of exact length `k` inside `S` from `u` to `v`. -/
private def ReachInSteps (G : SimpleGraph V) (S : Finset V) (u v : V) (k : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → V, f 0 = u ∧ f (Fin.last k) = v ∧
    (∀ i, f i ∈ S) ∧ (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ))

private lemma reflTransGen_iff_exists_reachInSteps (G : SimpleGraph V) (S : Finset V)
    {u v : V} (hu : u ∈ S) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u v ↔
      ∃ k : ℕ, ReachInSteps G S u v k := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨0, fun _ => u, rfl, rfl, fun _ => hu, fun i => Fin.elim0 i⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨k, f, hf0, hflast, hfS, hfadj⟩
      refine ⟨k + 1, Fin.snoc f c, ?_, ?_, ?_, ?_⟩
      · simp [Fin.snoc, hf0]
      · simp [Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hstep.2.1
        · intro j; simpa [Fin.snoc_castSucc] using hfS j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have h1 : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
          have h2 : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
          simp only [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hflast]
          exact hstep.2.2
        · intro j
          have h1 : j.castSucc.castSucc = (j.castSucc).castSucc := rfl
          have h2 : j.castSucc.succ = (j.succ).castSucc := rfl
          simp only [h1, h2, Fin.snoc_castSucc]
          exact hfadj j
  · rintro ⟨k, f, hf0, hflast, hfS, hfadj⟩
    suffices ∀ (j : ℕ) (hj : j ≤ k),
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u (f ⟨j, Nat.lt_succ_of_le hj⟩) by
      have h := this k le_rfl
      have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
      rwa [hlast, hflast] at h
    intro j
    induction j with
    | zero =>
      intro _
      change Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b) u (f 0)
      rw [hf0]
    | succ j ih =>
      intro hj
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      have hprev := ih hj'
      let idx : Fin k := ⟨j, hj⟩
      have hstep := hfadj idx
      refine Relation.ReflTransGen.tail hprev ⟨hfS idx.castSucc, hfS idx.succ, hstep⟩

/-- Every connected finset `S` of size `m + 2` containing `r` has a non-cut vertex `x ∈ S \ {r}`
    with a neighbor `y ∈ S.erase x` such that `S.erase x` is still `G`-connected. -/
private lemma exists_noncut_vertex {G : SimpleGraph V} {r : V} {S : Finset V}
    (hr : r ∈ S) (hcard : 2 ≤ S.card) (hconn : IsFinsetConnected G S) :
    ∃ x ∈ S, x ≠ r ∧ (∃ y ∈ S.erase x, G.Adj y x) ∧ IsFinsetConnected G (S.erase x) := by
  classical
  have hreach : ∀ u ∈ S, ∃ k : ℕ, ReachInSteps G S r u k := fun u hu =>
    (reflTransGen_iff_exists_reachInSteps G S hr).mp (hconn r hr u hu)
  let dist : V → ℕ := fun u =>
    if hu : u ∈ S then Nat.find (hreach u hu) else 0
  have hdist_spec : ∀ u (hu : u ∈ S), ReachInSteps G S r u (dist u) := by
    intro u hu
    simp only [dist, dif_pos hu]
    exact Nat.find_spec (hreach u hu)
  have hdist_min : ∀ u (hu : u ∈ S) (k : ℕ), ReachInSteps G S r u k → dist u ≤ k := by
    intro u hu k hk
    simp only [dist, dif_pos hu]
    exact Nat.find_min' (hreach u hu) hk
  have hS_ne : S.Nonempty := ⟨r, hr⟩
  rcases Finset.exists_max_image S dist hS_ne with ⟨x, hxS, hxmax⟩
  -- Since `S.card ≥ 2`, there exists `z ∈ S` with `z ≠ r`, so `dist z ≥ 1`, hence `dist x ≥ 1`, hence `x ≠ r`.
  have hxr : x ≠ r := by
    intro heq
    have hdist_r : dist r = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact hdist_min r hr 0 ⟨fun _ => r, rfl, rfl, fun _ => hr, fun i => Fin.elim0 i⟩
    have hex : ∃ z ∈ S, z ≠ r := by
      by_contra hall
      push_neg at hall
      have hsub : S ⊆ {r} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
      have := Finset.card_le_card hsub
      simp at this
      omega
    rcases hex with ⟨z, hzS, hzr⟩
    have hdz_le : dist z ≤ dist x := hxmax z hzS
    rw [heq, hdist_r] at hdz_le
    have hdz0 : dist z = 0 := Nat.eq_zero_of_le_zero hdz_le
    have hspec := hdist_spec z hzS
    rw [hdz0] at hspec
    rcases hspec with ⟨f, hf0, hflast, _, _⟩
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, hf0] at hflast
    exact hzr hflast.symm
  -- Find a neighbor `y ∈ S.erase x` of `x` from a shortest walk `r → x`.
  have hdist_x_pos : 0 < dist x := by
    by_contra h0
    have hx0 : dist x = 0 := by omega
    have hspec := hdist_spec x hxS
    rw [hx0] at hspec
    rcases hspec with ⟨f, hf0, hflast, _, _⟩
    have h0' : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0', hf0] at hflast
    exact hxr hflast.symm
  have hnbr : ∃ y ∈ S.erase x, G.Adj y x := by
    rcases hdist_spec x hxS with ⟨f, _, hflast, hfS, hfadj⟩
    let k := dist x - 1
    have hk : k + 1 = dist x := Nat.sub_add_cancel hdist_x_pos
    let idx : Fin (dist x) := ⟨k, by omega⟩
    let y := f idx.castSucc
    have hadj_yx : G.Adj y x := by
      have hstep := hfadj idx
      have hsucc : idx.succ = Fin.last (dist x) := by
        ext; simp [idx, Fin.last, hk]
      rw [hsucc, hflast] at hstep
      exact hstep
    have hy_ne_x : y ≠ x := fun hyx => G.ne_of_adj hadj_yx hyx
    exact ⟨y, Finset.mem_erase.mpr ⟨hy_ne_x, hfS idx.castSucc⟩, hadj_yx⟩
  -- Prove `S.erase x` is connected by showing every `u ∈ S.erase x` has a shortest walk from `r` avoiding `x`.
  have hconn' : IsFinsetConnected G (S.erase x) := by
    have hto_r : ∀ u ∈ S.erase x,
        Relation.ReflTransGen (fun a b => a ∈ S.erase x ∧ b ∈ S.erase x ∧ G.Adj a b) r u := by
      intro u hu
      have huS : u ∈ S := Finset.mem_of_mem_erase hu
      have hux : u ≠ x := Finset.ne_of_mem_erase hu
      rcases hdist_spec u huS with ⟨f, hf0, hflast, hfS, hfadj⟩
      have hno_x : ∀ i : Fin (dist u + 1), f i ≠ x := by
        intro i hfi
        by_cases hilast : i.val = dist u
        · have hi_eq : i = Fin.last (dist u) := Fin.ext hilast
          rw [hi_eq, hflast] at hfi
          exact hux hfi
        · have hi_lt : i.val < dist u := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hilast
          -- Prefix of `f` up to `i.val` gives a walk `r → x` of length `i.val < dist u ≤ dist x`!
          have hreach_x : ReachInSteps G S r x i.val := by
            refine ⟨fun j => f ⟨j.1, by omega⟩, ?_, ?_, ?_, ?_⟩
            · exact hf0
            · simpa [Fin.last] using hfi
            · intro j; exact hfS _
            · intro j
              have hstep := hfadj ⟨j.1, by omega⟩
              exact hstep
          have hle := hdist_min x hxS i.val hreach_x
          have hmax := hxmax u huS
          omega
      have hr' : r ∈ S.erase x := Finset.mem_erase.mpr ⟨hxr.symm, hr⟩
      rw [reflTransGen_iff_exists_reachInSteps G (S.erase x) hr']
      exact ⟨dist u, f, hf0, hflast, fun i => Finset.mem_erase.mpr ⟨hno_x i, hfS i⟩, hfadj⟩
    -- Symmetry of `ReflTransGen` for symmetric relation
    have hsymm : ∀ {a b},
        Relation.ReflTransGen (fun p q => p ∈ S.erase x ∧ q ∈ S.erase x ∧ G.Adj p q) a b →
        Relation.ReflTransGen (fun p q => p ∈ S.erase x ∧ q ∈ S.erase x ∧ G.Adj p q) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih
    intro u hu v hv
    exact Relation.ReflTransGen.trans (hsymm (hto_r u hu)) (hto_r v hv)
  exact ⟨x, hxS, hxr, hnbr, hconn'⟩

/-- Splicing a 2-step excursion `y → x → y` at index `j` into a `k`-step walk `f` produces
    a `(k + 2)`-step walk with the same start `f 0` and image `insert x (image f univ)`. -/
private lemma splice_excursion {G : SimpleGraph V} {r x : V} {k : ℕ}
    {f : Fin (k + 1) → V} (hf : f ∈ WalksFrom G r k)
    (j : Fin (k + 1)) (hadj : G.Adj (f j) x) :
    ∃ g ∈ WalksFrom G r (k + 2),
      Finset.image g Finset.univ = insert x (Finset.image f Finset.univ) := by
  classical
  rw [mem_walksFrom_iff] at hf
  let g : Fin (k + 3) → V := fun i =>
    if h1 : i.1 ≤ j.1 then f ⟨i.1, by omega⟩
    else if h2 : i.1 = j.1 + 1 then x
    else f ⟨i.1 - 2, by omega⟩
  have hg0 : g 0 = r := by
    simp [g, hf.1]
  have hgadj : ∀ i : Fin (k + 2), G.Adj (g i.castSucc) (g i.succ) := by
    intro i
    by_cases hlt : i.1 < j.1
    · have h1 : i.castSucc.1 ≤ j.1 := Nat.le_of_lt hlt
      have h2 : i.succ.1 ≤ j.1 := hlt
      simp only [g, dif_pos h1, dif_pos h2]
      exact hf.2 ⟨i.1, by omega⟩
    · by_cases heq : i.1 = j.1
      · have h1 : i.castSucc.1 ≤ j.1 := by simp [heq]
        have h2 : ¬ i.succ.1 ≤ j.1 := by simp [heq]
        have h3 : i.succ.1 = j.1 + 1 := by simp [heq]
        simp only [g, dif_pos h1, dif_neg h2, dif_pos h3]
        have hidx : (⟨i.castSucc.1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp [heq])
        rw [hidx]
        exact hadj
      · by_cases heq1 : i.1 = j.1 + 1
        · have h1 : ¬ i.castSucc.1 ≤ j.1 := by simp [heq1]
          have h2 : i.castSucc.1 = j.1 + 1 := by simp [heq1]
          have h3 : ¬ i.succ.1 ≤ j.1 := by simp [heq1]
          have h4 : ¬ i.succ.1 = j.1 + 1 := by simp [heq1]
          simp only [g, dif_neg h1, dif_pos h2, dif_neg h3, dif_neg h4]
          have hidx : (⟨i.succ.1 - 2, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp [heq1])
          rw [hidx]
          exact hadj.symm
        · have hgt : j.1 + 1 < i.1 := by omega
          have h1 : ¬ i.castSucc.1 ≤ j.1 := by simp; omega
          have h2 : ¬ i.castSucc.1 = j.1 + 1 := by simp; omega
          have h3 : ¬ i.succ.1 ≤ j.1 := by simp; omega
          have h4 : ¬ i.succ.1 = j.1 + 1 := by simp; omega
          simp only [g, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
          have hstep := hf.2 ⟨i.1 - 2, by omega⟩
          have ha : (⟨i.castSucc.1 - 2, by omega⟩ : Fin (k + 1)) = (⟨i.1 - 2, by omega⟩ : Fin k).castSucc := by
            ext; simp
          have hb : (⟨i.succ.1 - 2, by omega⟩ : Fin (k + 1)) = (⟨i.1 - 2, by omega⟩ : Fin k).succ := by
            ext; simp; omega
          rw [ha, hb]
          exact hstep
  have himg : Finset.image g Finset.univ = insert x (Finset.image f Finset.univ) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h1 : i.1 ≤ j.1
      · dsimp only [g]; rw [dif_pos h1]; exact Or.inr ⟨⟨i.1, by omega⟩, rfl⟩
      · by_cases h2 : i.1 = j.1 + 1
        · dsimp only [g]; rw [dif_neg h1, dif_pos h2]; exact Or.inl rfl
        · dsimp only [g]; rw [dif_neg h1, dif_neg h2]; exact Or.inr ⟨⟨i.1 - 2, by omega⟩, rfl⟩
    · rintro (rfl | ⟨idx, rfl⟩)
      · refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
        dsimp only [g]
        rw [dif_neg (by omega), dif_pos rfl]
      · by_cases h1 : idx.1 ≤ j.1
        · refine ⟨⟨idx.1, by omega⟩, ?_⟩
          dsimp only [g]; rw [dif_pos h1]
        · refine ⟨⟨idx.1 + 2, by omega⟩, ?_⟩
          dsimp only [g]; rw [dif_neg (by omega), dif_neg (by omega)]
          simp
  exact ⟨g, (mem_walksFrom_iff).mpr ⟨hg0, hgadj⟩, himg⟩

/-- Every `G`-connected finset `S` of size `m + 1` containing `r` is the exact vertex image of a
    `2 * m`-step walk in `G` starting at `r`. -/
lemma exists_walk_covering (G : SimpleGraph V) (r : V) :
    ∀ (m : ℕ) (S : Finset V), S ∈ ConnSubsets G r m →
      ∃ f ∈ WalksFrom G r (2 * m), Finset.image f Finset.univ = S
  | 0, S, hS => by
      classical
      simp only [ConnSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨hr, hcard, _⟩
      have hSr : S = {r} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hr, fun u hu => by
          by_contra hur
          have h2 : 2 ≤ S.card := by
            have hsub : ({r, u} : Finset V) ⊆ S := by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hur)] at this
            exact this
          omega⟩
      refine ⟨fun _ => r, ?_, ?_⟩
      · rw [mem_walksFrom_iff]; exact ⟨rfl, fun i => Fin.elim0 i⟩
      · ext v; simp [hSr, eq_comm]
  | m + 1, S, hS => by
      classical
      simp only [ConnSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨hr, hcard, hconn⟩
      rcases exists_noncut_vertex hr (by omega) hconn with ⟨x, hxS, hxr, ⟨y, hyS', hadj⟩, hconn'⟩
      have hS'_mem : S.erase x ∈ ConnSubsets G r m := by
        simp only [ConnSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.mem_erase.mpr ⟨hxr.symm, hr⟩, ?_, hconn'⟩
        rw [Finset.card_erase_of_mem hxS]; omega
      rcases exists_walk_covering G r m (S.erase x) hS'_mem with ⟨f, hf, hfimg⟩
      have hy_img : y ∈ Finset.image f Finset.univ := hfimg.symm ▸ hyS'
      rcases Finset.mem_image.mp hy_img with ⟨j, _, hjy⟩
      have hadj_j : G.Adj (f j) x := hjy.symm ▸ hadj
      rcases splice_excursion hf j hadj_j with ⟨g, hg, hgimg⟩
      refine ⟨g, ?_, ?_⟩
      · exact hg
      · rw [hgimg, hfimg, Finset.insert_erase hxS]

/-- **Max-Degree Connected-Finset Counting Theorem**:
    If every vertex of `G` has degree `≤ Δ`, then for any root `r : V` and `m : ℕ`,
    the number of `G`-connected vertex finsets of size `m + 1` containing `r` is at most
    `(Δ ^ 2) ^ m`. -/
theorem card_connected_finsets_le {G : SimpleGraph V} {Δ : ℕ}
    (hdeg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ Δ) (r : V) (m : ℕ) :
    (ConnSubsets G r m).card ≤ (Δ ^ 2) ^ m := by
  classical
  let φ : Finset V → (Fin (2 * m + 1) → V) := fun S =>
    if hS : S ∈ ConnSubsets G r m then Classical.choose (exists_walk_covering G r m S hS)
    else fun _ => r
  have hmaps : Set.MapsTo φ (ConnSubsets G r m : Set (Finset V))
      (WalksFrom G r (2 * m) : Set (Fin (2 * m + 1) → V)) := by
    intro S hS
    have hS' : S ∈ ConnSubsets G r m := hS
    simp only [φ, dif_pos hS']
    exact (Classical.choose_spec (exists_walk_covering G r m S hS')).1
  have hinj : Set.InjOn φ (ConnSubsets G r m : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : S₁ ∈ ConnSubsets G r m := hS₁
    have h2 : S₂ ∈ ConnSubsets G r m := hS₂
    have himg1 := (Classical.choose_spec (exists_walk_covering G r m S₁ h1)).2
    have himg2 := (Classical.choose_spec (exists_walk_covering G r m S₂ h2)).2
    simp only [φ, dif_pos h1, dif_pos h2] at hEq
    rw [← himg1, ← himg2, hEq]
  calc (ConnSubsets G r m).card
      ≤ (WalksFrom G r (2 * m)).card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ ≤ Δ ^ (2 * m) := card_walksFrom_le hdeg r (2 * m)
    _ = (Δ ^ 2) ^ m := by rw [pow_mul]

end ConnectedFinsetCounting

/-! ## Section 2: 2D `SqAdj` Graph Degree `≤ 6` and `x`-Step `≤ 1` -/

section TwoDSqAdj

open Classical

/-- Side-length function `fun _ => 2 * R + 2` for the 2D Peierls box `GridBox 2 (n2 R)`. -/
abbrev n2 (R : ℕ) : Fin 2 → ℕ := fun _ => 2 * R + 2

/-- `Fintype` instance on `GridEdge j n` via injection into `GridBox j n × Fin j`. -/
noncomputable instance gridEdgeFintype (j : ℕ) (n : Fin j → ℕ) : Fintype (GridEdge j n) :=
  Fintype.ofInjective (fun e : GridEdge j n => (e.src, e.dir)) (by
    intro e₁ e₂ h
    cases e₁; cases e₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl)

/-- The unit-square adjacency simple graph on `GridEdge 2 (n2 R)`:
    two distinct edges are adjacent iff they lie on a common unit square. -/
def sqAdjGraph (R : ℕ) : SimpleGraph (GridEdge 2 (n2 R)) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ Q : UnitSquare 2 (n2 R), e₁.inSquare Q ∧ e₂.inSquare Q
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨Q, h1, h2⟩ := h.2; ⟨Q, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper: construct a `GridEdge 2 (n2 R)` from integer coordinates `(x, y)` and direction `d`
    when in bounds, returning `none` otherwise. -/
def mkGridEdgeOpt (R : ℕ) (x y : ℤ) (d : Fin 2) : Option (GridEdge 2 (n2 R)) :=
  if h : 0 ≤ x ∧ x ≤ 2 * R + 2 ∧ 0 ≤ y ∧ y ≤ 2 * R + 2 ∧
      ((d = 0 ∧ x < 2 * R + 2) ∨ (d = 1 ∧ y < 2 * R + 2)) then
    have hx_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h.1
    have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg h.2.2.1
    let v : GridBox 2 (n2 R) := fun i =>
      if i = 0 then ⟨x.toNat, by (try dsimp [n2]); omega⟩ else ⟨y.toNat, by (try dsimp [n2]); omega⟩
    some ⟨v, d, by
      fin_cases d
      · simp [v, n2]; rcases h.2.2.2.2 with ⟨_, hlt⟩ | ⟨hc, _⟩ <;> [omega; cases hc]
      · simp [v, n2]; rcases h.2.2.2.2 with ⟨hc, _⟩ | ⟨_, hlt⟩ <;> [cases hc; omega]⟩
  else none

/-- The 6 possible unit-square neighbor candidates of a 2D grid edge `e`. -/
def sqNeighborCand (R : ℕ) (e : GridEdge 2 (n2 R)) (idx : Fin 6) : Option (GridEdge 2 (n2 R)) :=
  let x : ℤ := (e.src 0).1
  let y : ℤ := (e.src 1).1
  if e.dir = 0 then
    match idx.1 with
    | 0 => mkGridEdgeOpt R x y 1
    | 1 => mkGridEdgeOpt R (x + 1) y 1
    | 2 => mkGridEdgeOpt R x (y + 1) 0
    | 3 => mkGridEdgeOpt R x (y - 1) 0
    | 4 => mkGridEdgeOpt R x (y - 1) 1
    | _ => mkGridEdgeOpt R (x + 1) (y - 1) 1
  else
    match idx.1 with
    | 0 => mkGridEdgeOpt R x y 0
    | 1 => mkGridEdgeOpt R x (y + 1) 0
    | 2 => mkGridEdgeOpt R (x + 1) y 1
    | 3 => mkGridEdgeOpt R (x - 1) y 1
    | 4 => mkGridEdgeOpt R (x - 1) y 0
    | _ => mkGridEdgeOpt R (x - 1) (y + 1) 0

private lemma gridEdge_ext_2D {R : ℕ} {e₁ e₂ : GridEdge 2 (n2 R)}
    (h0 : (e₁.src 0).1 = (e₂.src 0).1) (h1 : (e₁.src 1).1 = (e₂.src 1).1) (hd : e₁.dir = e₂.dir) :
    e₁ = e₂ := by
  cases e₁ with | mk s₁ d₁ hlt₁ =>
  cases e₂ with | mk s₂ d₂ hlt₂ =>
  simp only at h0 h1 hd
  subst hd
  have hs : s₁ = s₂ := by
    funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
  subst hs
  rfl

private lemma mkGridEdgeOpt_eq_some {R : ℕ} (e : GridEdge 2 (n2 R)) (x y : ℤ) (d : Fin 2)
    (hx : x = (e.src 0).1) (hy : y = (e.src 1).1) (hd : d = e.dir) :
    mkGridEdgeOpt R x y d = some e := by
  have hx_le : (e.src 0).1 ≤ 2 * R + 2 := Nat.le_of_lt_succ (e.src 0).2
  have hy_le : (e.src 1).1 ≤ 2 * R + 2 := Nat.le_of_lt_succ (e.src 1).2
  have hcond : 0 ≤ x ∧ x ≤ 2 * R + 2 ∧ 0 ≤ y ∧ y ≤ 2 * R + 2 ∧
      ((d = 0 ∧ x < 2 * R + 2) ∨ (d = 1 ∧ y < 2 * R + 2)) := by
    have hlt := e.hlt
    subst hx; subst hy; subst hd
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    cases e with | mk s d' hlt' =>
    fin_cases d'
    · left; exact ⟨rfl, by exact_mod_cast (by simpa [n2] using hlt' : (s 0).1 < 2 * R + 2)⟩
    · right; exact ⟨rfl, by exact_mod_cast (by simpa [n2] using hlt' : (s 1).1 < 2 * R + 2)⟩
  simp only [mkGridEdgeOpt, dif_pos hcond, Option.some.injEq]
  apply gridEdge_ext_2D
  · simp [hx]
  · simp [hy]
  · exact hd

/-- Every edge `e` in `GridBox 2 (n2 R)` has `sqAdjGraph`-degree at most `6`. -/
theorem sqAdjGraph_degree_le_six (R : ℕ) (e : GridEdge 2 (n2 R)) :
    (Finset.univ.filter ((sqAdjGraph R).Adj e)).card ≤ 6 := by
  classical
  let cands : Finset (GridEdge 2 (n2 R)) :=
    (Finset.univ : Finset (Fin 6)).biUnion fun i => (sqNeighborCand R e i).toFinset
  have hsub : Finset.univ.filter ((sqAdjGraph R).Adj e) ⊆ cands := by
    intro e₂ he₂
    rw [Finset.mem_filter] at he₂
    rcases he₂.2 with ⟨hne, Q, hQ1, hQ2⟩
    rw [Finset.mem_biUnion]
    -- Helper to discharge a candidate index once coordinates match
    have hit : ∀ (i : Fin 6), sqNeighborCand R e i = some e₂ →
        ∃ idx ∈ (Finset.univ : Finset (Fin 6)), e₂ ∈ (sqNeighborCand R e idx).toFinset :=
      fun i hi => ⟨i, Finset.mem_univ i, by simp [hi]⟩
    -- Case-split on the 2 possible orientations of `Q` and 4×4 edge positions
    rcases Q with ⟨base, d1, d2, hdne, h1, h2⟩
    have hx : (base 0).1 ≤ 2 * R + 2 := Nat.le_of_lt_succ (base 0).2
    have hy : (base 1).1 ≤ 2 * R + 2 := Nat.le_of_lt_succ (base 1).2
    fin_cases d1 <;> fin_cases d2
    · exact absurd rfl hdne
    · -- d1 = 0, d2 = 1: eBot=(x,y,0), eRight=(x+1,y,1), eLeft=(x,y,1), eTop=(x,y+1,0)
      rcases hQ1 with rfl | rfl | rfl | rfl <;> rcases hQ2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hit 1 (by simp [sqNeighborCand, UnitSquare.eBot, UnitSquare.eRight, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eRight, GridBox.stepUp])
      · exact hit 0 (by simp [sqNeighborCand, UnitSquare.eBot, UnitSquare.eLeft]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eLeft])
      · exact hit 2 (by simp [sqNeighborCand, UnitSquare.eBot, UnitSquare.eTop, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eTop, GridBox.stepUp])
      · exact hit 4 (by simp [sqNeighborCand, UnitSquare.eRight, UnitSquare.eBot, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eBot])
      · exact absurd rfl hne
      · exact hit 3 (by simp [sqNeighborCand, UnitSquare.eRight, UnitSquare.eLeft, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eLeft])
      · exact hit 5 (by simp [sqNeighborCand, UnitSquare.eRight, UnitSquare.eTop, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eTop, GridBox.stepUp])
      · exact hit 0 (by simp [sqNeighborCand, UnitSquare.eLeft, UnitSquare.eBot]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eBot])
      · exact hit 2 (by simp [sqNeighborCand, UnitSquare.eLeft, UnitSquare.eRight, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eRight, GridBox.stepUp])
      · exact absurd rfl hne
      · exact hit 1 (by simp [sqNeighborCand, UnitSquare.eLeft, UnitSquare.eTop, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eTop, GridBox.stepUp])
      · exact hit 3 (by simp [sqNeighborCand, UnitSquare.eTop, UnitSquare.eBot, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eBot])
      · exact hit 5 (by simp [sqNeighborCand, UnitSquare.eTop, UnitSquare.eRight, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eRight, GridBox.stepUp])
      · exact hit 4 (by simp [sqNeighborCand, UnitSquare.eTop, UnitSquare.eLeft, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eLeft])
      · exact absurd rfl hne
    · -- d1 = 1, d2 = 0: eBot=(x,y,1), eRight=(x,y+1,0), eLeft=(x,y,0), eTop=(x+1,y,1)
      rcases hQ1 with rfl | rfl | rfl | rfl <;> rcases hQ2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hit 1 (by simp [sqNeighborCand, UnitSquare.eBot, UnitSquare.eRight, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eRight, GridBox.stepUp])
      · exact hit 0 (by simp [sqNeighborCand, UnitSquare.eBot, UnitSquare.eLeft]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eLeft])
      · exact hit 2 (by simp [sqNeighborCand, UnitSquare.eBot, UnitSquare.eTop, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eTop, GridBox.stepUp])
      · exact hit 4 (by simp [sqNeighborCand, UnitSquare.eRight, UnitSquare.eBot, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eBot])
      · exact absurd rfl hne
      · exact hit 3 (by simp [sqNeighborCand, UnitSquare.eRight, UnitSquare.eLeft, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eLeft])
      · exact hit 5 (by simp [sqNeighborCand, UnitSquare.eRight, UnitSquare.eTop, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eTop, GridBox.stepUp])
      · exact hit 0 (by simp [sqNeighborCand, UnitSquare.eLeft, UnitSquare.eBot]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eBot])
      · exact hit 2 (by simp [sqNeighborCand, UnitSquare.eLeft, UnitSquare.eRight, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eRight, GridBox.stepUp])
      · exact absurd rfl hne
      · exact hit 1 (by simp [sqNeighborCand, UnitSquare.eLeft, UnitSquare.eTop, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eTop, GridBox.stepUp])
      · exact hit 3 (by simp [sqNeighborCand, UnitSquare.eTop, UnitSquare.eBot, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eBot])
      · exact hit 5 (by simp [sqNeighborCand, UnitSquare.eTop, UnitSquare.eRight, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eRight, GridBox.stepUp])
      · exact hit 4 (by simp [sqNeighborCand, UnitSquare.eTop, UnitSquare.eLeft, GridBox.stepUp]; apply mkGridEdgeOpt_eq_some <;> simp [UnitSquare.eLeft])
      · exact absurd rfl hne
    · exact absurd rfl hdne
  calc (Finset.univ.filter ((sqAdjGraph R).Adj e)).card
      ≤ cands.card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 6, (sqNeighborCand R e i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 6, 1 := by
        apply Finset.sum_le_sum
        intro i _
        cases sqNeighborCand R e i <;> simp
    _ = 6 := by simp

/-- Every `sqAdjGraph`-step changes the `x`-coordinate `(e.src 0).1` by at most `1`. -/
lemma sqAdjGraph_x_step {R : ℕ} {e₁ e₂ : GridEdge 2 (n2 R)} (h : (sqAdjGraph R).Adj e₁ e₂) :
    |((e₁.src 0).1 : ℤ) - ((e₂.src 0).1 : ℤ)| ≤ 1 := by
  rcases h.2 with ⟨Q, hQ1, hQ2⟩
  have hmem : ∀ e : GridEdge 2 (n2 R), e.inSquare Q →
      (e.src 0).1 = (Q.base 0).1 ∨ (e.src 0).1 = (Q.base 0).1 + 1 := by
    intro e he
    rcases he with rfl | rfl | rfl | rfl
    · left; rfl
    · simp only [UnitSquare.eRight, GridBox.stepUp]
      by_cases h0 : Q.dir₁ = 0
      · cases Q with | mk base d1 d2 hne h1 h2 =>
        dsimp only at h0; subst h0; right; simp
      · left; simp [Function.update, Ne.symm h0]
    · left; rfl
    · simp only [UnitSquare.eTop, GridBox.stepUp]
      by_cases h0 : Q.dir₂ = 0
      · cases Q with | mk base d1 d2 hne h1 h2 =>
        dsimp only at h0; subst h0; right; simp
      · left; simp [Function.update, Ne.symm h0]
  rcases hmem e₁ hQ1 with ha | ha <;> rcases hmem e₂ hQ2 with hb | hb <;>
    rw [ha, hb] <;> push_cast <;> rw [abs_le] <;> constructor <;> omega

end TwoDSqAdj

/-! ## Section 3: Outer-Perimeter-Open Minimal Cut and Ray Intersection -/

section PeierlsContour

/-- Center vertex `(R + 1, R + 1)` of `GridBox 2 (n2 R)`. -/
def centerVert (R : ℕ) : GridBox 2 (n2 R) :=
  fun _ => ⟨R + 1, by simp [n2]; omega⟩

/-- Corner vertex `(0, 0)` of `GridBox 2 (n2 R)`. -/
def originVert (R : ℕ) : GridBox 2 (n2 R) :=
  fun _ => ⟨0, by simp [n2]⟩

/-- Perimeter vertex predicate: at least one coordinate is `0` or `2 * R + 2`. -/
def isPerimVert (R : ℕ) (v : GridBox 2 (n2 R)) : Bool :=
  decide ((v 0).1 = 0 ∨ (v 0).1 = 2 * R + 2 ∨ (v 1).1 = 0 ∨ (v 1).1 = 2 * R + 2)

/-- Perimeter edge predicate: an edge lying along the outer boundary of `GridBox 2 (n2 R)`. -/
def isPerimEdge (R : ℕ) (e : GridEdge 2 (n2 R)) : Bool :=
  if e.dir = 0 then decide ((e.src 1).1 = 0 ∨ (e.src 1).1 = 2 * R + 2)
  else decide ((e.src 0).1 = 0 ∨ (e.src 0).1 = 2 * R + 2)

lemma isPerimEdge_both_perimVert {R : ℕ} {e : GridEdge 2 (n2 R)}
    (hsrc : isPerimVert R e.src = false) : isPerimEdge R e = false := by
  simp only [isPerimVert, decide_eq_false_iff_not, not_or] at hsrc
  unfold isPerimEdge
  split_ifs <;> simp only [decide_eq_false_iff_not, not_or]
  · exact ⟨hsrc.2.2.1, hsrc.2.2.2⟩
  · exact ⟨hsrc.1, hsrc.2.1⟩

/-- The outer-perimeter-open blocking configuration `F_raw`: perimeter edges are forced open
    (`false`), interior edges are closed (`!(ω e)`). -/
def peierlsRawBlock (R : ℕ) (ω : GridEdge 2 (n2 R) → Bool) : GridEdge 2 (n2 R) → Bool :=
  fun e => if isPerimEdge R e then false else !(ω e)

/-- Helper: stepping along a coordinate when all intermediate edges are unblocked (`F = false`). -/
private lemma gridConnOff_horz_seg {R : ℕ} {F : GridEdge 2 (n2 R) → Bool}
    (y : Fin (2 * R + 3)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * R + 2)
    (hF : ∀ x : ℕ, a ≤ x → (hx : x < b) →
      F ⟨fun i => if i = 0 then ⟨x, by (try dsimp [n2]); omega⟩ else y, 0, by simp [n2]; omega⟩ = false) :
    GridConnOff F
      (fun i => if i = 0 then ⟨a, by (try dsimp [n2]); omega⟩ else y)
      (fun i => if i = 0 then ⟨b, by (try dsimp [n2]); omega⟩ else y) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Relation.ReflTransGen.refl
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; exact Relation.ReflTransGen.refl
    · have hab'' : a ≤ b := by omega
      have hprev := ih hab'' (by omega) (fun x hax hxb => hF x hax (by omega))
      let e : GridEdge 2 (n2 R) :=
        ⟨fun i => if i = 0 then ⟨b, by (try dsimp [n2]); omega⟩ else y, 0, by simp [n2]; omega⟩
      have heF : F e = false := hF b hab'' (Nat.lt_succ_self b)
      have hedst : e.dst = (fun i => if i = 0 then ⟨b + 1, by (try dsimp [n2]); omega⟩ else y) := by
        funext i
        fin_cases i
        · ext; simp [e, GridEdge.dst, GridBox.stepUp]
        · simp [e, GridEdge.dst, GridBox.stepUp]
      refine Relation.ReflTransGen.tail hprev ?_
      exact ⟨e, heF, Or.inl ⟨rfl, hedst⟩⟩

private lemma gridConnOff_vert_seg {R : ℕ} {F : GridEdge 2 (n2 R) → Bool}
    (x : Fin (2 * R + 3)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 * R + 2)
    (hF : ∀ y : ℕ, a ≤ y → (hy : y < b) →
      F ⟨fun i => if i = 0 then x else ⟨y, by (try dsimp [n2]); omega⟩, 1, by simp [n2]; omega⟩ = false) :
    GridConnOff F
      (fun i => if i = 0 then x else ⟨a, by (try dsimp [n2]); omega⟩)
      (fun i => if i = 0 then x else ⟨b, by (try dsimp [n2]); omega⟩) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Relation.ReflTransGen.refl
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; exact Relation.ReflTransGen.refl
    · have hab'' : a ≤ b := by omega
      have hprev := ih hab'' (by omega) (fun y hay hyb => hF y hay (by omega))
      let e : GridEdge 2 (n2 R) :=
        ⟨fun i => if i = 0 then x else ⟨b, by (try dsimp [n2]); omega⟩, 1, by simp [n2]; omega⟩
      have heF : F e = false := hF b hab'' (Nat.lt_succ_self b)
      have hedst : e.dst = (fun i => if i = 0 then x else ⟨b + 1, by (try dsimp [n2]); omega⟩) := by
        funext i
        fin_cases i
        · simp [e, GridEdge.dst, GridBox.stepUp]
        · ext; simp [e, GridEdge.dst, GridBox.stepUp]
      refine Relation.ReflTransGen.tail hprev ?_
      exact ⟨e, heF, Or.inl ⟨rfl, hedst⟩⟩

/-- If `F` vanishes on all perimeter edges, then `(0, R + 1)` and `(2 * R + 2, R + 1)` are both
    connected to `originVert R = (0, 0)` off `F`. -/
private lemma left_and_right_midpoints_conn_origin {R : ℕ} {F : GridEdge 2 (n2 R) → Bool}
    (hperim : ∀ e, isPerimEdge R e = true → F e = false) :
    GridConnOff F (originVert R) (fun i => if i = 0 then ⟨0, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩) ∧
    GridConnOff F (originVert R) (fun i => if i = 0 then ⟨2 * R + 2, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩) := by
  have hL : GridConnOff F (originVert R)
      (fun i => if i = 0 then ⟨0, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩) := by
    have hseg := gridConnOff_vert_seg (R := R) (F := F) ⟨0, by (try dsimp [n2]); omega⟩ 0 (R + 1) (Nat.zero_le _) (by omega)
      (fun y _ _ => hperim _ (by simp [isPerimEdge]))
    have h0 : (fun i : Fin 2 => if i = 0 then (⟨0, by (try dsimp [n2]); omega⟩ : Fin (2 * R + 3)) else ⟨0, by (try dsimp [n2]); omega⟩) =
        originVert R := by funext i; fin_cases i <;> rfl
    rwa [h0] at hseg
  have hB : GridConnOff F (originVert R)
      (fun i => if i = 0 then ⟨2 * R + 2, by (try dsimp [n2]); omega⟩ else ⟨0, by (try dsimp [n2]); omega⟩) := by
    have hseg := gridConnOff_horz_seg (R := R) (F := F) ⟨0, by (try dsimp [n2]); omega⟩ 0 (2 * R + 2) (Nat.zero_le _) le_rfl
      (fun x _ _ => hperim _ (by simp [isPerimEdge]))
    have h0 : (fun i : Fin 2 => if i = 0 then (⟨0, by (try dsimp [n2]); omega⟩ : Fin (2 * R + 3)) else ⟨0, by (try dsimp [n2]); omega⟩) =
        originVert R := by funext i; fin_cases i <;> rfl
    rwa [h0] at hseg
  have hR : GridConnOff F
      (fun i => if i = 0 then ⟨2 * R + 2, by (try dsimp [n2]); omega⟩ else ⟨0, by (try dsimp [n2]); omega⟩)
      (fun i => if i = 0 then ⟨2 * R + 2, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩) :=
    gridConnOff_vert_seg (R := R) (F := F) ⟨2 * R + 2, by (try dsimp [n2]); omega⟩ 0 (R + 1) (Nat.zero_le _) (by omega)
      (fun y _ _ => hperim _ (by simp [isPerimEdge]))
  exact ⟨hL, Relation.ReflTransGen.trans hB hR⟩

/-- Any separating edge set `F₀` contains an inclusion-minimal separating edge set `F ≤ F₀`. -/
lemma exists_minimal_grid_cut {j : ℕ} {n : Fin j → ℕ}
    (s t : GridBox j n) (F₀ : GridEdge j n → Bool)
    (hsep : ¬ GridConnOff F₀ s t) :
    ∃ F : GridEdge j n → Bool,
      (∀ e, F e = true → F₀ e = true) ∧
      ¬ GridConnOff F s t ∧
      (∀ e, F e = true → GridConnOff (Function.update F e false) s t) := by
  classical
  suffices ∀ (k : ℕ) (F : GridEdge j n → Bool),
      (Finset.univ.filter fun e => F e = true).card ≤ k →
      (∀ e, F e = true → F₀ e = true) →
      ¬ GridConnOff F s t →
      ∃ F' : GridEdge j n → Bool,
        (∀ e, F' e = true → F₀ e = true) ∧
        ¬ GridConnOff F' s t ∧
        (∀ e, F' e = true → GridConnOff (Function.update F' e false) s t) by
    exact this (Finset.univ.filter fun e => F₀ e = true).card F₀ le_rfl (fun _ h => h) hsep
  intro k
  induction k with
  | zero =>
    intro F hcard hsub hsepF
    refine ⟨F, hsub, hsepF, fun e he => ?_⟩
    have hmem : e ∈ Finset.univ.filter fun e => F e = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have hpos : 0 < (Finset.univ.filter fun e => F e = true).card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  | succ k ih =>
    intro F hcard hsub hsepF
    by_cases hmin : ∀ e, F e = true → GridConnOff (Function.update F e false) s t
    · exact ⟨F, hsub, hsepF, hmin⟩
    · push_neg at hmin
      rcases hmin with ⟨e, he, hsep'⟩
      have hcard' : (Finset.univ.filter fun x => Function.update F e false x = true).card ≤ k := by
        have hss : (Finset.univ.filter fun x => Function.update F e false x = true) =
            (Finset.univ.filter fun x => F x = true).erase e := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hxe : x = e
          · subst hxe; simp [Function.update]
          · simp [Function.update, hxe]
        have he_mem : e ∈ Finset.univ.filter (fun x => F x = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        rw [hss, Finset.card_erase_of_mem he_mem]
        omega
      have hsub' : ∀ x, Function.update F e false x = true → F₀ x = true := by
        intro x hx
        by_cases hxe : x = e
        · subst hxe; simp at hx
        · simp [Function.update, hxe] at hx; exact hsub x hx
      exact ih (Function.update F e false) hcard' hsub' hsep'

/-- The `k`-th horizontal edge on the left ray from `(R + 1, R + 1)` to `(0, R + 1)`:
    `src = (R - k, R + 1)`, `dir = 0`, for `k ≤ R`. -/
def leftRayEdge (R k : ℕ) (hk : k ≤ R) : GridEdge 2 (n2 R) :=
  ⟨fun i => if i = 0 then ⟨R - k, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩, 0, by simp [n2]; omega⟩

/-- Lower bound on `S.card` along a `sqAdjGraph`-connected finset `S` containing two edges
    `e₀, e₁`: `|(e₁.src 0).1 - (e₀.src 0).1| + 1 ≤ S.card`. -/
private lemma card_ge_x_diff_add_one {R : ℕ} {S : Finset (GridEdge 2 (n2 R))}
    (hconn : IsFinsetConnected (sqAdjGraph R) S)
    {e₀ e₁ : GridEdge 2 (n2 R)} (h0 : e₀ ∈ S) (h1 : e₁ ∈ S) :
    ((e₁.src 0).1 : ℤ) - ((e₀.src 0).1 : ℤ) + 1 ≤ (S.card : ℤ) := by
  classical
  have hreach := (reflTransGen_iff_exists_reachInSteps (sqAdjGraph R) S h0).mp (hconn e₀ h0 e₁ h1)
  let m := Nat.find hreach
  rcases Nat.find_spec hreach with ⟨f, hf0, hflast, hfS, hfadj⟩
  -- `f` is injective because `m` is the minimum walk length in `S` from `e₀` to `e₁`.
  have hno_lt : ∀ a b : Fin (m + 1), f a = f b → a.1 < b.1 → False := by
    intro a b hab hlt
    have hb_le : b.1 ≤ m := Nat.le_of_lt_succ b.2
    have ha_lt : a.1 < m := by omega
    let m' := m - (b.1 - a.1)
    have hm'_eq : m' = m - (b.1 - a.1) := rfl
    have hm'_lt : m' < m := by omega
    let g : Fin (m' + 1) → GridEdge 2 (n2 R) := fun i =>
      if h : i.1 ≤ a.1 then f ⟨i.1, by omega⟩
      else f ⟨i.1 + (b.1 - a.1), by have hi := i.2; dsimp only [m'] at hi; omega⟩
    have hshort : ReachInSteps (sqAdjGraph R) S e₀ e₁ m' := by
      refine ⟨g, ?_, ?_, ?_, ?_⟩
      · simp [g, hf0]
      · simp only [g, Fin.last]
        split_ifs with h
        · have hma : m' = a.1 := by dsimp only [Fin.last, m'] at h ⊢; omega
          have hbm : b = Fin.last m := Fin.ext (by dsimp only [Fin.last, m'] at h ⊢; omega)
          have hidx : (⟨m', by omega⟩ : Fin (m + 1)) = a := Fin.ext hma
          rw [hidx, hab, hbm, hflast]
        · have hidx : (⟨m' + (b.1 - a.1), by omega⟩ : Fin (m + 1)) = Fin.last m := by
            ext; dsimp only [Fin.last, m']; omega
          rw [hidx, hflast]
      · intro i; dsimp only [g]; split_ifs <;> exact hfS _
      · intro i
        by_cases h1 : i.1 < a.1
        · have ha : i.castSucc.1 ≤ a.1 := Nat.le_of_lt h1
          have hb : i.succ.1 ≤ a.1 := h1
          simp only [g, dif_pos ha, dif_pos hb]
          exact hfadj ⟨i.1, by omega⟩
        · by_cases h2 : i.1 = a.1
          · have ha : i.castSucc.1 ≤ a.1 := by simp [h2]
            have hb : ¬ i.succ.1 ≤ a.1 := by simp [h2]
            simp only [g, dif_pos ha, dif_neg hb]
            have hfa : (⟨i.castSucc.1, by omega⟩ : Fin (m + 1)) = a := Fin.ext (by simp [h2])
            have hstep := hfadj ⟨b.1, by omega⟩
            have hbi : (⟨b.1, by omega⟩ : Fin m).castSucc = b := Fin.ext rfl
            have hbi' : (⟨b.1, by omega⟩ : Fin m).succ = ⟨i.succ.1 + (b.1 - a.1), by omega⟩ := by
              ext; simp; omega
            rw [hbi, hbi'] at hstep
            rw [hfa, hab]
            exact hstep
          · have ha : ¬ i.castSucc.1 ≤ a.1 := by simp; omega
            have hb : ¬ i.succ.1 ≤ a.1 := by simp; omega
            simp only [g, dif_neg ha, dif_neg hb]
            have hstep := hfadj ⟨i.1 + (b.1 - a.1), by omega⟩
            have hbi : (⟨i.1 + (b.1 - a.1), by omega⟩ : Fin m).castSucc = ⟨i.castSucc.1 + (b.1 - a.1), by omega⟩ := by
              ext; simp
            have hbi' : (⟨i.1 + (b.1 - a.1), by omega⟩ : Fin m).succ = ⟨i.succ.1 + (b.1 - a.1), by omega⟩ := by
              ext; simp; omega
            rw [hbi, hbi'] at hstep
            exact hstep
    exact Nat.find_min hreach hm'_lt hshort
  have hfinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hno_lt a b hab hlt)
    · exact Fin.ext heq
    · exact False.elim (hno_lt b a hab.symm hgt)
  -- Therefore `m + 1 ≤ S.card`.
  have hcard_ge : m + 1 ≤ S.card := by
    calc m + 1
        = (Finset.univ : Finset (Fin (m + 1))).card := by simp
      _ = (Finset.image f Finset.univ).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ S.card := Finset.card_le_card (by intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hfS i)
  -- And by `sqAdjGraph_x_step`, `(e₁.src 0).1 - (e₀.src 0).1 ≤ m`.
  have hx_bound : ∀ (j : ℕ) (hj : j ≤ m),
      (((f ⟨j, Nat.lt_succ_of_le hj⟩).src 0).1 : ℤ) - ((e₀.src 0).1 : ℤ) ≤ (j : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0, hf0]; simp
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      have hstep := sqAdjGraph_x_step (hfadj ⟨j, hj⟩)
      have habs : (((f ⟨j + 1, Nat.lt_succ_of_le hj⟩).src 0).1 : ℤ) -
          (((f ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩).src 0).1 : ℤ) ≤ 1 := by
        have := (abs_le.mp hstep).1
        change -1 ≤ (((f ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩).src 0).1 : ℤ) -
          (((f ⟨j + 1, Nat.lt_succ_of_le hj⟩).src 0).1 : ℤ) at this
        linarith
      push_cast
      linarith
  have hxm : ((e₁.src 0).1 : ℤ) - ((e₀.src 0).1 : ℤ) ≤ (m : ℤ) := by
    have h := hx_bound m le_rfl
    have hlast_eq : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := rfl
    rwa [hlast_eq, hflast] at h
  have hcard_z : (m : ℤ) + 1 ≤ (S.card : ℤ) := by exact_mod_cast hcard_ge
  omega

/-- **Key Peierls Extraction Lemma**:
    If `¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R)`, then there exists
    `m ≥ 2`, `k ≤ R` with `k + 2 ≤ m`, and a `sqAdjGraph`-connected finset `S` of size `m`
    containing `leftRayEdge R k` such that every edge `e ∈ S` is closed (`ω e = false`). -/
theorem peierls_cut_extraction {R : ℕ} {ω : GridEdge 2 (n2 R) → Bool}
    (hsep : ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R)) :
    ∃ (m : ℕ) (k : ℕ) (hk : k ≤ R) (S : Finset (GridEdge 2 (n2 R))),
      2 ≤ m ∧ m ≤ Fintype.card (GridEdge 2 (n2 R)) ∧ k + 2 ≤ m ∧
      S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1) ∧
      (∀ e ∈ S, ω e = false) := by
  classical
  rcases exists_minimal_grid_cut (centerVert R) (originVert R) (peierlsRawBlock R ω) hsep with
    ⟨F, hFsub, hFsep, hFmin⟩
  have hFperim : ∀ e, isPerimEdge R e = true → F e = false := by
    intro e he
    by_contra hFt
    have hFraw := hFsub e (Bool.eq_true_of_not_eq_false hFt)
    simp [peierlsRawBlock, he] at hFraw
  have hFclosed : ∀ e, F e = true → ω e = false := by
    intro e he
    have hFraw := hFsub e he
    unfold peierlsRawBlock at hFraw
    by_cases hp : isPerimEdge R e = true
    · simp [hp] at hFraw
    · simp [hp] at hFraw; exact hFraw
  let S : Finset (GridEdge 2 (n2 R)) := Finset.univ.filter fun e => F e = true
  have hS_conn : IsFinsetConnected (sqAdjGraph R) S := by
    intro e₁ he₁ e₂ he₂
    have h1 : F e₁ = true := (Finset.mem_filter.mp he₁).2
    have h2 : F e₂ = true := (Finset.mem_filter.mp he₂).2
    have hsq := minimal_grid_cut_sq_connected (centerVert R) (originVert R) F hFsep hFmin e₁ e₂ h1 h2
    clear he₂ h2
    induction hsq with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hstep ih =>
      by_cases hab : a = b
      · subst hab; exact ih
      · exact Relation.ReflTransGen.tail ih
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep.2.1⟩,
           ⟨hab, hstep.2.2⟩⟩
  rcases left_and_right_midpoints_conn_origin hFperim with ⟨hL_perim, hR_perim⟩
  -- Left horizontal ray from `(0, R+1)` to `(R+1, R+1)` must hit `F`.
  have hhitL : ∃ x : ℕ, ∃ hx : x < R + 1,
      F ⟨fun i => if i = 0 then ⟨x, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩, 0, by simp [n2]; omega⟩ = true := by
    by_contra hno
    push_neg at hno
    have hseg := gridConnOff_horz_seg (R := R) (F := F) ⟨R + 1, by (try dsimp [n2]); omega⟩ 0 (R + 1) (Nat.zero_le _) (by omega)
      (fun x _ hx => Bool.eq_false_iff.mpr (hno x hx))
    have hcenter : (fun i : Fin 2 => if i = 0 then (⟨R + 1, by (try dsimp [n2]); omega⟩ : Fin (2 * R + 3)) else ⟨R + 1, by (try dsimp [n2]); omega⟩) =
        centerVert R := by funext i; fin_cases i <;> rfl
    rw [hcenter] at hseg
    exact hFsep (gridConnOff_symm F (Relation.ReflTransGen.trans hL_perim hseg))
  -- Right horizontal ray from `(R+1, R+1)` to `(2*R+2, R+1)` must also hit `F`.
  have hhitR : ∃ x : ℕ, R + 1 ≤ x ∧ ∃ hx : x < 2 * R + 2,
      F ⟨fun i => if i = 0 then ⟨x, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩, 0, by simp [n2]; omega⟩ = true := by
    by_contra hno
    push_neg at hno
    have hseg := gridConnOff_horz_seg (R := R) (F := F) ⟨R + 1, by (try dsimp [n2]); omega⟩ (R + 1) (2 * R + 2) (by omega) le_rfl
      (fun x hlo hhi => Bool.eq_false_iff.mpr (hno x hlo hhi))
    have hcenter : (fun i : Fin 2 => if i = 0 then (⟨R + 1, by (try dsimp [n2]); omega⟩ : Fin (2 * R + 3)) else ⟨R + 1, by (try dsimp [n2]); omega⟩) =
        centerVert R := by funext i; fin_cases i <;> rfl
    rw [hcenter] at hseg
    exact hFsep (Relation.ReflTransGen.trans hseg (gridConnOff_symm F hR_perim))
  rcases hhitL with ⟨xL, hxL, hFL⟩
  rcases hhitR with ⟨xR, hxR_lo, hxR_hi, hFR⟩
  let k := R - xL
  have hk : k ≤ R := Nat.sub_le R xL
  have hxL_eq : R - k = xL := by omega
  let e₀ : GridEdge 2 (n2 R) := leftRayEdge R k hk
  let e₁ : GridEdge 2 (n2 R) :=
    ⟨fun i => if i = 0 then ⟨xR, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩, 0, by simp [n2]; omega⟩
  have he₀_mem : e₀ ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : e₀ = ⟨fun i => if i = 0 then ⟨xL, by (try dsimp [n2]); omega⟩ else ⟨R + 1, by (try dsimp [n2]); omega⟩, 0, by simp [n2]; omega⟩ := by
      apply gridEdge_ext_2D <;> simp [e₀, leftRayEdge, hxL_eq]
    rw [heq]; exact hFL
  have he₁_mem : e₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFR⟩
  have hcard_ge := card_ge_x_diff_add_one hS_conn he₀_mem he₁_mem
  have hx_diff : (k : ℤ) + 2 ≤ (S.card : ℤ) := by
    have h0 : (e₀.src 0).1 = R - k := rfl
    have h1 : (e₁.src 0).1 = xR := rfl
    rw [h0, h1] at hcard_ge
    omega
  have hk2 : k + 2 ≤ S.card := by exact_mod_cast hx_diff
  refine ⟨S.card, k, hk, S, by omega, Finset.card_le_univ S, hk2, ?_, ?_⟩
  · simp only [ConnSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨he₀_mem, by omega, hS_conn⟩
  · intro e he
    exact hFclosed e (Finset.mem_filter.mp he).2

end PeierlsContour

/-! ## Section 4: 2D Bernoulli Peierls Lower Bound (`ℙ_r ≥ 1 / 2`) -/

section Bernoulli2DPeierls

open Classical

private lemma nat_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
      have ih := nat_le_two_pow (n + 1)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      push_cast at ih ⊢
      rw [pow_succ]
      linarith

private lemma geom_sum_one_third_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, ((1 : ℝ) / 3) ^ n ≤ 1 / 2 := by
  suffices h_eq : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, ((1 : ℝ) / 3) ^ n = (1 / 2) * (1 - ((1 : ℝ) / 3) ^ k) by
    rw [h_eq M]
    have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ M := by positivity
    linarith
  intro k
  induction k with
  | zero => simp
  | succ k ihk =>
    have hp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hp, Finset.sum_insert hnotmem, ihk, pow_succ]
    ring

/-- **2D Bernoulli Peierls Lower Bound**:
    For every `R : ℕ` and `r ∈ (0, 1)` with `1 - r ≤ 1 / 216`,
    `bernoulliDist r` assigns probability `≥ 1 / 2` to the event
    `GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R)`. -/
theorem bernoulli_2d_conn_ge_half (R : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h1r : 1 - r ≤ 1 / 216) :
    (1 : ℝ) / 2 ≤
      (bernoulliDist (E := GridEdge 2 (n2 R)) r hr0 hr1).expect
        (fun ω => if GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then 1 else 0) := by
  classical
  let μ := bernoulliDist (E := GridEdge 2 (n2 R)) r hr0 hr1
  -- Work with the complement event `¬ GridConnOff ...` and show its expectation is `≤ 1 / 2`.
  have hcomp_sum :
      μ.expect (fun ω => if GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) +
      μ.expect (fun ω => if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) = 1 := by
    unfold FinDist.expect
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ ω, μ.p ω * (if GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) +
        μ.p ω * (if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) = μ.p ω := by
      intro ω; by_cases h : GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) <;> simp [h]
    simp_rw [h1]
    exact μ.sum_eq_one
  suffices hbad :
      μ.expect (fun ω => if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) ≤
        1 / 2 by
    linarith
  let M := Fintype.card (GridEdge 2 (n2 R))
  -- Pointwise union bound over `(m, k, S)` with `2 ≤ m ≤ M`, `k ≤ min R (m - 2)`, `S ∈ ConnSubsets`.
  let badSum (ω : GridEdge 2 (n2 R) → Bool) : ℝ :=
    ∑ m ∈ Finset.Icc 2 M,
      ∑ k ∈ Finset.Icc 0 (min R (m - 2)),
        if hk : k ≤ R then
          ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
            if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0
        else 0
  have hpw : ∀ ω,
      (if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) ≤
        badSum ω := by
    intro ω
    have hnonneg_inner : ∀ m k, (0 : ℝ) ≤
        if hk : k ≤ R then
          ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
            if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0
        else 0 := by
      intro m k; split_ifs
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · exact le_rfl
    by_cases hsep : ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R)
    · rw [if_pos hsep]
      rcases peierls_cut_extraction hsep with ⟨m, k, hk, S, hm2, hmM, hk2, hSmem, hSclosed⟩
      have hm_mem : m ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨hm2, hmM⟩
      have hk_mem : k ∈ Finset.Icc 0 (min R (m - 2)) := Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_min hk (by omega)⟩
      calc (1 : ℝ)
          = if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0 := (if_pos hSclosed).symm
        _ ≤ ∑ S' ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
              if ∀ e ∈ S', ω e = false then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun S' => if ∀ e ∈ S', ω e = false then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hSmem
        _ = (if hk' : k ≤ R then
              ∑ S' ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk') (m - 1),
                if ∀ e ∈ S', ω e = false then (1 : ℝ) else 0
            else 0) := by rw [dif_pos hk]
        _ ≤ ∑ k' ∈ Finset.Icc 0 (min R (m - 2)),
              (if hk' : k' ≤ R then
                ∑ S' ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k' hk') (m - 1),
                  if ∀ e ∈ S', ω e = false then (1 : ℝ) else 0
              else 0) :=
            Finset.single_le_sum (f := fun k' => if hk' : k' ≤ R then
                ∑ S' ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k' hk') (m - 1),
                  if ∀ e ∈ S', ω e = false then (1 : ℝ) else 0
              else 0) (fun k' _ => hnonneg_inner m k') hk_mem
        _ ≤ badSum ω :=
            Finset.single_le_sum (f := fun m' => ∑ k' ∈ Finset.Icc 0 (min R (m' - 2)),
                if hk' : k' ≤ R then
                  ∑ S' ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k' hk') (m' - 1),
                    if ∀ e ∈ S', ω e = false then (1 : ℝ) else 0
                else 0)
              (fun m' _ => Finset.sum_nonneg fun k' _ => hnonneg_inner m' k') hm_mem
    · rw [if_neg hsep]
      exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => hnonneg_inner m k
  -- Take expectations and commute sums.
  have hexpect_le :
      μ.expect (fun ω => if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0) ≤
      ∑ m ∈ Finset.Icc 2 M,
        ∑ k ∈ Finset.Icc 0 (min R (m - 2)),
          if hk : k ≤ R then
            ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
              μ.expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
          else 0 := by
    calc μ.expect (fun ω => if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0)
        ≤ μ.expect badSum := by
          unfold FinDist.expect
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (hpw ω) (μ.nonneg ω)
      _ = ∑ m ∈ Finset.Icc 2 M,
            ∑ k ∈ Finset.Icc 0 (min R (m - 2)),
              if hk : k ≤ R then
                ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
                  μ.expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
              else 0 := by
          unfold FinDist.expect badSum
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs with hk
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          · simp
  -- Bound each `(m, k)` term using `bernoulliDist_allClosed_prob` and `card_connected_finsets_le`.
  have h1r_nonneg : 0 ≤ 1 - r := by linarith
  have hterm_le : ∀ m ∈ Finset.Icc 2 M,
      (∑ k ∈ Finset.Icc 0 (min R (m - 2)),
        if hk : k ≤ R then
          ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
            μ.expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
        else 0) ≤
      (1 / 216 : ℝ) * ((1 : ℝ) / 3) ^ (m - 1) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hinner : ∀ k ∈ Finset.Icc 0 (min R (m - 2)),
        (if hk : k ≤ R then
          ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
            μ.expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
        else 0) ≤ (36 : ℝ) ^ (m - 1) * (1 - r) ^ m := by
      intro k _
      split_ifs with hk
      · have hS_eq : ∀ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
            μ.expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) = (1 - r) ^ m := by
          intro S hS
          rw [bernoulliDist_allClosed_prob]
          simp only [ConnSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          have hcard : S.card = m := by omega
          rw [hcard]
        rw [Finset.sum_congr rfl hS_eq, Finset.sum_const, nsmul_eq_mul]
        have hcnt := card_connected_finsets_le (sqAdjGraph_degree_le_six R) (leftRayEdge R k hk) (m - 1)
        have hcnt_r : ((ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1)).card : ℝ) ≤
            (36 : ℝ) ^ (m - 1) := by
          have h6 : (6 : ℕ) ^ 2 = 36 := by norm_num
          rw [h6] at hcnt
          exact_mod_cast hcnt
        exact mul_le_mul_of_nonneg_right hcnt_r (pow_nonneg h1r_nonneg m)
      · exact mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg h1r_nonneg m)
    have hsum_k :
        (∑ k ∈ Finset.Icc 0 (min R (m - 2)),
          if hk : k ≤ R then
            ∑ S ∈ ConnSubsets (sqAdjGraph R) (leftRayEdge R k hk) (m - 1),
              μ.expect (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0)
          else 0) ≤ ((m - 1 : ℕ) : ℝ) * ((36 : ℝ) ^ (m - 1) * (1 - r) ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.Icc 0 (min R (m - 2)), (36 : ℝ) ^ (m - 1) * (1 - r) ^ m :=
            Finset.sum_le_sum hinner
        _ = ((Finset.Icc 0 (min R (m - 2))).card : ℝ) * ((36 : ℝ) ^ (m - 1) * (1 - r) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m - 1 : ℕ) : ℝ) * ((36 : ℝ) ^ (m - 1) * (1 - r) ^ m) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : (Finset.Icc 0 (min R (m - 2))).card ≤ m - 1 := by
              rw [Nat.card_Icc]; omega
            exact_mod_cast hcard
    have hm_succ : m = (m - 1) + 1 := by omega
    have hpow_split : (1 - r) ^ m = (1 - r) * (1 - r) ^ (m - 1) := by
      conv_lhs => rw [hm_succ, pow_succ']
    have h72 : 72 * (1 - r) ≤ 1 / 3 := by linarith
    calc _ ≤ ((m - 1 : ℕ) : ℝ) * ((36 : ℝ) ^ (m - 1) * (1 - r) ^ m) := hsum_k
      _ ≤ (2 : ℝ) ^ (m - 1) * ((36 : ℝ) ^ (m - 1) * (1 - r) ^ m) := by
          apply mul_le_mul_of_nonneg_right (nat_le_two_pow (m - 1)) (by positivity)
      _ = (1 - r) * (72 * (1 - r)) ^ (m - 1) := by
          rw [hpow_split]
          have h1 : (2 : ℝ) ^ (m - 1) * (36 : ℝ) ^ (m - 1) = (72 : ℝ) ^ (m - 1) := by
            rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ (m - 1) * ((36 : ℝ) ^ (m - 1) * ((1 - r) * (1 - r) ^ (m - 1)))
              = (1 - r) * (((2 : ℝ) ^ (m - 1) * (36 : ℝ) ^ (m - 1)) * (1 - r) ^ (m - 1)) := by ring
            _ = (1 - r) * ((72 : ℝ) ^ (m - 1) * (1 - r) ^ (m - 1)) := by rw [h1]
            _ = (1 - r) * (72 * (1 - r)) ^ (m - 1) := by rw [← mul_pow]
      _ ≤ (1 / 216 : ℝ) * ((1 : ℝ) / 3) ^ (m - 1) := by
          apply mul_le_mul h1r (pow_le_pow_left₀ (by positivity) h72 (m - 1)) (by positivity) (by norm_num)
  -- Sum over `m ∈ Icc 2 M`, reindex `n = m - 1 ∈ Icc 1 (M - 1)`, and apply `geom_sum_one_third_le`.
  calc μ.expect (fun ω => if ¬ GridConnOff (peierlsRawBlock R ω) (centerVert R) (originVert R) then (1 : ℝ) else 0)
      ≤ ∑ m ∈ Finset.Icc 2 M, (1 / 216 : ℝ) * ((1 : ℝ) / 3) ^ (m - 1) :=
        le_trans hexpect_le (Finset.sum_le_sum hterm_le)
    _ = (1 / 216 : ℝ) * ∑ m ∈ Finset.Icc 2 M, ((1 : ℝ) / 3) ^ (m - 1) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 216 : ℝ) * ∑ n ∈ Finset.Icc 1 M, ((1 : ℝ) / 3) ^ n := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hsub : (Finset.Icc 2 M).image (fun m => m - 1) ⊆ Finset.Icc 1 M := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          simp only [Finset.mem_Icc] at hm ⊢
          omega
        have hinj : Set.InjOn (fun m : ℕ => m - 1) (Finset.Icc 2 M : Set ℕ) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          dsimp only at hab
          omega
        calc ∑ m ∈ Finset.Icc 2 M, ((1 : ℝ) / 3) ^ (m - 1)
            = ∑ n ∈ (Finset.Icc 2 M).image (fun m => m - 1), ((1 : ℝ) / 3) ^ n :=
              (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
          _ ≤ ∑ n ∈ Finset.Icc 1 M, ((1 : ℝ) / 3) ^ n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 / 216 : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (geom_sum_one_third_le M) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

end Bernoulli2DPeierls

/-! ## Section 5: Embedding `GridBox 2 (n2 R)` into `S_1` and Transfer to `freeSlabFKMeasure` -/

section SlabTransfer

/-- Embed a 2D grid vertex `(x, y) ∈ GridBox 2 (n2 R)` into `LatVertex d` (`d ≥ 2`) inside
    `slabBoxVertFinset d 1 (R + 1)` by shifting the center `(R + 1, R + 1)` to `0` and setting
    all coordinates `i ≥ 2` to `0`. -/
def embedGridVert {d : ℕ} (R : ℕ) (v : GridBox 2 (n2 R)) : LatVertex d :=
  fun i =>
    if h : i.1 < 2 then ((v ⟨i.1, h⟩).1 : ℤ) - ((R + 1 : ℕ) : ℤ)
    else 0

lemma embedGridVert_center {d : ℕ} (R : ℕ) :
    embedGridVert (d := d) R (centerVert R) = latOrigin d := by
  funext i
  unfold embedGridVert centerVert latOrigin
  split_ifs <;> simp

lemma embedGridVert_mem_slab {d : ℕ} (R : ℕ) (v : GridBox 2 (n2 R)) :
    embedGridVert (d := d) R v ∈ slabBoxVertFinset d 1 (R + 1) := by
  rw [mem_slabBoxVertFinset_iff]
  intro i
  unfold embedGridVert
  split_ifs with h
  · have hv : ((v ⟨i.1, h⟩).1 : ℤ) ≤ 2 * (R : ℤ) + 2 := by
      have h2 := (v ⟨i.1, h⟩).2
      simp only [n2] at h2
      exact_mod_cast Nat.le_of_lt_succ h2
    constructor <;> omega
  · omega

lemma embedGridVert_perim_far {d : ℕ} (hd : 2 ≤ d) (R : ℕ) {v : GridBox 2 (n2 R)}
    (hp : isPerimVert R v = true) :
    farFromOrigin R (embedGridVert (d := d) R v) := by
  simp only [isPerimVert, decide_eq_true_eq] at hp
  have hR : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg R
  rcases hp with h | h | h | h
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have heq : embedGridVert (d := d) R v ⟨0, by omega⟩ = ((v 0).1 : ℤ) - ((R + 1 : ℕ) : ℤ) := by
      simp [embedGridVert]
    rw [heq, h]; push_cast; rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; linarith
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have heq : embedGridVert (d := d) R v ⟨0, by omega⟩ = ((v 0).1 : ℤ) - ((R + 1 : ℕ) : ℤ) := by
      simp [embedGridVert]
    rw [heq, h]; push_cast; rw [show (2 * (R : ℤ) + 2) - ((R : ℤ) + 1) = (R : ℤ) + 1 by ring, abs_of_nonneg (by linarith)]; linarith
  · refine ⟨⟨1, by omega⟩, ?_⟩
    have heq : embedGridVert (d := d) R v ⟨1, by omega⟩ = ((v 1).1 : ℤ) - ((R + 1 : ℕ) : ℤ) := by
      simp [embedGridVert]
    rw [heq, h]; push_cast; rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]; linarith
  · refine ⟨⟨1, by omega⟩, ?_⟩
    have heq : embedGridVert (d := d) R v ⟨1, by omega⟩ = ((v 1).1 : ℤ) - ((R + 1 : ℕ) : ℤ) := by
      simp [embedGridVert]
    rw [heq, h]; push_cast; rw [show (2 * (R : ℤ) + 2) - ((R : ℤ) + 1) = (R : ℤ) + 1 by ring, abs_of_nonneg (by linarith)]; linarith

/-- Embed a 2D grid edge `e : GridEdge 2 (n2 R)` into a canonical lattice edge in
    `slabBoxEdgeFinset d 1 n` (for `n ≥ R + 1` and `d ≥ 2`). -/
def embedGridEdge {d : ℕ} (hd : 2 ≤ d) (R : ℕ) (e : GridEdge 2 (n2 R)) : LatVertex d × Fin d :=
  (embedGridVert R e.src, ⟨e.dir.1, by omega⟩)

lemma embedGridEdge_stepVertex {d : ℕ} (hd : 2 ≤ d) (R : ℕ) (e : GridEdge 2 (n2 R)) :
    stepVertex d (embedGridEdge hd R e).1 (embedGridEdge hd R e).2 = embedGridVert R e.dst := by
  funext i
  unfold embedGridEdge stepVertex embedGridVert GridEdge.dst GridBox.stepUp
  dsimp only
  by_cases hi : i.1 < 2
  · by_cases heq : i = ⟨e.dir.1, by omega⟩
    · have hfin : (⟨i.1, hi⟩ : Fin 2) = e.dir := Fin.ext (by simpa using congrArg Fin.val heq)
      rw [Function.update_apply, if_pos heq, dif_pos e.dir.2, dif_pos hi, hfin, Function.update_self]
      have heta : (⟨e.dir.1, e.dir.2⟩ : Fin 2) = e.dir := rfl
      rw [heta]; push_cast; ring
    · have hfin : (⟨i.1, hi⟩ : Fin 2) ≠ e.dir := fun h => heq (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Function.update_of_ne heq, dif_pos hi, dif_pos hi]
      simp only [Function.update_of_ne hfin]
  · have hne : i ≠ ⟨e.dir.1, by omega⟩ := fun h => hi (by have := congrArg Fin.val h; dsimp at this; omega)
    rw [Function.update_of_ne hne, dif_neg hi, dif_neg hi]

lemma embedGridEdge_mem_slabBoxEdgeFinset {d : ℕ} (hd : 2 ≤ d) {R n : ℕ} (hn : R + 1 ≤ n)
    (e : GridEdge 2 (n2 R)) :
    embedGridEdge hd R e ∈ slabBoxEdgeFinset d 1 n := by
  apply slabBoxEdgeFinset_mono_n hn
  rw [slabBoxEdgeFinset, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨embedGridVert_mem_slab R e.src, Finset.mem_univ _⟩, ?_⟩
  rw [embedGridEdge_stepVertex]
  exact embedGridVert_mem_slab R e.dst

lemma embedGridEdge_injective {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    Function.Injective (embedGridEdge (d := d) hd R) := by
  intro e₁ e₂ h
  simp only [embedGridEdge, Prod.mk.injEq, Fin.ext_iff] at h
  rcases h with ⟨hv, hdir⟩
  apply gridEdge_ext_2D
  · have h0 := congrFun hv ⟨0, by omega⟩
    simp only [embedGridVert, show (0 : ℕ) < 2 by omega, dite_true] at h0
    change ((e₁.src 0).1 : ℤ) - ((R + 1 : ℕ) : ℤ) = ((e₂.src 0).1 : ℤ) - ((R + 1 : ℕ) : ℤ) at h0
    exact Int.ofNat.inj (sub_left_inj.mp h0)
  · have h1 := congrFun hv ⟨1, by omega⟩
    simp only [embedGridVert, show (1 : ℕ) < 2 by omega, dite_true] at h1
    change ((e₁.src 1).1 : ℤ) - ((R + 1 : ℕ) : ℤ) = ((e₂.src 1).1 : ℤ) - ((R + 1 : ℕ) : ℤ) at h1
    exact Int.ofNat.inj (sub_left_inj.mp h1)
  · exact Fin.ext hdir

/-- Pullback of a finite-slab edge configuration `ω : ↥(slabBoxEdgeFinset d 1 n) → Bool` to
    `GridEdge 2 (n2 R) → Bool`. -/
def restrictSlabToGrid {d : ℕ} (hd : 2 ≤ d) {R n : ℕ} (hn : R + 1 ≤ n)
    (ω : ↥(slabBoxEdgeFinset d 1 n) → Bool) : GridEdge 2 (n2 R) → Bool :=
  fun e => ω ⟨embedGridEdge hd R e, embedGridEdge_mem_slabBoxEdgeFinset hd hn e⟩

/-- The pushforward of `bernoulliDist r` on `slabBoxEdgeFinset d 1 n` under `restrictSlabToGrid`
    has the exact same expectation as `bernoulliDist r` on `GridEdge 2 (n2 R)`. -/
lemma bernoulli_expect_restrictSlabToGrid {d : ℕ} (hd : 2 ≤ d) {R n : ℕ} (hn : R + 1 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : (GridEdge 2 (n2 R) → Bool) → ℝ) :
    (bernoulliDist (E := ↥(slabBoxEdgeFinset d 1 n)) r hr0 hr1).expect
      (fun ω => f (restrictSlabToGrid hd hn ω)) =
    (bernoulliDist (E := GridEdge 2 (n2 R)) r hr0 hr1).expect f := by
  classical
  let E_big := ↥(slabBoxEdgeFinset d 1 n)
  let E_small := GridEdge 2 (n2 R)
  let ι : E_small → E_big := fun e =>
    ⟨embedGridEdge hd R e, embedGridEdge_mem_slabBoxEdgeFinset hd hn e⟩
  have hι_inj : Function.Injective ι := fun e₁ e₂ h =>
    embedGridEdge_injective hd R (congrArg Subtype.val h)
  -- Split `E_big` into `img = univ.image ι` and `rest = imgᶜ`.
  let img : Finset E_big := Finset.univ.image ι
  let rest : Finset E_big := imgᶜ
  let equiv : (E_big → Bool) ≃ (E_small → Bool) × (↥rest → Bool) :=
    { toFun := fun ω => (fun e => ω (ι e), fun e => ω e.1)
      invFun := fun p e =>
        if h : e ∈ img then
          p.1 (Classical.choose (Finset.mem_image.mp h))
        else
          p.2 ⟨e, Finset.mem_compl.mpr h⟩
      left_inv := fun ω => by
        funext e
        by_cases h : e ∈ img
        · simp only [dif_pos h]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp h)).2
          rw [hspec]
        · simp only [dif_neg h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by
        ext e
        · have hmem : ι e ∈ img := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
          simp only [dif_pos hmem]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hι_inj hspec]
        · have hnot : e.1 ∉ img := Finset.mem_compl.mp e.2
          simp only [dif_neg hnot] }
  -- Factor `bernoulliDist.p` across `img` and `rest`.
  have hp_factor : ∀ (ω₁ : E_small → Bool) (ω₂ : ↥rest → Bool),
      (bernoulliDist (E := E_big) r hr0 hr1).p (equiv.symm (ω₁, ω₂)) =
      (bernoulliDist (E := E_small) r hr0 hr1).p ω₁ *
        ∏ e : ↥rest, (if ω₂ e then r else 1 - r) := by
    intro ω₁ ω₂
    simp only [bernoulliDist, bondWeight]
    have hunion : img ∪ rest = Finset.univ := Finset.union_compl img
    rw [← hunion, Finset.prod_union disjoint_compl_right]
    congr 1
    · rw [Finset.prod_image (fun a _ b _ h => hι_inj h)]
      apply Finset.prod_congr rfl
      intro e _
      have hmem : ι e ∈ img := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
      have hev : equiv.symm (ω₁, ω₂) (ι e) = ω₁ e := by
        have := congrFun (congrArg Prod.fst (equiv.right_inv (ω₁, ω₂))) e
        exact this
      rw [hev]
    · rw [← Finset.prod_attach rest]
      apply Finset.prod_congr rfl
      intro e _
      have hev : equiv.symm (ω₁, ω₂) e.1 = ω₂ e := by
        have := congrFun (congrArg Prod.snd (equiv.right_inv (ω₁, ω₂))) e
        exact this
      rw [hev]
  have hrest_sum : ∑ ω₂ : ↥rest → Bool, ∏ e : ↥rest, (if ω₂ e then r else 1 - r) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ↥rest) (b : Bool) => if b then r else 1 - r)]
    simp
  unfold FinDist.expect
  rw [← Equiv.sum_comp equiv.symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω₁ _
  have hf_eq : ∀ ω₂, f (restrictSlabToGrid hd hn (equiv.symm (ω₁, ω₂))) = f ω₁ := by
    intro ω₂
    congr 1
    funext e
    exact congrFun (congrArg Prod.fst (equiv.right_inv (ω₁, ω₂))) e
  simp_rw [hp_factor, hf_eq, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hrest_sum, one_mul]

/-- From any `GridConnOff (peierlsRawBlock R (restrictSlabToGrid hd hn ω)) (centerVert R) (originVert R)`,
    extracting the prefix up to the first perimeter vertex produces a genuine open walk in
    `slabOpenGraph 1 (embedConfig ...)` witnessing `slabReachFarInBox d 1 R N`
    for `N = max (R + 1) ((2 * R + 3) ^ 2)`. -/
theorem gridConnOff_implies_slabReachFarInBox {d : ℕ} (hd : 2 ≤ d) {R n : ℕ} (hn : R + 1 ≤ n)
    (ξ : InfBondConfig d) (ω : ↥(slabBoxEdgeFinset d 1 n) → Bool)
    (hconn : GridConnOff (peierlsRawBlock R (restrictSlabToGrid hd hn ω))
      (centerVert R) (originVert R)) :
    embedConfig (freeEdgeMap d (slabBoxEdgeFinset d 1 n)) ξ ω ∈
      slabReachFarInBox d 1 R (max (R + 1) ((2 * R + 3) ^ 2)) := by
  classical
  let ω_grid := restrictSlabToGrid hd hn ω
  let F := peierlsRawBlock R ω_grid
  let ω_inf := embedConfig (freeEdgeMap d (slabBoxEdgeFinset d 1 n)) ξ ω
  -- Define a SimpleGraph on `GridBox 2 (n2 R)` for `GridAdjOff F`.
  let Ggrid : SimpleGraph (GridBox 2 (n2 R)) :=
    { Adj := fun u v => u ≠ v ∧ GridAdjOff F u v
      symm := ⟨fun _ _ ⟨hne, e, hFe, h⟩ => ⟨hne.symm, e, hFe, h.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hreach : Ggrid.Reachable (centerVert R) (originVert R) := by
    suffices ∀ t, GridConnOff F (centerVert R) t → Ggrid.Reachable (centerVert R) t from this _ hconn
    intro t ht
    induction ht with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ hstep ih =>
      by_cases hab : a = b
      · subst hab; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hab, hstep⟩)
  rcases hreach with ⟨w0⟩
  let w := w0.bypass
  have hnodup : w.support.Nodup := w0.bypass_isPath.support_nodup
  -- Find the FIRST index `k ≤ w.length` such that `isPerimVert R (w.getVert k) = true`.
  have hex_perim : ∃ k : ℕ, k ≤ w.length ∧ isPerimVert R (w.getVert k) = true := by
    refine ⟨w.length, le_rfl, ?_⟩
    rw [SimpleGraph.Walk.getVert_length]
    simp [originVert, isPerimVert]
  let k := Nat.find hex_perim
  have hk_spec : k ≤ w.length ∧ isPerimVert R (w.getVert k) = true := Nat.find_spec hex_perim
  have hk_min : ∀ j < k, isPerimVert R (w.getVert j) = false := fun j hj =>
    Bool.eq_false_iff.mpr fun h => Nat.find_min hex_perim hj ⟨by omega, h⟩
  -- Build the list `l` of lattice vertices for the prefix `1..k` of `w`.
  let l : List (LatVertex d) :=
    (List.range k).map fun j => embedGridVert R (w.getVert (j + 1))
  let v_end : LatVertex d := embedGridVert R (w.getVert k)
  refine ⟨v_end, embedGridVert_perim_far hd R hk_spec.2, l, ?_, ?_, ?_⟩
  · -- Length bound: `l.length = k ≤ w.length ≤ (2*R+3)^2 ≤ max ...`
    have hw_len : w.length + 1 ≤ Fintype.card (GridBox 2 (n2 R)) := by
      have := hnodup.length_le_card
      simpa [SimpleGraph.Walk.length_support] using this
    have hcard_box : Fintype.card (GridBox 2 (n2 R)) = (2 * R + 3) ^ 2 := by
      simp [GridBox, n2]
    have hl : l.length = k := by simp [l]
    omega
  · -- Coordinate bound: every vertex in `l` lies in `[- (R + 1), R + 1]^d`.
    intro u hu i
    rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
    have hmem := embedGridVert_mem_slab (d := d) R (w.getVert (j + 1))
    rw [mem_slabBoxVertFinset_iff] at hmem
    have hi := hmem i
    split_ifs at hi
    · rw [abs_le]
      exact ⟨by omega, by omega⟩
    · rw [abs_le]
      exact ⟨by omega, by omega⟩
  · -- Walk validity in `slabOpenGraph 1 ω_inf` from `latOrigin d` to `v_end`.
    -- Show by induction on `m` that the suffix `(List.range' j m).map ...` is a valid walk list
    -- from `embedGridVert R (w.getVert j)` to `embedGridVert R (w.getVert (j + m))` whenever `j + m ≤ k`.
    have hstep_adj : ∀ j < k,
        (slabOpenGraph 1 ω_inf).Adj (embedGridVert R (w.getVert j)) (embedGridVert R (w.getVert (j + 1))) := by
      intro j hj
      have hjw : j < w.length := lt_of_lt_of_le hj hk_spec.1
      have hadj_w : Ggrid.Adj (w.getVert j) (w.getVert (j + 1)) := w.adj_getVert_succ hjw
      rcases hadj_w.2 with ⟨e, hFe, hend⟩
      have hsrc_not_perim : isPerimVert R (w.getVert j) = false := hk_min j hj
      have hnot_perim_e : isPerimEdge R e = false := by
        rcases hend with ⟨hsrc, _⟩ | ⟨_, hdst⟩
        · rw [← hsrc] at hsrc_not_perim; exact isPerimEdge_both_perimVert hsrc_not_perim
        · -- `e.dst = w.getVert j` is not on the perimeter, so `e` cannot be a perimeter edge either!
          rw [← hdst] at hsrc_not_perim
          simp only [isPerimVert, decide_eq_false_iff_not, not_or] at hsrc_not_perim
          unfold isPerimEdge
          split_ifs with hd0
          · simp only [decide_eq_false_iff_not, not_or]
            have h1 : (e.dst 1).1 = (e.src 1).1 := by
              simp [GridEdge.dst, GridBox.stepUp, hd0]
            rw [← h1]; exact ⟨hsrc_not_perim.2.2.1, hsrc_not_perim.2.2.2⟩
          · simp only [decide_eq_false_iff_not, not_or]
            have h0 : (e.dst 0).1 = (e.src 0).1 := by
              have hd1 : e.dir = 1 := by cases e with | mk s d' hlt' => fin_cases d'; exact absurd rfl hd0; rfl
              simp [GridEdge.dst, GridBox.stepUp, hd1]
            rw [← h0]; exact ⟨hsrc_not_perim.1, hsrc_not_perim.2.1⟩
      -- Hence `ω_grid e = true`, i.e., `ω ⟨embedGridEdge hd R e, _⟩ = true`.
      have hωe : ω ⟨embedGridEdge hd R e, embedGridEdge_mem_slabBoxEdgeFinset hd hn e⟩ = true := by
        simp only [F, peierlsRawBlock, hnot_perim_e, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hFe
        exact hFe
      -- Therefore `ω_inf (embedGridVert R e.src) (embedGridVert R e.dst) = true` (and symmetrically).
      have hopen_pair :
          ω_inf (embedGridVert R e.src) (embedGridVert R e.dst) = true ∧
          ω_inf (embedGridVert R e.dst) (embedGridVert R e.src) = true := by
        let e_lat : ↥(slabBoxEdgeFinset d 1 n) :=
          ⟨embedGridEdge hd R e, embedGridEdge_mem_slabBoxEdgeFinset hd hn e⟩
        have hmap : freeEdgeMap d (slabBoxEdgeFinset d 1 n) e_lat =
            canonicalEdge d (embedGridEdge hd R e) := rfl
        have hcanon : canonicalEdge d (embedGridEdge hd R e) =
            (embedGridVert R e.src, embedGridVert R e.dst) := by
          simp only [canonicalEdge, embedGridEdge_stepVertex]
          rfl
        have h1 : ω_inf (embedGridVert R e.src) (embedGridVert R e.dst) = true := by
          dsimp only [ω_inf]; unfold embedConfig
          have hex : ∃ e' : ↥(slabBoxEdgeFinset d 1 n),
              freeEdgeMap d (slabBoxEdgeFinset d 1 n) e' = (embedGridVert R e.src, embedGridVert R e.dst) ∨
              freeEdgeMap d (slabBoxEdgeFinset d 1 n) e' = (embedGridVert R e.dst, embedGridVert R e.src) :=
            ⟨e_lat, Or.inl (by rw [hmap, hcanon])⟩
          rw [dif_pos hex]
          have hch : Classical.choose hex = e_lat := by
            apply freeEdgeMap_undirectedInj d (slabBoxEdgeFinset d 1 n)
            rw [hmap, hcanon]; exact Classical.choose_spec hex
          rw [hch]; exact hωe
        have h2 : ω_inf (embedGridVert R e.dst) (embedGridVert R e.src) = true := by
          dsimp only [ω_inf]; unfold embedConfig
          have hex : ∃ e' : ↥(slabBoxEdgeFinset d 1 n),
              freeEdgeMap d (slabBoxEdgeFinset d 1 n) e' = (embedGridVert R e.dst, embedGridVert R e.src) ∨
              freeEdgeMap d (slabBoxEdgeFinset d 1 n) e' = (embedGridVert R e.src, embedGridVert R e.dst) :=
            ⟨e_lat, Or.inr (by rw [hmap, hcanon])⟩
          rw [dif_pos hex]
          have hch : Classical.choose hex = e_lat := by
            apply freeEdgeMap_undirectedInj d (slabBoxEdgeFinset d 1 n)
            rw [hmap, hcanon]
            rcases Classical.choose_spec hex with ha | hb
            · right; exact ha
            · left; exact hb
          rw [hch]; exact hωe
        exact ⟨h1, h2⟩
      -- Check `slabOpenGraph 1 ω_inf` adjacency.
      have hslab_u : inSlab d 1 (embedGridVert (d := d) R (w.getVert j)) := by
        intro i hi
        have hmem := embedGridVert_mem_slab (d := d) R (w.getVert j)
        rw [mem_slabBoxVertFinset_iff] at hmem
        have hmi := hmem i
        rw [if_neg (by omega)] at hmi
        exact hmi
      have hslab_v : inSlab d 1 (embedGridVert (d := d) R (w.getVert (j + 1))) := by
        intro i hi
        have hmem := embedGridVert_mem_slab (d := d) R (w.getVert (j + 1))
        rw [mem_slabBoxVertFinset_iff] at hmem
        have hmi := hmem i
        rw [if_neg (by omega)] at hmi
        exact hmi
      have hnn_e : latAdj (embedGridVert (d := d) R e.src) (embedGridVert (d := d) R e.dst) := by
        rw [← embedGridEdge_stepVertex hd R e]
        refine ⟨(embedGridEdge hd R e).2, fun j hj => ?_, ?_⟩
        · simp only [stepVertex, embedGridEdge] at hj ⊢
          rw [Function.update_of_ne hj]
        · simp only [stepVertex, embedGridEdge]
          rw [Function.update_self]
          ring_nf; norm_num
      refine ⟨hslab_u, hslab_v, ?_⟩
      rcases hend with ⟨hsrc, hdst⟩ | ⟨hdst, hsrc⟩
      · rw [← hsrc, ← hdst]
        exact ⟨hnn_e, hopen_pair⟩
      · rw [← hsrc, ← hdst]
        have hnn_symm : latAdj (embedGridVert (d := d) R e.dst) (embedGridVert (d := d) R e.src) := by
          rcases hnn_e with ⟨i, hrest, hdiff⟩
          exact ⟨i, fun j hj => (hrest j hj).symm, by rw [abs_sub_comm]; exact hdiff⟩
        exact ⟨hnn_symm, hopen_pair.2, hopen_pair.1⟩
    -- Build `isWalkList` from `hstep_adj`.
    have hwalk_aux : ∀ (j m : ℕ), j + m ≤ k →
        isWalkList (slabOpenGraph 1 ω_inf)
          (embedGridVert R (w.getVert j))
          (embedGridVert R (w.getVert (j + m)))
          ((List.range' j m).map fun t => embedGridVert R (w.getVert (t + 1))) := by
      intro j m
      induction m generalizing j with
      | zero => intro _; simp [isWalkList]
      | succ m ih =>
        intro hjm
        simp only [List.range'_succ, List.map_cons, isWalkList]
        refine ⟨hstep_adj j (by omega), ?_⟩
        have hnext := ih (j + 1) (by omega)
        have heq : j + 1 + m = j + (m + 1) := by omega
        rwa [heq] at hnext
    have hmain := hwalk_aux 0 k (by omega)
    rw [List.range'_eq_map_range, zero_add, SimpleGraph.Walk.getVert_zero, embedGridVert_center] at hmain
    simpa [l] using hmain

/-- **Supercritical Slab Percolation for `freeSlabFKMeasure` (`k = 1`, `d ≥ 2`)**:
    Whenever `2 ≤ d`, `1 ≤ q`, and `215 * q / (215 * q + 1) ≤ p < 1`,
    `freeSlabFKMeasure d 1 hp0 hp1 hq (slabPercolationEvent d 1) ≥ ENNReal.ofReal (1 / 2) > 0`. -/
theorem freeSlabFKMeasure_percolates_of_large_p {d : ℕ} (hd : 2 ≤ d)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hp_large : 215 * q / (215 * q + 1) ≤ p) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      freeSlabFKMeasure d 1 hp0 hp1 hq (slabPercolationEvent d 1) := by
  classical
  let r : ℝ := p / (p + q * (1 - p))
  have hden_pos : 0 < p + q * (1 - p) := by nlinarith
  have hr0 : 0 < r := div_pos hp0 hden_pos
  have hr1 : r < 1 := by
    rw [div_lt_one hden_pos]
    nlinarith
  have h1r : 1 - r ≤ 1 / 216 := by
    have hden2 : 0 < 215 * q + 1 := by linarith
    have h215 : 215 * q ≤ p * (215 * q + 1) := (div_le_iff₀ hden2).mp hp_large
    have h1r_eq : 1 - r = q * (1 - p) / (p + q * (1 - p)) := by
      simp only [r]
      field_simp [hden_pos.ne']
      ring
    rw [h1r_eq, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 216)]
    linarith
  -- Step 1: For every `R : ℕ`, `freeSlabFKMeasure d 1 (slabReachFar d 1 R) ≥ ofReal (1 / 2)`.
  have hreach_ge : ∀ R : ℕ,
      ENNReal.ofReal (1 / 2 : ℝ) ≤
        freeSlabFKMeasure d 1 hp0 hp1 hq (slabReachFar d 1 R) := by
    intro R
    let N := max (R + 1) ((2 * R + 3) ^ 2)
    have hA_sub : slabReachFarInBox d 1 R N ⊆ slabReachFar d 1 R := by
      rw [← iUnion_slabReachFarInBox]
      exact Set.subset_iUnion (slabReachFarInBox d 1 R) N
    refine le_trans ?_ (measure_mono hA_sub)
    -- Pass to the limit `n → ∞` using `freeSlabFKMeasure_tendsto` on the cylinder `slabReachFarInBox d 1 R N`.
    have htend := freeSlabFKMeasure_tendsto d 1 hp0 hp1 hq
      (isCylinder_slabReachFarInBox d 1 R N)
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (1 / 2 : ℝ) ≤
          freeEdgeFKMeasure d (slabBoxEdgeFinset d 1 n) p q hp0 hp1 (by linarith) (slabReachFarInBox d 1 R N) := by
      filter_upwards [eventually_ge_atTop (R + 1)] with n hn
      -- Stochastic domination: `fkDist ≥_st bernoulliDist r` on `slabBoxEdgeFinset d 1 n`.
      unfold freeEdgeFKMeasure
      rw [embedFinDist_apply_eq_ofReal_expect _ _ _ (isCylinder_slabReachFarInBox d 1 R N).measurableSet]
      apply ENNReal.ofReal_le_ofReal
      let f_ind : (↥(slabBoxEdgeFinset d 1 n) → Bool) → ℝ := fun ω =>
        if embedConfig (freeEdgeMap d (slabBoxEdgeFinset d 1 n)) (allClosedConfig d) ω ∈
            slabReachFarInBox d 1 R N then 1 else 0
      have hf_inc : IsIncreasing f_ind := by
        intro ω₁ ω₂ hle
        dsimp only [f_ind]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          exact h2 (increasing_slabReachFarInBox d 1 R N
            (embedConfig_mono (freeEdgeMap d (slabBoxEdgeFinset d 1 n)) (allClosedConfig d) hle) h1)
        · norm_num
        · exact le_rfl
      have hdom := fk_dom_bernoulli_lb (freeEdgeEnds d (slabBoxEdgeFinset d 1 n)) hp0 hp1 hq f_ind hf_inc

      calc (1 / 2 : ℝ)
          ≤ (bernoulliDist (E := GridEdge 2 (n2 R)) r hr0 hr1).expect
              (fun ω_g => if GridConnOff (peierlsRawBlock R ω_g) (centerVert R) (originVert R) then (1 : ℝ) else 0) :=
            bernoulli_2d_conn_ge_half R hr0 hr1 h1r
        _ = (bernoulliDist (E := ↥(slabBoxEdgeFinset d 1 n)) r hr0 hr1).expect
              (fun ω => if GridConnOff (peierlsRawBlock R (restrictSlabToGrid hd hn ω))
                (centerVert R) (originVert R) then (1 : ℝ) else 0) :=
            (bernoulli_expect_restrictSlabToGrid hd hn hr0 hr1 _).symm
        _ ≤ (bernoulliDist (E := ↥(slabBoxEdgeFinset d 1 n)) r hr0 hr1).expect f_ind := by
            unfold FinDist.expect
            apply Finset.sum_le_sum
            intro ω _
            apply mul_le_mul_of_nonneg_left _ ((bernoulliDist r hr0 hr1).nonneg ω)
            dsimp only [f_ind]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso
              exact h2 (gridConnOff_implies_slabReachFarInBox hd hn (allClosedConfig d) ω h1)
            · norm_num
            · exact le_rfl
        _ ≤ (fkDist (freeEdgeEnds d (slabBoxEdgeFinset d 1 n)) p q hp0 hp1 (by linarith)).expect f_ind := hdom
    exact ge_of_tendsto htend hev
  -- Step 2: Take the decreasing intersection over `R : ℕ`.
  have hprob : IsProbabilityMeasure (freeSlabFKMeasure d 1 hp0 hp1 hq) :=
    freeSlabFKMeasure_prob d 1 hp0 hp1 hq
  rw [← iInter_slabReachFar d 1]
  have hmeas_slab : ∀ R : ℕ, MeasurableSet (slabReachFar d 1 R) := fun R => by
    rw [← iUnion_slabReachFarInBox]
    exact MeasurableSet.iUnion fun N => (isCylinder_slabReachFarInBox d 1 R N).measurableSet
  rw [(slabReachFar_anti d 1).directed_ge.measure_iInter
    (fun R => (hmeas_slab R).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hreach_ge

end SlabTransfer

/-! ## Section 6: Upper Bound on `p̂_c` and Unified Nontrivial Phase Transition -/

section NontrivialPhaseTransition

/-- Upper bound `p̂_c ≤ 215 * q / (215 * q + 1)` for `freeFKFamily d q hd hq`. -/
theorem freeFKFamily_p_hat_c_le (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (freeFKFamily d q hd hq).toPercolationModel.p_hat_c ≤
      (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hbound_lt : (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hbound_pos : 0 < (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) := by positivity
  apply le_of_forall_pos_le_add
  intro ε hε
  let p₀ := min ((215 * (q : ℝ)) / (215 * (q : ℝ) + 1) + ε / 2)
    (((215 * (q : ℝ)) / (215 * (q : ℝ) + 1) + 1) / 2)
  have hp₀_ge : (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) ≤ p₀ := by
    apply le_min <;> linarith
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le hbound_pos hp₀_ge
  have hp₀_lt1 : p₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hp₀_le : p₀ ≤ (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) + ε :=
    le_trans (min_le_left _ _) (by linarith)
  have hslab_pos : 0 < (freeFKFamily d q hd hq).toPercolationModel.θ_hat 1 p₀ := by
    have hμ : (freeFKFamily d q hd hq).μ_slab 1 p₀ =
        freeSlabFKMeasure d 1 hp₀_pos hp₀_lt1 hq1 := by
      unfold freeFKFamily extendUnitIntervalMeasure
      dsimp only
      rw [dif_pos hp₀_pos, dif_pos hp₀_lt1]
    have hge := freeSlabFKMeasure_percolates_of_large_p (by omega : 2 ≤ d) hp₀_pos hp₀_lt1 hq1 hp₀_ge
    have hprob := freeSlabFKMeasure_prob d 1 hp₀_pos hp₀_lt1 hq1
    have htoReal : (ENNReal.ofReal (1 / 2 : ℝ)).toReal ≤
        (freeSlabFKMeasure d 1 hp₀_pos hp₀_lt1 hq1 (slabPercolationEvent d 1)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hge
    rw [ENNReal.toReal_ofReal (by norm_num)] at htoReal
    change 0 < ((freeFKFamily d q hd hq).μ_slab 1 p₀ (slabPercolationEvent d 1)).toReal
    rw [hμ]
    exact lt_of_lt_of_le (by norm_num) htoReal
  have hle_p0 : (freeFKFamily d q hd hq).toPercolationModel.p_hat_c ≤ p₀ :=
    csInf_le (freeFKFamily d q hd hq).toPercolationModel.slabSet_bddBelow
      ⟨⟨le_of_lt hp₀_pos, le_of_lt hp₀_lt1⟩, 1, le_rfl, hslab_pos⟩
  exact le_trans hle_p0 hp₀_le

/-- Upper bound `p̂_c ≤ 215 * q / (215 * q + 1)` for `wiredFKFamily d q hd hq`. -/
theorem wiredFKFamily_p_hat_c_le (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (wiredFKFamily d q hd hq).toPercolationModel.p_hat_c ≤
      (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) := by
  have hθ : ∀ k p, (wiredFKFamily d q hd hq).toPercolationModel.θ_hat k p =
      (freeFKFamily d q hd hq).toPercolationModel.θ_hat k p := fun _ _ => rfl
  simpa only [PercolationModel.p_hat_c, hθ] using freeFKFamily_p_hat_c_le d q hd hq

theorem freeFKFamily_p_hat_c_lt_one (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (freeFKFamily d q hd hq).toPercolationModel.p_hat_c < 1 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlt : (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact lt_of_le_of_lt (freeFKFamily_p_hat_c_le d q hd hq) hlt

theorem wiredFKFamily_p_hat_c_lt_one (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    (wiredFKFamily d q hd hq).toPercolationModel.p_hat_c < 1 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlt : (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact lt_of_le_of_lt (wiredFKFamily_p_hat_c_le d q hd hq) hlt

/-- **Unified Nontrivial Phase Transition Theorem on Concrete `ℤ^d` FK Models (`d ≥ 3, q ≥ 2`)**:
    For both the canonical free-boundary family `freeFKFamily d q hd hq` and the canonical
    wired-boundary family `wiredFKFamily d q hd hq`, the bulk and slab critical points satisfy
    the strict nontrivial chain
    `0 < 1 / (2 * d) ≤ p_c ≤ p̂_c ≤ 215 * q / (215 * q + 1) < 1`. -/
theorem nontrivial_phase_transition_fk (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    let M0 := (freeFKFamily d q hd hq).toPercolationModel
    let M1 := (wiredFKFamily d q hd hq).toPercolationModel
    (0 < (1 : ℝ) / (2 * (d : ℝ)) ∧
     (1 : ℝ) / (2 * (d : ℝ)) ≤ M0.p_c ∧
     M0.p_c ≤ M0.p_hat_c ∧
     M0.p_hat_c ≤ (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) ∧
     (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) < 1) ∧
    (0 < (1 : ℝ) / (2 * (d : ℝ)) ∧
     (1 : ℝ) / (2 * (d : ℝ)) ≤ M1.p_c ∧
     M1.p_c ≤ M1.p_hat_c ∧
     M1.p_hat_c ≤ (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) ∧
     (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) < 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hlow_pos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hhi_lt1 : (215 * (q : ℝ)) / (215 * (q : ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact
    ⟨⟨hlow_pos, freeFKFamily_p_c_ge d q hd hq, freeFKFamily_p_c_le_p_hat_c d q hd hq,
      freeFKFamily_p_hat_c_le d q hd hq, hhi_lt1⟩,
     ⟨hlow_pos, wiredFKFamily_p_c_ge d q hd hq, wiredFKFamily_p_c_le_p_hat_c d q hd hq,
      wiredFKFamily_p_hat_c_le d q hd hq, hhi_lt1⟩⟩

end NontrivialPhaseTransition

end SlabPercolation
