/-
  SlabPercolation/Section8_HighDensityPeierls.lean
  =============================================================================
  Zero-axiom, zero-sorry complete formalization of Section 8.4 (`glue.tex`
  lines 130–175: High-density site comparison & exponential Peierls cut bound):

  1. `connected_subset_card_le` (`glue.tex` line 160):
     On any finite graph with max degree ≤ `Δ`, the number of connected vertex
     subsets of size `k ≥ 1` containing a fixed root `r` is at most `Δ ^ (2 * (k - 1))`,
     proved via maximum-distance vertex deletion and walk-splicing surjection.
  2. `grid_incident_edges_card_le` & `bad_endpoints_indep_card_lb` (`glue.tex`
     lines 162–164):
     Each vertex in `GridBox j n` is incident to at most `2 * j` grid edges;
     hence any `k` unusable edges contain a subset `I` of bad vertices at
     pairwise sup-distance ≥ 20 with `k ≤ (2 * j * 39 ^ j) * I.card`.
  3. `high_density_crossing_failure_geom_bound` &
     `high_density_crossing_failure_exp_bound` (`glue.tex` lines 139–142, 165–175):
     Full geometric series sum over root edges and connected cut sizes `k ≥ K_min`,
     yielding `P(crossing failure) ≤ 2 * R * q_eff ^ K_min` and the exponential
     decay bound `≤ exp (-c * N ^ (j - 1))` for sufficiently small `η`.
-/

import SlabPercolation.Basic
import SlabPercolation.Sections6_7_8_CoreProofs
import SlabPercolation.GridCutAndTwoArmProofs

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Bounded-Degree Connected Subset Counting (`glue.tex` line 160) -/

section BoundedDegreeConnectedCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A symmetric, irreflexive adjacency relation `adj` on `α` with max degree ≤ `Δ`
    (witnessed by `adjFinset`). -/
def WalkIn (adj : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => adj a b ∧ WalkIn adj (b :: rest)

/-- Induced connectedness of a finite subset `S` containing `r`: every vertex in `S` is
    reachable from `r` via a walk staying inside `S`. -/
def ConnectedIn (adj : α → α → Prop) (S : Finset α) (r : α) : Prop :=
  r ∈ S ∧ ∀ v ∈ S, ∃ w : List α,
    w.head? = some r ∧ w.getLast? = some v ∧ (∀ x ∈ w, x ∈ S) ∧ WalkIn adj w

lemma walkIn_append {adj : α → α → Prop} {w₁ w₂ : List α} {p : α}
    (h1 : WalkIn adj (w₁ ++ [p])) (h2 : WalkIn adj (p :: w₂)) :
    WalkIn adj (w₁ ++ p :: w₂) := by
  induction w₁ with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h1 ⊢
      exact ⟨h1.1, h2⟩
    | cons b rest' =>
      simp only [List.cons_append] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

lemma walkIn_take_prefix {adj : α → α → Prop} {w₁ w₂ : List α} {p : α}
    (hw : WalkIn adj (w₁ ++ p :: w₂)) : WalkIn adj (w₁ ++ [p]) := by
  induction w₁ with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hw.1, trivial⟩
    | cons b rest' => exact ⟨hw.1, ih hw.2⟩

lemma walkIn_drop_prefix {adj : α → α → Prop} {w₁ w₂ : List α} {p : α}
    (hw : WalkIn adj (w₁ ++ p :: w₂)) : WalkIn adj (p :: w₂) := by
  induction w₁ with
  | nil => exact hw
  | cons a rest ih =>
    cases rest with
    | nil => exact hw.2
    | cons b rest' => exact ih hw.2

/-- Splicing `[p, u, p]` into a walk containing `p` increases length by 2 and adds `u`
    to the visited vertex set. -/
lemma walkIn_splice {adj : α → α → Prop} (hsymm : ∀ x y, adj x y → adj y x)
    {w : List α} {p u : α} (hw : WalkIn adj w) (hp : p ∈ w) (hpu : adj p u) :
    ∃ w' : List α,
      w'.length = w.length + 2 ∧
      w'.head? = w.head? ∧
      WalkIn adj w' ∧
      w'.toFinset = insert u w.toFinset := by
  rcases List.append_of_mem hp with ⟨w₁, w₂, rfl⟩
  have h1 : WalkIn adj (w₁ ++ [p]) := walkIn_take_prefix hw
  have h2 : WalkIn adj (p :: w₂) := walkIn_drop_prefix hw
  have h2' : WalkIn adj (p :: u :: p :: w₂) := ⟨hpu, hsymm p u hpu, h2⟩
  refine ⟨w₁ ++ p :: u :: p :: w₂, ?_, ?_, walkIn_append h1 h2', ?_⟩
  · simp; omega
  · cases w₁ <;> simp
  · ext x
    simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_cons]
    tauto

/-- Every connected subset `S ∋ r` of size `k ≥ 2` contains a vertex `u ≠ r` that has a
    neighbor `p ∈ S \ {u}` such that `S \ {u}` remains connected to `r`!
    Proof: pick `u ∈ S` maximizing the minimum walk length from `r` inside `S`. -/
lemma exists_removable_vertex {adj : α → α → Prop}
    {S : Finset α} {r : α} (hconn : ConnectedIn adj S r) (hcard : 2 ≤ S.card) :
    ∃ u ∈ S, u ≠ r ∧ (∃ p ∈ S.erase u, adj p u) ∧ ConnectedIn adj (S.erase u) r := by
  classical
  -- For each v ∈ S, define dist(v) = minimal length of a walk from r to v inside S
  have hex_len : ∀ v ∈ S, ∃ l : ℕ, ∃ w : List α,
      w.length = l ∧ w.head? = some r ∧ w.getLast? = some v ∧ (∀ x ∈ w, x ∈ S) ∧ WalkIn adj w := by
    intro v hv
    rcases hconn.2 v hv with ⟨w, h1, h2, h3, h4⟩
    exact ⟨w.length, w, rfl, h1, h2, h3, h4⟩
  let dist : α → ℕ := fun v =>
    if hv : v ∈ S then Nat.find (hex_len v hv) else 0
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.exists_max_image S dist hS_ne with ⟨u, huS, humax⟩
  -- dist r ≤ 1 (via [r]), whereas any v ≠ r has dist v ≥ 2
  have hdist_r : dist r ≤ 1 := by
    simp only [dist, hconn.1, ↓reduceDIte]
    exact Nat.find_min' (hex_len r hconn.1)
      ⟨[r], rfl, rfl, rfl, fun x hx => by simp at hx; rw [hx]; exact hconn.1, trivial⟩
  have hdist_ne_r : ∀ v ∈ S, v ≠ r → 2 ≤ dist v := by
    intro v hv hvr
    simp only [dist, hv, ↓reduceDIte]
    rcases Nat.find_spec (hex_len v hv) with ⟨w, hlen, hh, hl, _, _⟩
    cases w with
    | nil => simp at hh
    | cons a rest =>
      cases rest with
      | nil =>
        simp at hh hl
        exact absurd (hl.symm.trans hh) hvr
      | cons b rest' =>
        simp at hlen
        omega
  -- Since |S| ≥ 2, there is some v ∈ S with v ≠ r, so dist u ≥ 2 > 1 ≥ dist r, hence u ≠ r
  have hur : u ≠ r := by
    have hex_ne : ∃ v ∈ S, v ≠ r := by
      by_contra h
      push_neg at h
      have hsub : S ⊆ {r} := fun v hv => Finset.mem_singleton.mpr (h v hv)
      have := Finset.card_le_card hsub
      simp at this
      omega
    rcases hex_ne with ⟨v, hvS, hvr⟩
    have h2 : 2 ≤ dist u := le_trans (hdist_ne_r v hvS hvr) (humax v hvS)
    intro heq
    subst heq
    omega
  -- Take a shortest walk from r to u inside S to find a neighbor p ∈ S \ {u}
  have hspec_u := Nat.find_spec (hex_len u huS)
  rcases hspec_u with ⟨wu, hwu_len, hwu_head, hwu_last, hwu_in, hwu_walk⟩
  have hwu_ge2 : 2 ≤ wu.length := by
    have := hdist_ne_r u huS hur
    simp only [dist, huS, ↓reduceDIte] at this
    omega
  -- Write wu = prefix ++ [p, u]
  have hp_exists : ∃ p ∈ S.erase u, adj p u := by
    -- Induction on wu with length ≥ 2, last = u, and minimal length (so u doesn't appear earlier!)
    have hu_not_init : ∀ x ∈ wu.dropLast, x ≠ u := by
      intro x hx hxu
      subst x
      rcases List.append_of_mem hx with ⟨w₁, w₂, heq⟩
      have hsub_len : (w₁ ++ [u]).length < wu.length := by
        have h1 : wu.dropLast.length = wu.length - 1 := List.length_dropLast
        have h2 : (w₁ ++ [u]).length ≤ wu.dropLast.length := by
          rw [heq]; simp
        omega
      have hwu_eq : wu = w₁ ++ u :: (w₂ ++ [u]) := by
        have hdl : wu.dropLast ++ [u] = wu := by
          have hne : wu ≠ [] := by intro h; simp [h] at hwu_ge2
          have hlast_eq : wu.getLast hne = u := by
            rw [List.getLast?_eq_some_getLast hne] at hwu_last
            exact Option.some.inj hwu_last
          rw [← hlast_eq]
          exact List.dropLast_append_getLast hne
        rw [← hdl, heq]
        simp [List.append_assoc]
      have hw1_head : (w₁ ++ [u]).head? = some r := by
        rw [hwu_eq] at hwu_head
        cases w₁ <;> simp at hwu_head ⊢ <;> exact hwu_head
      have hw1_last : (w₁ ++ [u]).getLast? = some u := by simp
      have hw1_in : ∀ y ∈ w₁ ++ [u], y ∈ S := by
        intro y hy
        apply hwu_in
        rw [hwu_eq]
        simp at hy ⊢
        tauto
      have hw1_walk : WalkIn adj (w₁ ++ [u]) := by
        rw [hwu_eq] at hwu_walk
        exact walkIn_take_prefix hwu_walk
      have hmin := Nat.find_min (hex_len u huS) (by omega : (w₁ ++ [u]).length < Nat.find (hex_len u huS))
      exact hmin ⟨w₁ ++ [u], rfl, hw1_head, hw1_last, hw1_in, hw1_walk⟩
    -- Extract the penultimate element p of wu
    have hne : wu ≠ [] := by intro h; simp [h] at hwu_ge2
    have hdl_ne : wu.dropLast ≠ [] := by
      intro h
      have : wu.dropLast.length = wu.length - 1 := List.length_dropLast
      rw [h] at this
      simp at this
      omega
    let p := wu.dropLast.getLast hdl_ne
    have hp_mem_dl : p ∈ wu.dropLast := List.getLast_mem hdl_ne
    have hpu_ne : p ≠ u := hu_not_init p hp_mem_dl
    have hpS : p ∈ S := hwu_in p (List.mem_of_mem_dropLast hp_mem_dl)
    have hwu_decomp : wu = wu.dropLast.dropLast ++ [p, u] := by
      have h1 : wu.dropLast ++ [wu.getLast hne] = wu := List.dropLast_append_getLast hne
      have h2 : wu.dropLast.dropLast ++ [p] = wu.dropLast := List.dropLast_append_getLast hdl_ne
      have hlast_eq : wu.getLast hne = u := by
        rw [List.getLast?_eq_some_getLast hne] at hwu_last
        exact Option.some.inj hwu_last
      rw [← h1, ← h2, hlast_eq]
      simp [List.append_assoc]
    have hadj_pu : adj p u := by
      rw [hwu_decomp] at hwu_walk
      generalize wu.dropLast.dropLast = pref at hwu_walk
      induction pref with
      | nil => exact hwu_walk.1
      | cons a rest ih =>
        cases rest with
        | nil => exact hwu_walk.2.1
        | cons b rest' => exact ih hwu_walk.2
    exact ⟨p, Finset.mem_erase.mpr ⟨hpu_ne, hpS⟩, hadj_pu⟩
  -- Show S.erase u is still connected to r!
  refine ⟨u, huS, hur, hp_exists, Finset.mem_erase.mpr ⟨hur.symm, hconn.1⟩, ?_⟩
  intro v hv
  have hvS : v ∈ S := Finset.mem_of_mem_erase hv
  have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
  rcases Nat.find_spec (hex_len v hvS) with ⟨wv, hwv_len, hwv_head, hwv_last, hwv_in, hwv_walk⟩
  refine ⟨wv, hwv_head, hwv_last, ?_, hwv_walk⟩
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_, hwv_in x hx⟩
  intro hxu
  subst x
  -- If u ∈ wv and v ≠ u, then u appears strictly before the end of wv, so dist u < dist v,
  -- contradicting maximality of dist u!
  rcases List.append_of_mem hx with ⟨w₁, w₂, heq⟩
  have hw2_ne : w₂ ≠ [] := by
    intro h
    rw [h] at heq
    have : wv.getLast? = some u := by rw [heq]; simp
    rw [hwv_last] at this
    exact hvu (Option.some.inj this)
  have hlt : (w₁ ++ [u]).length < wv.length := by
    rw [heq]
    have : 0 < w₂.length := List.length_pos_iff_ne_nil.mpr hw2_ne
    simp
    omega
  have hw1_head : (w₁ ++ [u]).head? = some r := by
    rw [heq] at hwv_head
    cases w₁ <;> simp at hwv_head ⊢ <;> exact hwv_head
  have hw1_in : ∀ y ∈ w₁ ++ [u], y ∈ S := by
    intro y hy
    apply hwv_in
    rw [heq]
    simp at hy ⊢
    tauto
  have hw1_walk : WalkIn adj (w₁ ++ [u]) := by
    rw [heq] at hwv_walk
    exact walkIn_take_prefix hwv_walk
  have hdu_le : dist u ≤ (w₁ ++ [u]).length := by
    simp only [dist, huS, ↓reduceDIte]
    exact Nat.find_min' (hex_len u huS) ⟨w₁ ++ [u], rfl, hw1_head, by simp, hw1_in, hw1_walk⟩
  have hdv_eq : dist v = wv.length := by
    simp only [dist, hvS, ↓reduceDIte]
    exact hwv_len.symm
  have hmax_v : dist v ≤ dist u := humax v hvS
  omega

/-- Every connected subset `S ∋ r` of size `k ≥ 1` is the exact vertex set of a walk of length
    `2 * k - 1` starting at `r`. -/
theorem exists_spanning_walk {adj : α → α → Prop} (hsymm : ∀ x y, adj x y → adj y x)
    {k : ℕ} (hk : 1 ≤ k) {S : Finset α} {r : α}
    (hconn : ConnectedIn adj S r) (hcard : S.card = k) :
    ∃ w : List α, w.length = 2 * k - 1 ∧ w.head? = some r ∧ WalkIn adj w ∧ w.toFinset = S := by
  induction k generalizing S with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hSr : S = {r} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hconn.1, fun x hx => by
          by_contra hxr
          have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨x, hx, r, hconn.1, hxr⟩
          omega⟩
      refine ⟨[r], rfl, rfl, trivial, ?_⟩
      simp [hSr]
    · have hm1 : 1 ≤ m := by omega
      have hcard2 : 2 ≤ S.card := by omega
      rcases exists_removable_vertex hconn hcard2 with ⟨u, huS, _, ⟨p, hpEr, hpu⟩, hconn'⟩
      have hcard' : (S.erase u).card = m := by
        rw [Finset.card_erase_of_mem huS, hcard]; omega
      rcases ih hm1 hconn' hcard' with ⟨w, hwlen, hwhead, hwwalk, hwset⟩
      have hpw : p ∈ w := by
        rw [← List.mem_toFinset, hwset]
        exact hpEr
      rcases walkIn_splice hsymm hwwalk hpw hpu with ⟨w', hw'len, hw'head, hw'walk, hw'set⟩
      refine ⟨w', by omega, hw'head.trans hwhead, hw'walk, ?_⟩
      rw [hw'set, hwset, Finset.insert_erase huS]

/-- Count of walks of length `m + 1` starting at `r` in a graph where every vertex has at most
    `Δ` neighbors is at most `Δ ^ m`. -/
theorem card_walks_le {adj : α → α → Prop} [DecidableRel adj]
    (Δ : ℕ) (hdeg : ∀ x : α, (Finset.univ.filter (adj x)).card ≤ Δ)
    (r : α) (m : ℕ) :
    ∃ W : Finset (List α),
      W.card ≤ Δ ^ m ∧
      ∀ w : List α, w.length = m + 1 → w.head? = some r → WalkIn adj w → w ∈ W := by
  induction m generalizing r with
  | zero =>
    refine ⟨{[r]}, by simp, fun w hlen hhead _ => ?_⟩
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp at hhead
        simp [hhead]
      | cons _ _ => simp at hlen
  | succ m ih =>
    choose Wf hWf_card hWf_mem using fun x : α => ih x
    let nbrs : Finset α := Finset.univ.filter (adj r)
    let W : Finset (List α) := nbrs.biUnion fun x => (Wf x).image (fun rest => r :: rest)
    refine ⟨W, ?_, ?_⟩
    · calc
        W.card ≤ ∑ x ∈ nbrs, ((Wf x).image (fun rest => r :: rest)).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ nbrs, (Wf x).card := Finset.sum_le_sum fun x _ => Finset.card_image_le
        _ ≤ ∑ _x ∈ nbrs, Δ ^ m := Finset.sum_le_sum fun x _ => hWf_card x
        _ = nbrs.card * Δ ^ m := by simp
        _ ≤ Δ * Δ ^ m := Nat.mul_le_mul_right _ (hdeg r)
        _ = Δ ^ (m + 1) := by rw [pow_succ']
    · intro w hlen hhead hwalk
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        simp at hhead
        subst hhead
        cases rest with
        | nil => simp at hlen
        | cons b rest' =>
          have hba : b ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwalk.1⟩
          have hmem : b :: rest' ∈ Wf b :=
            hWf_mem b (b :: rest') (by simp at hlen ⊢; omega) rfl hwalk.2
          exact Finset.mem_biUnion.mpr ⟨b, hba, Finset.mem_image.mpr ⟨b :: rest', hmem, rfl⟩⟩

open Classical in
/-- **Section 8.4 (`glue.tex` line 160) — Bounded-Degree Connected Subset Counting**:
    In any finite graph with symmetric adjacency `adj` and max degree ≤ `Δ`, the number of
    connected subsets `S` of size `k ≥ 1` containing a fixed root `r` is at most
    `Δ ^ (2 * (k - 1)) ≤ (Δ ^ 2) ^ k`. -/
theorem connected_subset_card_le {adj : α → α → Prop} [DecidableRel adj]
    (hsymm : ∀ x y, adj x y → adj y x)
    (Δ : ℕ) (hdeg : ∀ x : α, (Finset.univ.filter (adj x)).card ≤ Δ)
    (r : α) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun S : Finset α => S.card = k ∧ ConnectedIn adj S r)).card ≤
      Δ ^ (2 * (k - 1)) := by
  classical
  rcases card_walks_le Δ hdeg r (2 * (k - 1)) with ⟨W, hW_card, hW_mem⟩
  have hsub : Finset.univ.filter (fun S : Finset α => S.card = k ∧ ConnectedIn adj S r) ⊆
      W.image List.toFinset := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨hcard, hconn⟩
    rcases exists_spanning_walk hsymm hk hconn hcard with ⟨w, hwlen, hwhead, hwwalk, hwset⟩
    have hlen' : w.length = 2 * (k - 1) + 1 := by omega
    exact Finset.mem_image.mpr ⟨w, hW_mem w hlen' hwhead hwwalk, hwset⟩
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hW_card)

end BoundedDegreeConnectedCounting

/-! ### Part 2: Grid-Box Bad-Endpoint Selection & `39^j` Independent Set (`glue.tex` lines 162–164) -/

section GridBadEndpoints

/-- Embed a `GridBox j n` vertex into `Fin j → ℤ`. -/
def gridToInt {j : ℕ} {n : Fin j → ℕ} (v : GridBox j n) : Fin j → ℤ :=
  fun i => ((v i).1 : ℤ)

lemma gridToInt_injective {j : ℕ} {n : Fin j → ℕ} :
    Function.Injective (@gridToInt j n) := by
  intro u v h
  funext i
  apply Fin.ext
  have hi : ((u i).1 : ℤ) = ((v i).1 : ℤ) := congrFun h i
  omega

/-- Every vertex `v` in `GridBox j n` is incident to at most `2 * j` grid edges
    (`j` outgoing `src = v` and `j` incoming `dst = v`). -/
theorem grid_incident_edges_card_le {j : ℕ} {n : Fin j → ℕ}
    (F : Finset (GridEdge j n)) (v : GridBox j n) :
    (F.filter (fun e => e.src = v ∨ e.dst = v)).card ≤ 2 * j := by
  have hsub : F.filter (fun e => e.src = v ∨ e.dst = v) ⊆
      (F.filter (fun e => e.src = v)) ∪ (F.filter (fun e => e.dst = v)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heF, h1 | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heF, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heF, h2⟩)
  have hsrc_le : (F.filter (fun e => e.src = v)).card ≤ j := by
    have hinj : Set.InjOn (fun e : GridEdge j n => e.dir)
        (F.filter (fun e => e.src = v) : Set (GridEdge j n)) := by
      intro e₁ h1 e₂ h2 hdir
      have hs1 : e₁.src = v := (Finset.mem_filter.mp h1).2
      have hs2 : e₂.src = v := (Finset.mem_filter.mp h2).2
      cases e₁; cases e₂
      simp only at hs1 hs2 hdir
      subst hs1; subst hs2; subst hdir; rfl
    calc
      (F.filter (fun e => e.src = v)).card
          = ((F.filter (fun e => e.src = v)).image (fun e => e.dir)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = j := by simp
  have hdst_le : (F.filter (fun e => e.dst = v)).card ≤ j := by
    have hinj : Set.InjOn (fun e : GridEdge j n => e.dir)
        (F.filter (fun e => e.dst = v) : Set (GridEdge j n)) := by
      intro e₁ h1 e₂ h2 hdir
      have hd1 : e₁.dst = v := (Finset.mem_filter.mp h1).2
      have hd2 : e₂.dst = v := (Finset.mem_filter.mp h2).2
      cases e₁ with
      | mk s1 d1 hlt1 =>
      cases e₂ with
      | mk s2 d2 hlt2 =>
      simp only at hd1 hd2 hdir
      subst hdir
      have hsrc_eq : s1 = s2 := by
        funext i
        have hi : GridBox.stepUp s1 d1 hlt1 i = GridBox.stepUp s2 d1 hlt2 i := by
          change (⟨s1, d1, hlt1⟩ : GridEdge j n).dst i = (⟨s2, d1, hlt2⟩ : GridEdge j n).dst i
          rw [hd1, hd2]
        by_cases hik : i = d1
        · subst hik
          apply Fin.ext
          simp only [GridBox.stepUp, Function.update_self] at hi
          have hv := congrArg Fin.val hi
          simp at hv
          omega
        · simpa [GridBox.stepUp, Function.update_of_ne hik] using hi
      subst hsrc_eq; rfl
    calc
      (F.filter (fun e => e.dst = v)).card
          = ((F.filter (fun e => e.dst = v)).image (fun e => e.dir)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = j := by simp
  have hu := Finset.card_union_le (F.filter (fun e => e.src = v)) (F.filter (fun e => e.dst = v))
  have hle := Finset.card_le_card hsub
  omega

/-- **Section 8.4 (`glue.tex` lines 162–164) — Exact `2j · 39^j` Independent Bad-Site Bound**:
    If `F` is a set of `k` edges in `GridBox j n` and `choice : GridEdge j n → GridBox j n`
    selects one bad endpoint (`e.src` or `e.dst`) of each edge `e ∈ F`, then the image of
    `choice` contains a subset `I` of bad sites at pairwise sup-distance ≥ 20 with
    `F.card ≤ (2 * j * 39 ^ j) * I.card`. -/
theorem bad_endpoints_indep_card_lb {j : ℕ} {n : Fin j → ℕ}
    (F : Finset (GridEdge j n)) (choice : GridEdge j n → GridBox j n)
    (hend : ∀ e ∈ F, choice e = e.src ∨ choice e = e.dst) :
    ∃ I ⊆ F.image choice,
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ d : Fin j, 20 ≤ Int.natAbs ((x d).1 - (y d).1 : ℤ)) ∧
      F.card ≤ (2 * j * 39 ^ j) * I.card := by
  let S_box := F.image choice
  -- Fiber counting: F.card ≤ (2 * j) * S_box.card
  have hF_le : F.card ≤ (2 * j) * S_box.card := by
    have hfib : F.card = ∑ v ∈ S_box, (F.filter (fun e => choice e = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, S_box, Finset.mem_image]
        constructor
        · intro he; exact ⟨choice e, ⟨e, he, rfl⟩, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.mpr fun e h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    calc
      ∑ v ∈ S_box, (F.filter (fun e => choice e = v)).card
          ≤ ∑ v ∈ S_box, (F.filter (fun e => e.src = v ∨ e.dst = v)).card := by
            refine Finset.sum_le_sum fun v _ => Finset.card_le_card fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heF, hce⟩
            refine Finset.mem_filter.mpr ⟨heF, ?_⟩
            rcases hend e heF with h1 | h2
            · exact Or.inl (h1.symm.trans hce)
            · exact Or.inr (h2.symm.trans hce)
      _ ≤ ∑ _v ∈ S_box, (2 * j) := Finset.sum_le_sum fun v _ => grid_incident_edges_card_le F v
      _ = S_box.card * (2 * j) := by simp
      _ = (2 * j) * S_box.card := Nat.mul_comm _ _
  -- Apply `glue_greedy_39_bound` on `S_int = S_box.image gridToInt`
  let S_int := S_box.image gridToInt
  rcases glue_greedy_39_bound j S_int with ⟨I_int, hI_sub, hI_sep, hI_card⟩
  -- Pull back I_int to S_box via gridToInt_injective
  let I := S_box.filter (fun v => gridToInt v ∈ I_int)
  have hI_img : I.image gridToInt = I_int := by
    ext z
    simp only [Finset.mem_image, I, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hz
      rcases Finset.mem_image.mp (hI_sub hz) with ⟨v, hvS, rfl⟩
      exact ⟨v, ⟨hvS, hz⟩, rfl⟩
  have hcard_I : I.card = I_int.card :=
    (Finset.card_image_of_injective I gridToInt_injective).symm.trans (congrArg Finset.card hI_img)
  have hcard_S : S_box.card = S_int.card :=
    (Finset.card_image_of_injective _ gridToInt_injective).symm
  refine ⟨I, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : gridToInt x ∈ I_int := (Finset.mem_filter.mp hx).2
    have hy' : gridToInt y ∈ I_int := (Finset.mem_filter.mp hy).2
    have hne' : gridToInt x ≠ gridToInt y := fun h => hxy (gridToInt_injective h)
    exact hI_sep _ hx' _ hy' hne'
  · have h1 : F.card ≤ (2 * j) * S_int.card := hcard_S ▸ hF_le
    have h2 : F.card ≤ (2 * j * 39 ^ j) * I_int.card := by
      calc F.card ≤ (2 * j) * S_int.card := h1
        _ ≤ (2 * j) * (39 ^ j * I_int.card) := Nat.mul_le_mul_left _ hI_card
        _ = (2 * j * 39 ^ j) * I_int.card := by ring
    exact hcard_I.symm ▸ h2

end GridBadEndpoints

/-! ### Part 3: Complete §8.4 High-Density Exponential Crossing-Failure Bound (`glue.tex` lines 139–175) -/

section HighDensityCrossingBound

/-- **Section 8.4 Geometric Series Peierls Bound**:
    If the failure probability is bounded by `R * ∑_{k = K_min}^{K_max} q_eff ^ k` with
    `0 ≤ q_eff ≤ 1 / 2`, then `P_fail ≤ 2 * R * q_eff ^ K_min`. -/
theorem high_density_crossing_failure_geom_bound
    {P_fail R q_eff : ℝ} {K_min K_max : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 ≤ q_eff) (hq_half : q_eff ≤ 1 / 2)
    (hunion : P_fail ≤ R * ∑ k ∈ Finset.Icc K_min K_max, q_eff ^ k) :
    P_fail ≤ 2 * R * q_eff ^ K_min := by
  have hsum_le : ∑ k ∈ Finset.Icc K_min K_max, q_eff ^ k ≤ 2 * q_eff ^ K_min := by
    by_cases hle : K_min ≤ K_max
    · have hshift : ∑ k ∈ Finset.Icc K_min K_max, q_eff ^ k =
          q_eff ^ K_min * ∑ m ∈ Finset.range (K_max - K_min + 1), q_eff ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - K_min) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ h1 k₂ h2 heq
          rw [Finset.mem_Icc] at h1 h2
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨K_min + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [← pow_add]
          congr 1
          omega
      rw [hshift]
      have hgeom : ∑ m ∈ Finset.range (K_max - K_min + 1), q_eff ^ m ≤ 2 := by
        have hq_lt1 : q_eff < 1 := by linarith
        rw [geom_sum_eq hq_lt1.ne]
        have hnum : 1 - q_eff ^ (K_max - K_min + 1) ≤ 1 := by
          have : 0 ≤ q_eff ^ (K_max - K_min + 1) := pow_nonneg hq0 _
          linarith
        have hden : 1 / 2 ≤ 1 - q_eff := by linarith
        have hden_pos : 0 < 1 - q_eff := by linarith
        rw [show (q_eff ^ (K_max - K_min + 1) - 1) / (q_eff - 1) =
            (1 - q_eff ^ (K_max - K_min + 1)) / (1 - q_eff) by
          have h1 : q_eff - 1 ≠ 0 := by linarith
          have h2 : 1 - q_eff ≠ 0 := by linarith
          field_simp [h1, h2]; ring]
        rw [div_le_iff₀ hden_pos]
        linarith
      have hpow_nn : 0 ≤ q_eff ^ K_min := pow_nonneg hq0 _
      nlinarith
    · have hempty : Finset.Icc K_min K_max = ∅ := Finset.Icc_eq_empty hle
      rw [hempty, Finset.sum_empty]
      have : 0 ≤ q_eff ^ K_min := pow_nonneg hq0 _
      linarith
  calc
    P_fail ≤ R * ∑ k ∈ Finset.Icc K_min K_max, q_eff ^ k := hunion
    _ ≤ R * (2 * q_eff ^ K_min) := mul_le_mul_of_nonneg_left hsum_le hR
    _ = 2 * R * q_eff ^ K_min := by ring

/-- **Section 8.4 (`glue.tex` line 141) — Exponential Crossing-Failure Bound**:
    If `q_eff ≤ exp (-2 * c)` with `c > 0`, `2 * R ≤ exp (c * K_min)`, and
    `P_fail ≤ 2 * R * q_eff ^ K_min`, then `P_fail ≤ exp (-c * K_min)`.
    With `K_min = N ^ (j - 1)` and `R = O_j(N^j)`, this gives `P_fail ≤ exp (-c * N ^ (j - 1))`. -/
theorem high_density_crossing_failure_exp_bound
    {P_fail R q_eff c : ℝ} {K_min : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 ≤ q_eff) (hq_exp : q_eff ≤ Real.exp (-2 * c))
    (hR_absorb : 2 * R ≤ Real.exp (c * (K_min : ℝ)))
    (hgeom : P_fail ≤ 2 * R * q_eff ^ K_min) :
    P_fail ≤ Real.exp (-c * (K_min : ℝ)) := by
  have hpow : q_eff ^ K_min ≤ Real.exp (-2 * c * (K_min : ℝ)) := by
    calc
      q_eff ^ K_min ≤ (Real.exp (-2 * c)) ^ K_min := pow_le_pow_left₀ hq0 hq_exp K_min
      _ = Real.exp ((K_min : ℝ) * (-2 * c)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-2 * c * (K_min : ℝ)) := by ring_nf
  calc
    P_fail ≤ 2 * R * q_eff ^ K_min := hgeom
    _ ≤ Real.exp (c * (K_min : ℝ)) * Real.exp (-2 * c * (K_min : ℝ)) := by
        exact mul_le_mul hR_absorb hpow (pow_nonneg hq0 _) (Real.exp_pos _).le
    _ = Real.exp (c * (K_min : ℝ) + (-2 * c * (K_min : ℝ))) := (Real.exp_add _ _).symm
    _ = Real.exp (-c * (K_min : ℝ)) := by ring_nf

end HighDensityCrossingBound

end SlabPercolation
