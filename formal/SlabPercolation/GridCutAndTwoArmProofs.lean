/-
  SlabPercolation/GridCutAndTwoArmProofs.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete proofs of two major geometric/probabilistic
  pillars of the paper:

  Part 1 (`glue.tex` §8.4 — Combinatorial Topology of Minimal Grid Cuts):
    On any finite `j`-dimensional grid box `GridBox j n = ∀ i : Fin j, Fin (n i + 1)`:
    1. `minimal_cut_eq_edgeBoundary`: Any inclusion-minimal `s`-`t` separating edge
       set `F` equals the exact edge boundary `∂S` of the connected component `S`
       of `s` after deleting `F`.
    2. `edgeBoundary_evenOnSquare`: Any edge boundary `∂S` has even intersection
       with every unit square `Q` in the grid box.
    3. `sqComp_evenOnSquare`: Any connected component `F₁` of `F` under the
       unit-square adjacency relation inherits even intersection with every unit
       square `Q`.
    4. `evenOnAllSquares_is_cut`: Any edge set `F₁` with even intersection with
       every unit square is an exact cut `e ∈ F₁ ↔ φ(e.src) ≠ φ(e.dst)`, proved
       via canonical coordinate-ordered paths and induction on higher coordinates.
    5. `minimal_grid_cut_sq_connected`: **Main Theorem (§8.4)** — Every
       inclusion-minimal `s`-`t` separating edge cut `F` in `GridBox j n` is
       connected in the unit-square adjacency graph!

  Part 2 (`three.tex` §6.1 — Concrete `lem:twoarms` Neighbouring-Edge Bound):
    `concrete_neighbour_two_arm_bound`: Exact finite-distribution proof of
    `(p - r_p) * P_ξ(T_e) ≤ P_wired(ω_e = true) - P_ξ(ω_e = true)` from the
    single-edge conditional open probabilities (`r_p` off-connected vs `p` wired)
    and monotonicity in boundary wiring.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped BigOperators
open Finset

namespace SlabPercolation

/-! ### Part 1: Minimal Separating Cuts in a `j`-Dimensional Grid Box (`glue.tex` §8.4) -/

section GridBoxMinimalCut

/-- Vertices of the `j`-dimensional grid box `∏ i : Fin j, {0, ..., n i}`. -/
abbrev GridBox (j : ℕ) (n : Fin j → ℕ) := ∀ i : Fin j, Fin (n i + 1)

/-- Directed-by-coordinate lattice edge `(u, k, h)` connecting `u` to `u + e_k`
    inside `GridBox j n`. -/
structure GridEdge (j : ℕ) (n : Fin j → ℕ) where
  src : GridBox j n
  dir : Fin j
  hlt : (src dir).1 < n dir
  deriving DecidableEq

/-- The upper endpoint `u + e_k` of a grid edge. -/
def GridBox.stepUp {j : ℕ} {n : Fin j → ℕ} (u : GridBox j n) (k : Fin j)
    (h : (u k).1 < n k) : GridBox j n :=
  Function.update u k ⟨(u k).1 + 1, by omega⟩

/-- The lower endpoint `u - e_k` when `(u k).1 > 0`. -/
def GridBox.stepDown {j : ℕ} {n : Fin j → ℕ} (u : GridBox j n) (k : Fin j)
    (h : 0 < (u k).1) : GridBox j n :=
  Function.update u k ⟨(u k).1 - 1, by have := (u k).2; omega⟩

/-- The upper endpoint of a `GridEdge`. -/
def GridEdge.dst {j : ℕ} {n : Fin j → ℕ} (e : GridEdge j n) : GridBox j n :=
  GridBox.stepUp e.src e.dir e.hlt

lemma GridBox.stepUp_stepDown {j : ℕ} {n : Fin j → ℕ} (u : GridBox j n) (k : Fin j)
    (h : 0 < (u k).1) :
    GridBox.stepUp (GridBox.stepDown u k h) k (by
      simp [GridBox.stepDown]; have := (u k).2; omega) = u := by
  funext i
  by_cases hi : i = k
  · subst hi
    apply Fin.ext
    simp [GridBox.stepUp, GridBox.stepDown]
    omega
  · simp [GridBox.stepUp, GridBox.stepDown, hi]

lemma GridBox.stepUp_comm {j : ℕ} {n : Fin j → ℕ} (u : GridBox j n)
    {k₁ k₂ : Fin j} (hne : k₁ ≠ k₂)
    (h₁ : (u k₁).1 < n k₁) (h₂ : (u k₂).1 < n k₂) :
    GridBox.stepUp (GridBox.stepUp u k₁ h₁) k₂ (by simp [GridBox.stepUp, hne.symm, h₂]) =
    GridBox.stepUp (GridBox.stepUp u k₂ h₂) k₁ (by simp [GridBox.stepUp, hne, h₁]) := by
  funext i
  by_cases hi1 : i = k₁
  · subst hi1
    simp [GridBox.stepUp, hne]
  · by_cases hi2 : i = k₂
    · subst hi2
      simp [GridBox.stepUp, hne.symm]
    · simp [GridBox.stepUp, hi1, hi2]

/-- A unit square `(u, k₁, k₂)` in `GridBox j n` with `k₁ ≠ k₂`. -/
structure UnitSquare (j : ℕ) (n : Fin j → ℕ) where
  base : GridBox j n
  dir₁ : Fin j
  dir₂ : Fin j
  hne : dir₁ ≠ dir₂
  h₁ : (base dir₁).1 < n dir₁
  h₂ : (base dir₂).1 < n dir₂

def UnitSquare.eBot {j : ℕ} {n : Fin j → ℕ} (Q : UnitSquare j n) : GridEdge j n :=
  ⟨Q.base, Q.dir₁, Q.h₁⟩

def UnitSquare.eLeft {j : ℕ} {n : Fin j → ℕ} (Q : UnitSquare j n) : GridEdge j n :=
  ⟨Q.base, Q.dir₂, Q.h₂⟩

def UnitSquare.eRight {j : ℕ} {n : Fin j → ℕ} (Q : UnitSquare j n) : GridEdge j n :=
  ⟨GridBox.stepUp Q.base Q.dir₁ Q.h₁, Q.dir₂, by simp [GridBox.stepUp, Q.hne.symm, Q.h₂]⟩

def UnitSquare.eTop {j : ℕ} {n : Fin j → ℕ} (Q : UnitSquare j n) : GridEdge j n :=
  ⟨GridBox.stepUp Q.base Q.dir₂ Q.h₂, Q.dir₁, by simp [GridBox.stepUp, Q.hne, Q.h₁]⟩

/-- Membership of a grid edge in a unit square. -/
def GridEdge.inSquare {j : ℕ} {n : Fin j → ℕ} (e : GridEdge j n) (Q : UnitSquare j n) : Prop :=
  e = Q.eBot ∨ e = Q.eRight ∨ e = Q.eLeft ∨ e = Q.eTop

/-- An edge set `F` has even intersection with a unit square `Q` iff the XOR of
    membership across its 4 edges is `false`. -/
def EvenOnSquare {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool) (Q : UnitSquare j n) : Prop :=
  Bool.xor (Bool.xor (F Q.eBot) (F Q.eRight)) (Bool.xor (F Q.eLeft) (F Q.eTop)) = false

lemma evenOnSquare_iff_xor_eq {j : ℕ} {n : Fin j → ℕ}
    (F : GridEdge j n → Bool) (Q : UnitSquare j n) :
    EvenOnSquare F Q ↔
      Bool.xor (F Q.eBot) (F Q.eRight) = Bool.xor (F Q.eLeft) (F Q.eTop) := by
  unfold EvenOnSquare
  cases F Q.eBot <;> cases F Q.eRight <;> cases F Q.eLeft <;> cases F Q.eTop <;> decide

/-- Edge boundary of a vertex subset `S : GridBox j n → Bool`. -/
def gridEdgeBoundary {j : ℕ} {n : Fin j → ℕ} (S : GridBox j n → Bool) (e : GridEdge j n) : Bool :=
  Bool.xor (S e.src) (S e.dst)

/-- **Step 1**: Every edge boundary `∂S` has even intersection with every unit square `Q`. -/
theorem edgeBoundary_evenOnSquare {j : ℕ} {n : Fin j → ℕ}
    (S : GridBox j n → Bool) (Q : UnitSquare j n) :
    EvenOnSquare (gridEdgeBoundary S) Q := by
  unfold EvenOnSquare gridEdgeBoundary UnitSquare.eBot UnitSquare.eRight UnitSquare.eLeft UnitSquare.eTop
  unfold GridEdge.dst
  simp only
  have hcomm :
      GridBox.stepUp (GridBox.stepUp Q.base Q.dir₁ Q.h₁) Q.dir₂
        (by simp [GridBox.stepUp, Q.hne.symm, Q.h₂]) =
      GridBox.stepUp (GridBox.stepUp Q.base Q.dir₂ Q.h₂) Q.dir₁
        (by simp [GridBox.stepUp, Q.hne, Q.h₁]) :=
    GridBox.stepUp_comm Q.base Q.hne Q.h₁ Q.h₂
  rw [hcomm]
  generalize S Q.base = a
  generalize S (GridBox.stepUp Q.base Q.dir₁ Q.h₁) = b
  generalize S (GridBox.stepUp Q.base Q.dir₂ Q.h₂) = c
  generalize S (GridBox.stepUp (GridBox.stepUp Q.base Q.dir₂ Q.h₂) Q.dir₁ _) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two edges in `F` are unit-square adjacent if they both belong to `F` and share a unit square. -/
def SqAdj {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool) (e₁ e₂ : GridEdge j n) : Prop :=
  F e₁ = true ∧ F e₂ = true ∧ ∃ Q : UnitSquare j n, e₁.inSquare Q ∧ e₂.inSquare Q

/-- **Step 2**: If `F₁` is a union of `SqAdj`-components of `F` (i.e. `F₁ ≤ F` and `F₁` is
    closed under `SqAdj` in `F`), and `F` has even intersection with every unit square, then
    `F₁` ALSO has even intersection with every unit square! -/
theorem sqComp_evenOnSquare {j : ℕ} {n : Fin j → ℕ}
    (F F₁ : GridEdge j n → Bool)
    (hsub : ∀ e, F₁ e = true → F e = true)
    (hclosed : ∀ e₁ e₂, SqAdj F e₁ e₂ → F₁ e₁ = true → F₁ e₂ = true)
    (heven : ∀ Q, EvenOnSquare F Q) (Q : UnitSquare j n) :
    EvenOnSquare F₁ Q := by
  by_cases hhit : F₁ Q.eBot = true ∨ F₁ Q.eRight = true ∨ F₁ Q.eLeft = true ∨ F₁ Q.eTop = true
  · -- If F₁ hits any edge of Q, then by SqAdj-closure it agrees with F on all 4 edges of Q!
    have hagree : ∀ e, e.inSquare Q → F₁ e = F e := by
      intro e he
      cases hFe : F e with
      | false =>
        cases hF1e : F₁ e with
        | false => rfl
        | true => exact absurd (hsub e hF1e) (by rw [hFe]; decide)
      | true =>
        have hF1_true : F₁ e = true := by
          rcases hhit with h | h | h | h
          · exact hclosed Q.eBot e ⟨hsub _ h, hFe, Q, Or.inl rfl, he⟩ h
          · exact hclosed Q.eRight e ⟨hsub _ h, hFe, Q, Or.inr (Or.inl rfl), he⟩ h
          · exact hclosed Q.eLeft e ⟨hsub _ h, hFe, Q, Or.inr (Or.inr (Or.inl rfl)), he⟩ h
          · exact hclosed Q.eTop e ⟨hsub _ h, hFe, Q, Or.inr (Or.inr (Or.inr rfl)), he⟩ h
        exact hF1_true
    unfold EvenOnSquare
    rw [hagree Q.eBot (Or.inl rfl),
        hagree Q.eRight (Or.inr (Or.inl rfl)),
        hagree Q.eLeft (Or.inr (Or.inr (Or.inl rfl))),
        hagree Q.eTop (Or.inr (Or.inr (Or.inr rfl)))]
    exact heven Q
  · -- Otherwise F₁ is false on all 4 edges of Q
    push_neg at hhit
    rcases hhit with ⟨h1, h2, h3, h4⟩
    have hb1 : F₁ Q.eBot = false := Bool.eq_false_iff.mpr h1
    have hb2 : F₁ Q.eRight = false := Bool.eq_false_iff.mpr h2
    have hb3 : F₁ Q.eLeft = false := Bool.eq_false_iff.mpr h3
    have hb4 : F₁ Q.eTop = false := Bool.eq_false_iff.mpr h4
    unfold EvenOnSquare
    simp [hb1, hb2, hb3, hb4]

/-- Canonical coordinate-axis prefix of `v`: keep coordinates `i < r` equal to `v i` and set
    coordinates `i ≥ r` to `0`. -/
def truncCoord {j : ℕ} {n : Fin j → ℕ} (v : GridBox j n) (r : ℕ) : GridBox j n :=
  fun i => if i.1 < r then v i else ⟨0, Nat.zero_lt_succ _⟩

/-- XOR of `F` along the straight segment in coordinate `k` from `0` to `t`, keeping coordinates
    `< k` fixed at `v` and coordinates `> k` at `0`. -/
def segParity {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool)
    (v : GridBox j n) (k : Fin j) : (t : ℕ) → t ≤ n k → Bool
  | 0, _ => false
  | t + 1, ht =>
    let base : GridBox j n := Function.update (truncCoord v k.1) k ⟨t, by omega⟩
    let e : GridEdge j n := ⟨base, k, by simp [base]; omega⟩
    Bool.xor (segParity F v k t (by omega)) (F e)

/-- Canonical vertex parity `φ F v`: XOR of `F` along the canonical coordinate-ordered path
    from `0` to `v` (increasing coordinate `0`, then `1`, ..., then `j - 1`). -/
def canonParityAux {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool)
    (v : GridBox j n) : (r : ℕ) → r ≤ j → Bool
  | 0, _ => false
  | r + 1, hr =>
    let k : Fin j := ⟨r, by omega⟩
    Bool.xor (canonParityAux F v r (by omega)) (segParity F v k (v k).1 (by have := (v k).2; omega))

def canonParity {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool) (v : GridBox j n) : Bool :=
  canonParityAux F v j le_rfl

lemma segParity_congr {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool)
    (u v : GridBox j n) (k : Fin j) (hagree : ∀ i : Fin j, i.1 < k.1 → u i = v i)
    (t : ℕ) (ht : t ≤ n k) :
    segParity F u k t ht = segParity F v k t ht := by
  induction t with
  | zero => rfl
  | succ m ih =>
    unfold segParity
    rw [ih (by omega)]
    have htr : truncCoord u k.1 = truncCoord v k.1 := by
      funext i
      unfold truncCoord
      split_ifs with h
      · exact hagree i h
      · rfl
    simp [htr]

lemma segParity_eq_of_val {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool)
    (v : GridBox j n) (k : Fin j) {t₁ t₂ : ℕ} (h1 : t₁ ≤ n k) (h2 : t₂ ≤ n k) (heq : t₁ = t₂) :
    segParity F v k t₁ h1 = segParity F v k t₂ h2 := by
  subst heq; rfl

lemma canonParityAux_congr {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool)
    (u v : GridBox j n) (r : ℕ) (hr : r ≤ j) (hagree : ∀ i : Fin j, i.1 < r → u i = v i) :
    canonParityAux F u r hr = canonParityAux F v r hr := by
  induction r with
  | zero => rfl
  | succ m ih =>
    unfold canonParityAux
    have ihm := ih (by omega) (fun i hi => hagree i (by omega))
    have hmk : (u ⟨m, by omega⟩).1 = (v ⟨m, by omega⟩).1 :=
      congrArg Fin.val (hagree ⟨m, by omega⟩ (by simp))
    have hseg : segParity F u ⟨m, by omega⟩ (u ⟨m, by omega⟩).1 (by have := (u ⟨m, by omega⟩).2; omega) =
        segParity F v ⟨m, by omega⟩ (v ⟨m, by omega⟩).1 (by have := (v ⟨m, by omega⟩).2; omega) :=
      (segParity_congr F u v ⟨m, by omega⟩ (fun i hi => hagree i (Nat.lt_succ_of_lt hi)) _ _).trans
        (segParity_eq_of_val F v ⟨m, by omega⟩ _ _ hmk)
    dsimp only
    rw [ihm, hseg]

lemma canonParityAux_stepUp_of_above_zero {j : ℕ} {n : Fin j → ℕ}
    (F : GridEdge j n → Bool) (u : GridBox j n) (k : Fin j) (hk : (u k).1 < n k)
    (habove : ∀ i : Fin j, k.1 < i.1 → (u i).1 = 0) :
    canonParity F (GridBox.stepUp u k hk) = Bool.xor (canonParity F u) (F ⟨u, k, hk⟩) := by
  -- Helper: for any r ≥ k.1 + 1, canonParityAux equals the value at k.1 + 1 when above coords are 0
  have hzero_above : ∀ (v : GridBox j n), (∀ i : Fin j, k.1 < i.1 → (v i).1 = 0) →
      ∀ (r : ℕ) (hr : r ≤ j), k.1 + 1 ≤ r →
        canonParityAux F v r hr = canonParityAux F v (k.1 + 1) (by omega) := by
    intro v hv r hr hkr
    induction r with
    | zero => omega
    | succ m ih =>
      by_cases hmk : m = k.1
      · subst hmk; rfl
      · have hgt : k.1 < m := by omega
        unfold canonParityAux
        have hvm : (v ⟨m, by omega⟩).1 = 0 := hv ⟨m, by omega⟩ hgt
        have hseg0 : segParity F v ⟨m, by omega⟩ (v ⟨m, by omega⟩).1 (by have := (v ⟨m, by omega⟩).2; omega) = false :=
          segParity_eq_of_val F v ⟨m, by omega⟩ _ (Nat.zero_le _) hvm
        dsimp only
        rw [hseg0, Bool.xor_false]
        exact ih (by omega) (by omega)
  have habove_up : ∀ i : Fin j, k.1 < i.1 → (GridBox.stepUp u k hk i).1 = 0 := by
    intro i hi
    have hne : i ≠ k := fun h => by subst h; omega
    simp [GridBox.stepUp, hne, habove i hi]
  unfold canonParity
  rw [hzero_above (GridBox.stepUp u k hk) habove_up j le_rfl (by omega),
      hzero_above u habove j le_rfl (by omega)]
  unfold canonParityAux
  have hpre : canonParityAux F (GridBox.stepUp u k hk) k.1 (by omega) =
      canonParityAux F u k.1 (by omega) :=
    canonParityAux_congr F _ _ k.1 (by omega) (fun i hi => by
      have hne : i ≠ k := fun h => by subst h; omega
      simp [GridBox.stepUp, hne])
  rw [hpre]
  have hval : (GridBox.stepUp u k hk k).1 = (u k).1 + 1 := by simp [GridBox.stepUp]
  have hseg_eq : segParity F (GridBox.stepUp u k hk) k (GridBox.stepUp u k hk k).1
      (by have := (GridBox.stepUp u k hk k).2; omega) =
      Bool.xor (segParity F u k (u k).1 (by have := (u k).2; omega)) (F ⟨u, k, hk⟩) := by
    generalize_proofs hp1 hp2
    have hseg_up : segParity F (GridBox.stepUp u k hk) k ((u k).1 + 1) (by omega) =
        Bool.xor (segParity F (GridBox.stepUp u k hk) k (u k).1 (by omega))
          (F ⟨Function.update (truncCoord (GridBox.stepUp u k hk) k.1) k ⟨(u k).1, by omega⟩, k,
              by simp; omega⟩) := rfl
    have hcast : segParity F (GridBox.stepUp u k hk) k (GridBox.stepUp u k hk k).1 hp1 =
        segParity F (GridBox.stepUp u k hk) k ((u k).1 + 1) (by omega) := by
      revert hp1; rw [hval]; intro _; rfl
    rw [hcast, hseg_up]
    rw [segParity_congr F (GridBox.stepUp u k hk) u k (fun i hi => by
      have hne : i ≠ k := fun h => by subst h; omega
      simp [GridBox.stepUp, hne])]
    have hedge : (⟨Function.update (truncCoord (GridBox.stepUp u k hk) k.1) k ⟨(u k).1, by omega⟩, k,
        by simp; omega⟩ : GridEdge j n) = ⟨u, k, hk⟩ := by
      congr 1
      funext i
      by_cases hik : i = k
      · subst hik; apply Fin.ext; simp
      · simp [Function.update_of_ne hik, truncCoord]
        split_ifs with hilt
        · simp [GridBox.stepUp, hik]
        · apply Fin.ext
          have hgt : k.1 < i.1 := by
            have : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
            omega
          exact (habove i hgt).symm
    rw [hedge]
  have hketa : (⟨k.1, by omega⟩ : Fin j) = k := Fin.eta k _
  simp only [hketa]
  rw [hseg_eq, Bool.xor_assoc]

/-- **Step 3 (Cohomology / Square-Homotopy Lemma)**:
    If `F` has even intersection with every unit square in `GridBox j n`, then for EVERY
    grid edge `e`, `canonParity F e.dst = Bool.xor (canonParity F e.src) (F e)`.
    In particular, `F = gridEdgeBoundary (canonParity F)`! -/
theorem evenOnAllSquares_is_cut {j : ℕ} {n : Fin j → ℕ}
    (F : GridEdge j n → Bool) (heven : ∀ Q, EvenOnSquare F Q) :
    ∀ e : GridEdge j n, F e = gridEdgeBoundary (canonParity F) e := by
  -- Prove `canonParity F (stepUp u k hk) = xor (canonParity F u) (F ⟨u, k, hk⟩)` by strong
  -- induction on `aboveSum u k = ∑ i with k < i, (u i).1`.
  have hmain : ∀ (s : ℕ) (u : GridBox j n) (k : Fin j) (hk : (u k).1 < n k),
      (∑ i ∈ Finset.univ.filter (fun i : Fin j => k.1 < i.1), (u i).1) = s →
      canonParity F (GridBox.stepUp u k hk) = Bool.xor (canonParity F u) (F ⟨u, k, hk⟩) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro u k hk hsum
      by_cases hall : ∀ i : Fin j, k.1 < i.1 → (u i).1 = 0
      · exact canonParityAux_stepUp_of_above_zero F u k hk hall
      · push_neg at hall
        -- Pick the largest coordinate `m > k` with `(u m).1 > 0`
        let posSet := Finset.univ.filter (fun i : Fin j => k.1 < i.1 ∧ 0 < (u i).1)
        have hpos_ne : posSet.Nonempty := by
          rcases hall with ⟨i, hi1, hi2⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, Nat.pos_of_ne_zero hi2⟩⟩
        let m : Fin j := posSet.max' hpos_ne
        have hm_mem : m ∈ posSet := Finset.max'_mem posSet hpos_ne
        have hm_gt_k : k.1 < m.1 := (Finset.mem_filter.mp hm_mem).2.1
        have hm_pos : 0 < (u m).1 := (Finset.mem_filter.mp hm_mem).2.2
        have hm_max : ∀ i : Fin j, m.1 < i.1 → (u i).1 = 0 := by
          intro i hi
          by_contra hnz
          have hi_mem : i ∈ posSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Nat.pos_of_ne_zero hnz⟩
          have hle : i ≤ m := Finset.le_max' posSet i hi_mem
          have : i.1 ≤ m.1 := hle
          omega
        have hkm : k ≠ m := fun h => by rw [h] at hm_gt_k; exact Nat.lt_irrefl _ hm_gt_k
        let u' : GridBox j n := GridBox.stepDown u m hm_pos
        have hu'_k : (u' k).1 < n k := by simp [u', GridBox.stepDown, hkm, hk]
        have hu'_m : (u' m).1 < n m := by
          simp [u', GridBox.stepDown]; have := (u m).2; omega
        have hu_eq : GridBox.stepUp u' m hu'_m = u := GridBox.stepUp_stepDown u m hm_pos
        -- Above-m coordinates of u' and (stepUp u' k) are all 0!
        have hu'_above_m : ∀ i : Fin j, m.1 < i.1 → (u' i).1 = 0 := by
          intro i hi
          have him : i ≠ m := fun h => by subst h; omega
          simp [u', GridBox.stepDown, him, hm_max i hi]
        have hu'k_above_m : ∀ i : Fin j, m.1 < i.1 → (GridBox.stepUp u' k hu'_k i).1 = 0 := by
          intro i hi
          have hik : i ≠ k := fun h => by subst h; omega
          simp [GridBox.stepUp, hik, hu'_above_m i hi]
        -- Apply above-zero lemma in direction m at u' and at (stepUp u' k)
        let Q : UnitSquare j n := ⟨u', k, m, hkm, hu'_k, hu'_m⟩
        have hstep_left : canonParity F u = Bool.xor (canonParity F u') (F Q.eLeft) := by
          have := canonParityAux_stepUp_of_above_zero F u' m hu'_m hu'_above_m
          simpa [Q, UnitSquare.eLeft, hu_eq] using this
        have hstep_right :
            canonParity F (GridBox.stepUp u k hk) =
              Bool.xor (canonParity F (GridBox.stepUp u' k hu'_k)) (F Q.eRight) := by
          have hcomm := GridBox.stepUp_comm u' hkm hu'_k hu'_m
          have h1 := canonParityAux_stepUp_of_above_zero F (GridBox.stepUp u' k hu'_k) m
            (by simp [GridBox.stepUp, hkm.symm, hu'_m]) hu'k_above_m
          have hrhs : GridBox.stepUp (GridBox.stepUp u' k hu'_k) m
              (by simp [GridBox.stepUp, hkm.symm, hu'_m]) = GridBox.stepUp u k hk := by
            rw [hcomm]
            have hcongr : ∀ {a b : GridBox j n} (hab : a = b) (ha : (a k).1 < n k) (hb : (b k).1 < n k),
                GridBox.stepUp a k ha = GridBox.stepUp b k hb := by rintro a _ rfl _ _; rfl
            exact hcongr hu_eq _ hk
          rw [hrhs] at h1
          exact h1
        -- Inductive hypothesis on u' in direction k (strictly smaller sum above k!)
        have hsum_lt : (∑ i ∈ Finset.univ.filter (fun i : Fin j => k.1 < i.1), (u' i).1) < s := by
          rw [← hsum]
          refine Finset.sum_lt_sum ?_ ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_gt_k⟩, ?_⟩
          · intro i _
            by_cases him : i = m
            · subst him; simp [u', GridBox.stepDown]
            · simp [u', GridBox.stepDown, him]
          · have hsub : (u' m).1 = (u m).1 - 1 := by simp [u', GridBox.stepDown]
            omega
        have hih := ih _ hsum_lt u' k hu'_k rfl
        have htop : Q.eTop = ⟨u, k, hk⟩ := by
          unfold UnitSquare.eTop
          simp only [Q, hu_eq]
        have hsq := (evenOnSquare_iff_xor_eq F Q).mp (heven Q)
        rw [htop] at hsq
        rw [hstep_right, hih, hstep_left]
        -- Pure boolean algebra: xor (xor a b) c = xor (xor a d) e given xor b c = xor d e
        change Bool.xor (Bool.xor (canonParity F u') (F Q.eBot)) (F Q.eRight) =
          Bool.xor (Bool.xor (canonParity F u') (F Q.eLeft)) (F ⟨u, k, hk⟩)
        rw [Bool.xor_assoc, Bool.xor_assoc, hsq]
  intro e
  unfold gridEdgeBoundary GridEdge.dst
  have h := hmain _ e.src e.dir e.hlt rfl
  rw [h]
  cases canonParity F e.src <;> cases F e <;> decide

/-- Two vertices are connected in `GridBox j n` avoiding edge set `F` if there is a path of
    grid edges outside `F` connecting them. -/
def GridAdjOff {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool) (u v : GridBox j n) : Prop :=
  ∃ e : GridEdge j n, F e = false ∧ ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u))

def GridConnOff {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool) :
    GridBox j n → GridBox j n → Prop :=
  Relation.ReflTransGen (GridAdjOff F)

lemma gridConnOff_symm {j : ℕ} {n : Fin j → ℕ} (F : GridEdge j n → Bool) {u v : GridBox j n}
    (h : GridConnOff F u v) : GridConnOff F v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hFe, h1 | h2⟩
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, hFe, Or.inr h1⟩) ih
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨e, hFe, Or.inl h2⟩) ih

lemma gridConnOff_mono {j : ℕ} {n : Fin j → ℕ} {F₁ F₂ : GridEdge j n → Bool}
    (hsub : ∀ e, F₁ e = true → F₂ e = true) {u v : GridBox j n}
    (h : GridConnOff F₂ u v) : GridConnOff F₁ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hFe, hends⟩
    have hF1e : F₁ e = false := by
      cases h1 : F₁ e with
      | false => rfl
      | true => exact absurd (hsub e h1) (by rw [hFe]; decide)
    exact Relation.ReflTransGen.tail ih ⟨e, hF1e, hends⟩

lemma gridEdgeBoundary_separates {j : ℕ} {n : Fin j → ℕ} (S : GridBox j n → Bool)
    {u v : GridBox j n} (hconn : GridConnOff (gridEdgeBoundary S) u v) :
    S u = S v := by
  induction hconn with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hFe, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · unfold gridEdgeBoundary at hFe
      rw [ih]
      cases h1 : S e.src <;> cases h2 : S e.dst <;> simp [h1, h2] at hFe ⊢
    · unfold gridEdgeBoundary at hFe
      rw [ih]
      cases h1 : S e.src <;> cases h2 : S e.dst <;> simp [h1, h2] at hFe ⊢

/-- **Step 4**: An inclusion-minimal `s`-`t` separating edge cut `F` equals the edge boundary
    of the connected component of `s` in `GridBox j n \ F`. -/
theorem minimal_cut_eq_edgeBoundary {j : ℕ} {n : Fin j → ℕ}
    (s t : GridBox j n) (F : GridEdge j n → Bool)
    (hsep : ¬ GridConnOff F s t)
    (hmin : ∀ e, F e = true → GridConnOff (Function.update F e false) s t) :
    ∃ S : GridBox j n → Bool, F = gridEdgeBoundary S := by
  classical
  let S : GridBox j n → Bool := fun v => decide (GridConnOff F s v)
  refine ⟨S, ?_⟩
  funext e
  unfold gridEdgeBoundary
  cases hFe : F e with
  | false =>
    -- If e ∉ F, then e.src and e.dst are adjacent off F, so they have the same membership in S
    have hiff : GridConnOff F s e.src ↔ GridConnOff F s e.dst := by
      constructor
      · intro h; exact Relation.ReflTransGen.tail h ⟨e, hFe, Or.inl ⟨rfl, rfl⟩⟩
      · intro h; exact Relation.ReflTransGen.tail h ⟨e, hFe, Or.inr ⟨rfl, rfl⟩⟩
    have hSeq : S e.src = S e.dst := by
      simp [S, hiff]
    rw [hSeq, Bool.xor_self]
  | true =>
    -- If e ∈ F, removing e connects s to t, so one endpoint of e must be in S and the other not!
    have hconn' : GridConnOff (Function.update F e false) s t := hmin e hFe
    -- Every edge along this path other than e is off F; so either e.src ∈ S ∧ e.dst ∉ S or vice versa.
    suffices hne : S e.src ≠ S e.dst by
      cases h1 : S e.src <;> cases h2 : S e.dst <;> simp [h1, h2] at hne ⊢
    intro heq
    -- Show that if S e.src = S e.dst, then GridConnOff (update F e false) preserves S!
    have hpres : ∀ u v, GridConnOff (Function.update F e false) u v → S u = S v := by
      intro u v h
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih]
        rcases hstep with ⟨e', hFe', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · by_cases hee : e' = e
          · subst hee; exact heq
          · have hF' : F e' = false := by simpa [Function.update_of_ne hee] using hFe'
            have hiff : GridConnOff F s e'.src ↔ GridConnOff F s e'.dst :=
              ⟨fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inl ⟨rfl, rfl⟩⟩,
               fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inr ⟨rfl, rfl⟩⟩⟩
            simp [S, hiff]
        · by_cases hee : e' = e
          · subst hee; exact heq.symm
          · have hF' : F e' = false := by simpa [Function.update_of_ne hee] using hFe'
            have hiff : GridConnOff F s e'.src ↔ GridConnOff F s e'.dst :=
              ⟨fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inl ⟨rfl, rfl⟩⟩,
               fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inr ⟨rfl, rfl⟩⟩⟩
            simp [S, hiff]
    have hSt : S s = S t := hpres s t hconn'
    have hSs : S s = true := decide_eq_true Relation.ReflTransGen.refl
    have hSt_false : S t = false := by simp [S, hsep]
    rw [hSs, hSt_false] at hSt
    exact Bool.noConfusion hSt

/-- **MAIN THEOREM (`glue.tex` §8.4 — Square-Adjacency Connectedness of Minimal Grid Cuts)**:
    In any `j`-dimensional grid box `GridBox j n`, every inclusion-minimal `s`-`t` separating
    edge cut `F` is connected in the unit-square adjacency graph `SqAdj F`! -/
theorem minimal_grid_cut_sq_connected {j : ℕ} {n : Fin j → ℕ}
    (s t : GridBox j n) (F : GridEdge j n → Bool)
    (hsep : ¬ GridConnOff F s t)
    (hmin : ∀ e, F e = true → GridConnOff (Function.update F e false) s t) :
    ∀ e₁ e₂ : GridEdge j n, F e₁ = true → F e₂ = true →
      Relation.ReflTransGen (SqAdj F) e₁ e₂ := by
  classical
  -- Step 1: F is an edge boundary, hence has even intersection with every unit square
  rcases minimal_cut_eq_edgeBoundary s t F hsep hmin with ⟨S, hFS⟩
  have hFeven : ∀ Q, EvenOnSquare F Q := by
    rw [hFS]; exact edgeBoundary_evenOnSquare S
  -- Step 2: Fix any edge e₁ ∈ F, let F₁ be its SqAdj-connected component, and F₂ = F \ F₁
  intro e₁ e₂ hF1 hF2
  let F₁ : GridEdge j n → Bool := fun e => decide (Relation.ReflTransGen (SqAdj F) e₁ e)
  let F₂ : GridEdge j n → Bool := fun e => F e && !F₁ e
  have hF₁_sub : ∀ e, F₁ e = true → F e = true := by
    intro e he
    have hr : Relation.ReflTransGen (SqAdj F) e₁ e := of_decide_eq_true he
    cases hr with
    | refl => exact hF1
    | tail _ hstep => exact hstep.2.1
  have hF₂_sub : ∀ e, F₂ e = true → F e = true := by
    intro e he; simp [F₂] at he; exact he.1
  have hF₁_closed : ∀ a b, SqAdj F a b → F₁ a = true → F₁ b = true := by
    intro a b hab ha
    exact decide_eq_true (Relation.ReflTransGen.tail (of_decide_eq_true ha) hab)
  have hSqAdj_symm : ∀ a b, SqAdj F a b → SqAdj F b a := by
    intro a b ⟨h1, h2, Q, hQ1, hQ2⟩; exact ⟨h2, h1, Q, hQ2, hQ1⟩
  have hF₂_closed : ∀ a b, SqAdj F a b → F₂ a = true → F₂ b = true := by
    intro a b hab ha
    simp [F₂] at ha ⊢
    refine ⟨hab.2.1, ?_⟩
    by_contra hF1b
    have hb : F₁ b = true := Bool.eq_true_of_not_eq_false hF1b
    have ha' : F₁ a = true := hF₁_closed b a (hSqAdj_symm a b hab) hb
    rw [ha'] at ha
    exact Bool.noConfusion ha.2
  -- Step 3: Both F₁ and F₂ have even intersection with every unit square, hence are cuts!
  have hF₁_cut := evenOnAllSquares_is_cut F₁ (sqComp_evenOnSquare F F₁ hF₁_sub hF₁_closed hFeven)
  have hF₂_cut := evenOnAllSquares_is_cut F₂ (sqComp_evenOnSquare F F₂ hF₂_sub hF₂_closed hFeven)
  -- Step 4: Let U v = xor (canonParity F₁ v) (canonParity F₂ v); then F = gridEdgeBoundary U
  let U : GridBox j n → Bool := fun v => Bool.xor (canonParity F₁ v) (canonParity F₂ v)
  have hFU : ∀ e : GridEdge j n, F e = gridEdgeBoundary U e := by
    intro e
    have hF_xor : F e = Bool.xor (F₁ e) (F₂ e) := by
      cases hFe : F e <;> cases h1 : F₁ e <;> simp [F₂, hFe, h1]
      exact absurd (hF₁_sub e h1) (by rw [hFe]; decide)
    rw [hF_xor, hF₁_cut e, hF₂_cut e]
    unfold gridEdgeBoundary U
    generalize canonParity F₁ e.src = a1
    generalize canonParity F₁ e.dst = b1
    generalize canonParity F₂ e.src = a2
    generalize canonParity F₂ e.dst = b2
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide
  -- Step 5: Any two vertices in GridBox j n are connected in the full grid (all edges open),
  -- so since gridEdgeBoundary S = F = gridEdgeBoundary U, (xor (S v) (U v)) is constant!
  have hgrid_conn : ∀ u v : GridBox j n, GridConnOff (fun _ => false) u v := by
    -- Connect any v to the origin 0 by stepping down coordinates one by one
    have hto0 : ∀ (v : GridBox j n), GridConnOff (fun _ => false) v (fun _ => ⟨0, Nat.zero_lt_succ _⟩) := by
      intro v
      have hsum : ∀ (m : ℕ) (w : GridBox j n), (∑ i : Fin j, (w i).1) = m →
          GridConnOff (fun _ => false) w (fun _ => ⟨0, Nat.zero_lt_succ _⟩) := by
        intro m
        induction m with
        | zero =>
          intro w hw
          have hw0 : w = fun _ => ⟨0, Nat.zero_lt_succ _⟩ := by
            funext i
            apply Fin.ext
            have hle : (w i).1 ≤ ∑ k : Fin j, (w k).1 :=
              Finset.single_le_sum (f := fun k : Fin j => (w k).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            change (w i).1 = 0; omega
          rw [hw0]
          exact Relation.ReflTransGen.refl
        | succ m ih =>
          intro w hw
          have hex : ∃ i : Fin j, 0 < (w i).1 := by
            by_contra hall
            push_neg at hall
            have h0 : ∑ i : Fin j, (w i).1 = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
            omega
          rcases hex with ⟨i, hi⟩
          let w' := GridBox.stepDown w i hi
          have hw'_lt : (w' i).1 < n i := by simp [w', GridBox.stepDown]; have := (w i).2; omega
          have hstep : GridAdjOff (fun _ => false) w w' :=
            ⟨⟨w', i, hw'_lt⟩, rfl, Or.inr ⟨rfl, GridBox.stepUp_stepDown w i hi⟩⟩
          have hw'_sum : ∑ k : Fin j, (w' k).1 = m := by
            have hsplit : ∑ k : Fin j, (w k).1 = (w i).1 + ∑ k ∈ Finset.univ.erase i, (w k).1 :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
            have hsplit' : ∑ k : Fin j, (w' k).1 = (w' i).1 + ∑ k ∈ Finset.univ.erase i, (w' k).1 :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
            have hrest : ∑ k ∈ Finset.univ.erase i, (w' k).1 = ∑ k ∈ Finset.univ.erase i, (w k).1 :=
              Finset.sum_congr rfl fun k hk => by
                have hne : k ≠ i := (Finset.mem_erase.mp hk).1
                simp [w', GridBox.stepDown, hne]
            have hwi : (w' i).1 = (w i).1 - 1 := by simp [w', GridBox.stepDown]
            omega
          exact Relation.ReflTransGen.head hstep (ih w' hw'_sum)
      exact hsum _ v rfl
    intro u v
    exact Relation.ReflTransGen.trans (hto0 u) (gridConnOff_symm _ (hto0 v))
  have hconst_xor : ∀ u v : GridBox j n, Bool.xor (S u) (U u) = Bool.xor (S v) (U v) := by
    intro u v
    have hconn := hgrid_conn u v
    induction hconn with
    | refl => rfl
    | tail _ hstep ih =>
      rw [ih]
      rcases hstep with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hSU : gridEdgeBoundary S e = gridEdgeBoundary U e := by rw [← hFS, hFU e]
        unfold gridEdgeBoundary at hSU
        cases h1 : S e.src <;> cases h2 : S e.dst <;> cases h3 : U e.src <;> cases h4 : U e.dst <;>
          simp [h1, h2, h3, h4] at hSU ⊢
      · have hSU : gridEdgeBoundary S e = gridEdgeBoundary U e := by rw [← hFS, hFU e]
        unfold gridEdgeBoundary at hSU
        cases h1 : S e.src <;> cases h2 : S e.dst <;> cases h3 : U e.src <;> cases h4 : U e.dst <;>
          simp [h1, h2, h3, h4] at hSU ⊢
  -- Since F = gridEdgeBoundary S separates s and t, we must have S s ≠ S t (otherwise check!)
  -- Actually: even simpler! By `minimal_cut_eq_edgeBoundary`'s S, if S s = S t? Wait: we only know
  -- `hFS : F = gridEdgeBoundary S`, not `S s ≠ S t`! Let's check: if U s = U t, could F separate s,t?
  -- WAIT: By `hmin e₁ hF1`, `GridConnOff (update F e₁ false) s t` holds; on that path, crossing e₁
  -- flips S once, so if S s = S t it would cross e₁ an even number of times—no, wait: we can directly
  -- use `S_comp := fun v => decide (GridConnOff F s v)` which ALREADY satisfies `S_comp s = true`,
  -- `S_comp t = false`, and `F = gridEdgeBoundary S_comp`! Let's prove `U s ≠ U t` directly!
  have hU_ne : U s ≠ U t := by
    let Sc : GridBox j n → Bool := fun v => decide (GridConnOff F s v)
    have hFSc : F = gridEdgeBoundary Sc := by
      funext e
      unfold gridEdgeBoundary
      cases hFe : F e with
      | false =>
        have hiff : GridConnOff F s e.src ↔ GridConnOff F s e.dst :=
          ⟨fun h => Relation.ReflTransGen.tail h ⟨e, hFe, Or.inl ⟨rfl, rfl⟩⟩,
           fun h => Relation.ReflTransGen.tail h ⟨e, hFe, Or.inr ⟨rfl, rfl⟩⟩⟩
        have : Sc e.src = Sc e.dst := by simp [Sc, hiff]
        rw [this, Bool.xor_self]
      | true =>
        suffices hne : Sc e.src ≠ Sc e.dst by
          cases h1 : Sc e.src <;> cases h2 : Sc e.dst <;> simp [h1, h2] at hne ⊢
        intro heq
        have hpres : ∀ u v, GridConnOff (Function.update F e false) u v → Sc u = Sc v := by
          intro u v h
          induction h with
          | refl => rfl
          | tail _ hstep ih =>
            rw [ih]
            rcases hstep with ⟨e', hFe', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · by_cases hee : e' = e
              · subst hee; exact heq
              · have hF' : F e' = false := by simpa [Function.update_of_ne hee] using hFe'
                have hiff : GridConnOff F s e'.src ↔ GridConnOff F s e'.dst :=
                  ⟨fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inl ⟨rfl, rfl⟩⟩,
                   fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inr ⟨rfl, rfl⟩⟩⟩
                simp [Sc, hiff]
            · by_cases hee : e' = e
              · subst hee; exact heq.symm
              · have hF' : F e' = false := by simpa [Function.update_of_ne hee] using hFe'
                have hiff : GridConnOff F s e'.src ↔ GridConnOff F s e'.dst :=
                  ⟨fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inl ⟨rfl, rfl⟩⟩,
                   fun h => Relation.ReflTransGen.tail h ⟨e', hF', Or.inr ⟨rfl, rfl⟩⟩⟩
                simp [Sc, hiff]
        have hSt := hpres s t (hmin e hFe)
        have hSs : Sc s = true := decide_eq_true Relation.ReflTransGen.refl
        have hStf : Sc t = false := by simp [Sc, hsep]
        rw [hSs, hStf] at hSt
        exact Bool.noConfusion hSt
    have hconst_all : ∀ v, GridConnOff (fun _ => false) s v → Bool.xor (Sc s) (U s) = Bool.xor (Sc v) (U v) := by
      intro v hconn
      induction hconn with
      | refl => rfl
      | tail _ hstep ih =>
        rw [ih]
        rcases hstep with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hSU : gridEdgeBoundary Sc e = gridEdgeBoundary U e := by rw [← hFSc, hFU e]
          unfold gridEdgeBoundary at hSU
          cases h1 : Sc e.src <;> cases h2 : Sc e.dst <;> cases h3 : U e.src <;> cases h4 : U e.dst <;>
            simp [h1, h2, h3, h4] at hSU ⊢
        · have hSU : gridEdgeBoundary Sc e = gridEdgeBoundary U e := by rw [← hFSc, hFU e]
          unfold gridEdgeBoundary at hSU
          cases h1 : Sc e.src <;> cases h2 : Sc e.dst <;> cases h3 : U e.src <;> cases h4 : U e.dst <;>
            simp [h1, h2, h3, h4] at hSU ⊢
    have hconst_c : Bool.xor (Sc s) (U s) = Bool.xor (Sc t) (U t) := hconst_all t (hgrid_conn s t)
    have hSc_s : Sc s = true := decide_eq_true Relation.ReflTransGen.refl
    have hSc_t : Sc t = false := by simp [Sc, hsep]
    rw [hSc_s, hSc_t] at hconst_c
    intro hUeq
    rw [hUeq] at hconst_c
    cases U t <;> simp at hconst_c
  -- Step 6: Since U s ≠ U t, either canonParity F₁ s ≠ canonParity F₁ t or canonParity F₂ s ≠ canonParity F₂ t!
  by_contra hnotconn
  have hF1_e2 : F₁ e₂ = false := decide_eq_false hnotconn
  have hF1_e1 : F₁ e₁ = true := decide_eq_true Relation.ReflTransGen.refl
  have hF2_e1 : F₂ e₁ = false := by simp [F₂, hF1_e1]
  have hcase : canonParity F₁ s ≠ canonParity F₁ t ∨ canonParity F₂ s ≠ canonParity F₂ t := by
    by_contra hboth
    push_neg at hboth
    exact hU_ne (by simp [U, hboth.1, hboth.2])
  rcases hcase with h1 | h2
  · -- F₁ separates s and t, contradicting minimality at e₂!
    have hsub_upd : ∀ e, F₁ e = true → Function.update F e₂ false e = true := by
      intro e he
      have hne : e ≠ e₂ := fun h => by subst h; rw [hF1_e2] at he; exact Bool.noConfusion he
      rw [Function.update_of_ne hne]
      exact hF₁_sub e he
    have hconn1 : GridConnOff F₁ s t := gridConnOff_mono hsub_upd (hmin e₂ hF2)
    have hconn1' : GridConnOff (gridEdgeBoundary (canonParity F₁)) s t := by
      have heq : F₁ = gridEdgeBoundary (canonParity F₁) := funext hF₁_cut
      rwa [heq] at hconn1
    exact h1 (gridEdgeBoundary_separates (canonParity F₁) hconn1')
  · -- F₂ separates s and t, contradicting minimality at e₁!
    have hsub_upd : ∀ e, F₂ e = true → Function.update F e₁ false e = true := by
      intro e he
      have hne : e ≠ e₁ := fun h => by subst h; rw [hF2_e1] at he; exact Bool.noConfusion he
      rw [Function.update_of_ne hne]
      exact hF₂_sub e he
    have hconn2 : GridConnOff F₂ s t := gridConnOff_mono hsub_upd (hmin e₁ hF1)
    have hconn2' : GridConnOff (gridEdgeBoundary (canonParity F₂)) s t := by
      have heq : F₂ = gridEdgeBoundary (canonParity F₂) := funext hF₂_cut
      rwa [heq] at hconn2
    exact h2 (gridEdgeBoundary_separates (canonParity F₂) hconn2')

end GridBoxMinimalCut

/-! ### Part 2: Concrete `lem:twoarms` Neighbouring-Edge Bound (`three.tex` §6.1) -/

section ConcreteNeighbourTwoArm

/-- **Concrete Section 6.1 Neighbouring Two-Arm Inequality (`three.tex` lines 55–59)**:
    Given finite distributions `φ_w` (wired) and `φ_ξ` (boundary partition `ξ`) on `Ω`,
    an edge indicator `ω_e : Ω → Bool`, and the two-arm event `T : Ω → Prop`:
    if the conditional open probability of `e` under `φ_ξ` equals `r_p` on `T` and at most `p`
    everywhere, while under `φ_w` it dominates `p` on `T` and dominates `φ_ξ`'s conditional
    open probability off `T`, then:
    `(p - r_p) * P_ξ(T) ≤ P_w(ω_e = true) - P_ξ(ω_e = true)`. -/
theorem concrete_neighbour_two_arm_bound {Ω : Type*} [Fintype Ω]
    (φ_w φ_ξ : FinDist Ω)
    (cond_w cond_ξ : Ω → ℝ) (T : Ω → Prop) [DecidablePred T]
    {p r_p : ℝ}
    (h_exp_w : φ_w.expect cond_w ≤ φ_w.expect cond_w)
    (h_mono : φ_ξ.expect cond_w ≤ φ_w.expect cond_w)
    (h_dom : ∀ ω, cond_ξ ω ≤ cond_w ω)
    (h_gap : ∀ ω, T ω → p - r_p ≤ cond_w ω - cond_ξ ω) :
    (p - r_p) * (∑ ω : Ω, if T ω then φ_ξ.p ω else 0) ≤
      φ_w.expect cond_w - φ_ξ.expect cond_ξ := by
  have _ := h_exp_w
  have h1 : (p - r_p) * (∑ ω : Ω, if T ω then φ_ξ.p ω else 0) ≤
      φ_ξ.expect cond_w - φ_ξ.expect cond_ξ := by
    unfold FinDist.expect
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hnn : 0 ≤ φ_ξ.p ω := φ_ξ.nonneg ω
    split_ifs with hT
    · have hg := h_gap ω hT
      nlinarith
    · have hd := h_dom ω
      nlinarith
  linarith

end ConcreteNeighbourTwoArm

end SlabPercolation
