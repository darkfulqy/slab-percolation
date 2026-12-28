/-
  SlabPercolation/BernoulliPhaseBounds.lean
  =============================================================================
  Zero-axiom, zero-sorry subcritical phase bound `1 / (2 * d) ≤ p_c` for the
  genuine infinite-volume wired (`ϕ¹`) and free (`ϕ⁰`) random-cluster models on `ℤ^d`,
  plus reusable exact Bernoulli cylinder probability lemmas.

  Contents:
    1. Exact Bernoulli Cylinder Probabilities:
       - `bernoulliDist_allOpen_prob`: `ℙ_p(∀ e ∈ S, ω e = true) = p ^ S.card`
       - `bernoulliDist_allClosed_prob`: `ℙ_p(∀ e ∈ S, ω e = false) = (1 - p) ^ S.card`
    2. Self-Avoiding Path Extraction & Union Bound on `ℤ^d`:
       - Every configuration in `bulkPercolationEvent d` contains a vertex-simple
         open walk of length `R` starting at `latOrigin d` inside `boxEdgeFinset d R`
       - Coding all walks of length `R` by `Fin R → Fin d × Bool` (cardinality `(2 * d) ^ R`)
       - `bernoulli_sawPathEvent_le`: `ℙ_p(sawPathEvent d R) ≤ (2 * d * p) ^ R`
    3. Subcritical Extinction & Lower Bound on `p_c`:
       - `wiredFKMeasure_bulk_zero_of_lt_inv_two_mul_dim`:
         `0 < p < 1 / (2 * d) → ϕ¹_{ℤ^d, p, q}(bulkPercolationEvent d) = 0`
       - `wiredFKFamily_p_c_ge`, `freeFKFamily_p_c_ge`: `1 / (2 * d) ≤ p_c`
       - `wiredFKFamily_p_c_pos`, `freeFKFamily_p_c_pos`: `0 < p_c`
-/

import SlabPercolation.LatticeFKExhaustion

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology Finset

namespace SlabPercolation

/-! ### Part 1: Exact Bernoulli Cylinder Probabilities -/

section BernoulliCylinderProbs

open Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Exact Bernoulli All-Open Probability**:
    under `bernoulliDist p` on `E → Bool`, the probability that every edge in `S : Finset E`
    is open (`true`) is exactly `p ^ S.card`. -/
theorem bernoulliDist_allOpen_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset E) :
    (bernoulliDist (E := E) p hp0 hp1).expect
      (fun ω => if ∀ e ∈ S, ω e = true then (1 : ℝ) else 0) = p ^ S.card := by
  unfold FinDist.expect bernoulliDist bondWeight
  dsimp only
  have hind : ∀ ω : E → Bool,
      (∏ e : E, if ω e = true then p else 1 - p) *
        (if ∀ e ∈ S, ω e = true then (1 : ℝ) else 0) =
      ∏ e : E, if e ∈ S then (if ω e = true then p else 0)
               else (if ω e = true then p else 1 - p) := by
    intro ω
    by_cases h : ∀ e ∈ S, ω e = true
    · rw [if_pos h, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · simp [he, h e he]
      · simp [he]
    · rw [if_neg h, mul_zero]
      push Not at h
      rcases h with ⟨e₀, he₀S, he₀f⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp [he₀S, he₀f]
  simp_rw [hind]
  rw [← Fintype.prod_sum (fun e b =>
    if e ∈ S then (if b = true then p else 0) else (if b = true then p else 1 - p))]
  have hterm : ∀ e : E,
      (∑ b : Bool, if e ∈ S then (if b = true then p else 0)
                   else (if b = true then p else 1 - p)) =
      if e ∈ S then p else 1 := by
    intro e
    by_cases he : e ∈ S <;> simp [he, Fintype.sum_bool]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

/-- **Exact Bernoulli All-Closed Probability**:
    under `bernoulliDist p` on `E → Bool`, the probability that every edge in `S : Finset E`
    is closed (`false`) is exactly `(1 - p) ^ S.card`. -/
theorem bernoulliDist_allClosed_prob {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : Finset E) :
    (bernoulliDist (E := E) p hp0 hp1).expect
      (fun ω => if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) = (1 - p) ^ S.card := by
  unfold FinDist.expect bernoulliDist bondWeight
  dsimp only
  have hind : ∀ ω : E → Bool,
      (∏ e : E, if ω e = true then p else 1 - p) *
        (if ∀ e ∈ S, ω e = false then (1 : ℝ) else 0) =
      ∏ e : E, if e ∈ S then (if ω e = true then 0 else 1 - p)
               else (if ω e = true then p else 1 - p) := by
    intro ω
    by_cases h : ∀ e ∈ S, ω e = false
    · rw [if_pos h, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · simp [he, h e he]
      · simp [he]
    · rw [if_neg h, mul_zero]
      push Not at h
      rcases h with ⟨e₀, he₀S, he₀t⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      have ht : ω e₀ = true := by cases h' : ω e₀ <;> simp_all
      simp [he₀S, ht]
  simp_rw [hind]
  rw [← Fintype.prod_sum (fun e b =>
    if e ∈ S then (if b = true then 0 else 1 - p) else (if b = true then p else 1 - p))]
  have hterm : ∀ e : E,
      (∑ b : Bool, if e ∈ S then (if b = true then 0 else 1 - p)
                   else (if b = true then p else 1 - p)) =
      if e ∈ S then 1 - p else 1 := by
    intro e
    by_cases he : e ∈ S <;> simp [he, Fintype.sum_bool]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

end BernoulliCylinderProbs

/-! ### Part 2: Self-Avoiding Walk Extraction & Subcritical Union Bound on `ℤ^d` -/

section SubcriticalLowerBound

open Classical

/-- A single lattice step in direction `(i, dir)`: `+e_i` if `dir = true`, `-e_i` if `dir = false`. -/
def dirStep {d : ℕ} (u : LatVertex d) (step : Fin d × Bool) : LatVertex d :=
  if step.2 then Function.update u step.1 (u step.1 + 1)
  else Function.update u step.1 (u step.1 - 1)

/-- Canonical oriented edge `(a, i)` associated with a single lattice step from `u` in direction `step`. -/
def dirStepCanonEdge {d : ℕ} (u : LatVertex d) (step : Fin d × Bool) : LatVertex d × Fin d :=
  if step.2 then (u, step.1) else (dirStep u step, step.1)

lemma dirStepCanonEdge_endpoints {d : ℕ} (u : LatVertex d) (step : Fin d × Bool) :
    canonicalEdge d (dirStepCanonEdge u step) = (u, dirStep u step) ∨
      canonicalEdge d (dirStepCanonEdge u step) = (dirStep u step, u) := by
  cases h : step.2
  · right
    simp only [dirStepCanonEdge, h, Bool.false_eq_true, ↓reduceIte, canonicalEdge, dirStep]
    congr 1
    funext j
    by_cases hj : j = step.1
    · subst hj; simp [stepVertex]
    · simp [stepVertex, hj]
  · left
    simp [dirStepCanonEdge, h, canonicalEdge, dirStep, stepVertex]

/-- The vertex reached after `k` steps of a walk code `γ : Fin R → Fin d × Bool` starting at `0`. -/
def walkCodeVert {d R : ℕ} (γ : Fin R → Fin d × Bool) : ∀ k : ℕ, k ≤ R → LatVertex d
  | 0, _ => latOrigin d
  | k + 1, hk => dirStep (walkCodeVert γ k (Nat.le_of_succ_le hk)) (γ ⟨k, hk⟩)

/-- Every coordinate of `walkCodeVert γ k hk` has absolute value `≤ k`. -/
lemma walkCodeVert_abs_le {d R : ℕ} (γ : Fin R → Fin d × Bool) :
    ∀ (k : ℕ) (hk : k ≤ R) (j : Fin d), |walkCodeVert γ k hk j| ≤ (k : ℤ)
  | 0, _, j => by simp [walkCodeVert, latOrigin]
  | k + 1, hk, j => by
    have ih := walkCodeVert_abs_le γ k (Nat.le_of_succ_le hk) j
    unfold walkCodeVert dirStep
    by_cases hb : (γ ⟨k, hk⟩).2
    · rw [if_pos hb]
      by_cases hj : j = (γ ⟨k, hk⟩).1
      · subst hj; rw [Function.update_self]; push_cast
        have := abs_le.mp ih; exact abs_le.mpr ⟨by omega, by omega⟩
      · rw [Function.update_of_ne hj]; push_cast; omega
    · rw [if_neg hb]
      by_cases hj : j = (γ ⟨k, hk⟩).1
      · subst hj; rw [Function.update_self]; push_cast
        have := abs_le.mp ih; exact abs_le.mpr ⟨by omega, by omega⟩
      · rw [Function.update_of_ne hj]; push_cast; omega

/-- The `k`-th canonical edge traversed by walk code `γ : Fin R → Fin d × Bool`. -/
def walkCodeEdge {d R : ℕ} (γ : Fin R → Fin d × Bool) (k : Fin R) : LatVertex d × Fin d :=
  dirStepCanonEdge (walkCodeVert γ k.1 (Nat.le_of_lt k.2)) (γ k)

/-- Every canonical edge of a walk of length `R` starting at `0` lies in `boxEdgeFinset d R`. -/
lemma walkCodeEdge_mem_box {d R : ℕ} (γ : Fin R → Fin d × Bool) (k : Fin R) :
    walkCodeEdge γ k ∈ boxEdgeFinset d R := by
  unfold walkCodeEdge dirStepCanonEdge
  have hk_lt : (k.1 : ℤ) < (R : ℤ) := by exact_mod_cast k.2
  have hv1 := walkCodeVert_abs_le γ k.1 (Nat.le_of_lt k.2)
  have hv2 := walkCodeVert_abs_le γ (k.1 + 1) k.2
  by_cases hb : (γ k).2
  · rw [if_pos hb, mem_boxEdgeFinset_iff]
    refine ⟨fun j => abs_le.mp (le_trans (hv1 j) (by exact_mod_cast (Nat.le_of_lt k.2))), ?_⟩
    have h1 := abs_le.mp (hv1 (γ k).1)
    dsimp only; linarith [h1.2, hk_lt]
  · rw [if_neg hb, mem_boxEdgeFinset_iff]
    have hstep_eq : dirStep (walkCodeVert γ k.1 (Nat.le_of_lt k.2)) (γ k) =
        walkCodeVert γ (k.1 + 1) k.2 := rfl
    rw [hstep_eq]
    refine ⟨fun j => abs_le.mp (le_trans (hv2 j) (by exact_mod_cast k.2)), ?_⟩
    have hprev := abs_le.mp (hv1 (γ k).1)
    dsimp only
    change (dirStep (walkCodeVert γ k.1 (Nat.le_of_lt k.2)) (γ k)) (γ k).1 < (R : ℤ)
    unfold dirStep; rw [if_neg hb, Function.update_self]
    linarith [hprev.2, hk_lt]

/-- A walk code `γ : Fin R → Fin d × Bool` is **edge-simple** if its `R` canonical edges
    are pairwise distinct. -/
def IsEdgeSimpleCode {d R : ℕ} (γ : Fin R → Fin d × Bool) : Prop :=
  Function.Injective (walkCodeEdge γ)

/-- Event that a specific walk code `γ` has all its `R` edges open in `ω : InfBondConfig d`. -/
def walkCodeOpenEvent {d R : ℕ} (γ : Fin R → Fin d × Bool) : Set (InfBondConfig d) :=
  {ω | ∀ k : Fin R,
    let e := canonicalEdge d (walkCodeEdge γ k)
    ω e.1 e.2 = true ∨ ω e.2 e.1 = true}

/-- The cylinder event: there exists an edge-simple walk code `γ` of length `R` from `0`
    whose `R` edges are all open in `ω`. -/
def sawPathEvent (d R : ℕ) : Set (InfBondConfig d) :=
  ⋃ γ ∈ (Finset.univ.filter (IsEdgeSimpleCode (d := d) (R := R))), walkCodeOpenEvent γ

lemma isCylinder_walkCodeOpenEvent {d R : ℕ} (γ : Fin R → Fin d × Bool) :
    IsCylinder (walkCodeOpenEvent γ) := by
  have heq : walkCodeOpenEvent γ =
      ⋂ k : Fin R,
        ({ω : InfBondConfig d | ω (canonicalEdge d (walkCodeEdge γ k)).1
          (canonicalEdge d (walkCodeEdge γ k)).2 = true} ∪
         {ω : InfBondConfig d | ω (canonicalEdge d (walkCodeEdge γ k)).2
          (canonicalEdge d (walkCodeEdge γ k)).1 = true}) := by
    ext ω; simp [walkCodeOpenEvent]
  rw [heq]
  have hfin : ∀ S : Finset (Fin R),
      IsCylinder (⋂ k ∈ S,
        ({ω : InfBondConfig d | ω (canonicalEdge d (walkCodeEdge γ k)).1
          (canonicalEdge d (walkCodeEdge γ k)).2 = true} ∪
         {ω : InfBondConfig d | ω (canonicalEdge d (walkCodeEdge γ k)).2
          (canonicalEdge d (walkCodeEdge γ k)).1 = true})) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isCylinder_univ
    | @insert a S ha ih =>
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      exact isCylinder_inter
        (isCylinder_union (isCylinder_bondOpen _ _) (isCylinder_bondOpen _ _)) ih
  simpa using hfin Finset.univ

lemma isCylinder_sawPathEvent (d R : ℕ) : IsCylinder (sawPathEvent d R) :=
  isCylinder_biUnion _ _ (fun γ _ => isCylinder_walkCodeOpenEvent γ)

lemma increasing_sawPathEvent (d R : ℕ) : IsIncreasingEvent (sawPathEvent d R) := by
  intro ω₁ ω₂ hle hmem
  simp only [sawPathEvent, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
  rcases hmem with ⟨γ, hsimp, hopen⟩
  refine ⟨γ, hsimp, fun k => ?_⟩
  rcases hopen k with h1 | h2
  · left; exact Bool.eq_true_of_true_le (h1 ▸ hle _ _)
  · right; exact Bool.eq_true_of_true_le (h2 ▸ hle _ _)

/-- Converting a lattice adjacency step `latAdj u v` to a direction `(i, b)` with `dirStep u (i, b) = v`. -/
lemma exists_dirStep_of_latAdj {d : ℕ} {u v : LatVertex d} (h : latAdj u v) :
    ∃ step : Fin d × Bool, dirStep u step = v := by
  rcases h with ⟨i, hrest, hdiff⟩
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdiff with hpos | hneg
  · refine ⟨(i, false), ?_⟩
    funext j; unfold dirStep; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hj]; exact hrest j hj
  · refine ⟨(i, true), ?_⟩
    funext j; unfold dirStep; simp only [↓reduceIte]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hj]; exact hrest j hj

/-- Every vertex-simple (`support.Nodup`) open walk of length `≥ R` starting at `latOrigin d`
    produces an edge-simple walk code of length `R` open in `ω`. -/
lemma sawPathEvent_of_nodup_walk {d R : ℕ} {ω : InfBondConfig d} {v : LatVertex d}
    (w : (latOpenGraph ω).Walk (latOrigin d) v) (hnodup : w.support.Nodup) (hlen : R ≤ w.length) :
    ω ∈ sawPathEvent d R := by
  have hsup_len : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have hu_lt : ∀ k : ℕ, k ≤ R → k < w.support.length := fun k hk => by omega
  let vert : ∀ k : ℕ, k ≤ R → LatVertex d := fun k hk => w.support[k]'(hu_lt k hk)
  have hvert0 : vert 0 (Nat.zero_le R) = latOrigin d := by
    simp [vert, SimpleGraph.Walk.getVert_eq_support_getElem]
  have hadj_step : ∀ k : Fin R,
      (latOpenGraph ω).Adj (vert k.1 (Nat.le_of_lt k.2)) (vert (k.1 + 1) k.2) := by
    intro k
    have h1 : vert k.1 (Nat.le_of_lt k.2) = w.getVert k.1 :=
      (w.getVert_eq_support_getElem (by omega)).symm
    have h2 : vert (k.1 + 1) k.2 = w.getVert (k.1 + 1) :=
      (w.getVert_eq_support_getElem (by omega)).symm
    rw [h1, h2]
    exact w.adj_getVert_succ (by omega : k.1 < w.length)
  let γ : Fin R → Fin d × Bool := fun k =>
    Classical.choose (exists_dirStep_of_latAdj (hadj_step k).1)
  have hγ_step : ∀ k : Fin R,
      dirStep (vert k.1 (Nat.le_of_lt k.2)) (γ k) = vert (k.1 + 1) k.2 :=
    fun k => Classical.choose_spec (exists_dirStep_of_latAdj (hadj_step k).1)
  have hwalk_eq : ∀ (k : ℕ) (hk : k ≤ R), walkCodeVert γ k hk = vert k hk := by
    intro k
    induction k with
    | zero => intro hk; exact hvert0.symm
    | succ k ih =>
      intro hk
      change dirStep (walkCodeVert γ k (Nat.le_of_succ_le hk)) (γ ⟨k, hk⟩) = vert (k + 1) hk
      rw [ih (Nat.le_of_succ_le hk)]
      exact hγ_step ⟨k, hk⟩
  have hvert_inj : ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ R) (h₂ : k₂ ≤ R),
      vert k₁ h₁ = vert k₂ h₂ → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂ heq
    exact (List.Nodup.getElem_inj_iff hnodup).mp heq
  have hsimp : IsEdgeSimpleCode γ := by
    intro k₁ k₂ heq
    have h1_raw := dirStepCanonEdge_endpoints (walkCodeVert γ k₁.1 (Nat.le_of_lt k₁.2)) (γ k₁)
    have h2_raw := dirStepCanonEdge_endpoints (walkCodeVert γ k₂.1 (Nat.le_of_lt k₂.2)) (γ k₂)
    have h1 : canonicalEdge d (walkCodeEdge γ k₂) =
        (vert k₁.1 (Nat.le_of_lt k₁.2), vert (k₁.1 + 1) k₁.2) ∨
      canonicalEdge d (walkCodeEdge γ k₂) =
        (vert (k₁.1 + 1) k₁.2, vert k₁.1 (Nat.le_of_lt k₁.2)) := by
      rw [← heq]; unfold walkCodeEdge
      rcases h1_raw with ha | hb
      · left; rw [ha, hwalk_eq _ _, hγ_step k₁]
      · right; rw [hb, hwalk_eq _ _, hγ_step k₁]
    have h2 : canonicalEdge d (walkCodeEdge γ k₂) =
        (vert k₂.1 (Nat.le_of_lt k₂.2), vert (k₂.1 + 1) k₂.2) ∨
      canonicalEdge d (walkCodeEdge γ k₂) =
        (vert (k₂.1 + 1) k₂.2, vert k₂.1 (Nat.le_of_lt k₂.2)) := by
      unfold walkCodeEdge
      rcases h2_raw with ha | hb
      · left; rw [ha, hwalk_eq _ _, hγ_step k₂]
      · right; rw [hb, hwalk_eq _ _, hγ_step k₂]
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · have hpair := h1a.symm.trans h2a
      exact Fin.ext (hvert_inj (Nat.le_of_lt k₁.2) (Nat.le_of_lt k₂.2) (congrArg Prod.fst hpair))
    · have hpair := h1a.symm.trans h2b
      have ha := hvert_inj (Nat.le_of_lt k₁.2) k₂.2 (congrArg Prod.fst hpair)
      have hb := hvert_inj k₁.2 (Nat.le_of_lt k₂.2) (congrArg Prod.snd hpair)
      omega
    · have hpair := h1b.symm.trans h2a
      have ha := hvert_inj k₁.2 (Nat.le_of_lt k₂.2) (congrArg Prod.fst hpair)
      have hb := hvert_inj (Nat.le_of_lt k₁.2) k₂.2 (congrArg Prod.snd hpair)
      omega
    · have hpair := h1b.symm.trans h2b
      exact Fin.ext (hvert_inj (Nat.le_of_lt k₁.2) (Nat.le_of_lt k₂.2) (congrArg Prod.snd hpair))
  simp only [sawPathEvent, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨γ, hsimp, fun k => ?_⟩
  have hopen := (hadj_step k).2
  have hend := dirStepCanonEdge_endpoints (walkCodeVert γ k.1 (Nat.le_of_lt k.2)) (γ k)
  have hwk : walkCodeVert γ k.1 (Nat.le_of_lt k.2) = vert k.1 (Nat.le_of_lt k.2) := hwalk_eq _ _
  change canonicalEdge d (walkCodeEdge γ k) = _ ∨ canonicalEdge d (walkCodeEdge γ k) = _ at hend
  have hend' : canonicalEdge d (walkCodeEdge γ k) = (vert k.1 (Nat.le_of_lt k.2), vert (k.1 + 1) k.2) ∨
      canonicalEdge d (walkCodeEdge γ k) = (vert (k.1 + 1) k.2, vert k.1 (Nat.le_of_lt k.2)) := by
    rwa [hwk, hγ_step k] at hend
  dsimp only
  rcases hend' with ha | hb
  · rw [ha]; exact Or.inl hopen.1
  · rw [hb]; exact Or.inl hopen.2

/-- Every step of a lattice walk changes each coordinate by at most `1`, so reaching a vertex
    `v` from `u` requires walk length `≥ |v i - u i|`. -/
lemma walk_length_ge_abs_coord {d : ℕ} {ω : InfBondConfig d} :
    ∀ {u v : LatVertex d} (w : (latOpenGraph ω).Walk u v) (i : Fin d),
      |v i - u i| ≤ (w.length : ℤ)
  | _, _, .nil, i => by simp
  | u, _, @SimpleGraph.Walk.cons _ _ _ b c hadj rest, i => by
    have ih := walk_length_ge_abs_coord rest i
    rcases hadj.1 with ⟨j, hrest, hdiff⟩
    have hstep : |b i - u i| ≤ 1 := by
      by_cases hij : i = j
      · subst hij; rw [abs_sub_comm]; exact hdiff.le
      · rw [hrest i hij, sub_self, abs_zero]; omega
    have htri : |c i - u i| ≤ |c i - b i| + |b i - u i| := by
      have : c i - u i = (c i - b i) + (b i - u i) := by ring
      rw [this]; exact abs_add_le _ _
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Bulk percolation implies `sawPathEvent d R` for every `R : ℕ`. -/
theorem bulkPercolationEvent_subset_sawPathEvent (d R : ℕ) :
    bulkPercolationEvent d ⊆ sawPathEvent d R := by
  intro ω hperc
  rcases hperc R with ⟨v, hfar, hreach⟩
  rcases hreach with ⟨w⟩
  let w' := w.bypass
  have hnodup : w'.support.Nodup := w.bypass_isPath.support_nodup
  have hlen : R ≤ w'.length := by
    rcases hfar with ⟨i, hi⟩
    have hcoord := walk_length_ge_abs_coord w' i
    simp only [latOrigin, sub_zero] at hcoord
    exact_mod_cast le_trans hi hcoord
  exact sawPathEvent_of_nodup_walk w' hnodup hlen

/-- **Bernoulli Union Bound on `sawPathEvent d R`**:
    for any box `n ≥ R`, under i.i.d. Bernoulli(`p`) embedded on `boxEdgeFinset d n`
    (with ANY exterior boundary `ξ`), `ℙ(sawPathEvent d R) ≤ (2 * d * p) ^ R`. -/
theorem bernoulli_sawPathEvent_le {d R n : ℕ} (hn : R ≤ n)
    (ξ : InfBondConfig d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    embedFinDist (freeEdgeMap d (boxEdgeFinset d n)) ξ
      (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1) (sawPathEvent d R) ≤
      ENNReal.ofReal ((2 * (d : ℝ) * p) ^ R) := by
  rw [embedFinDist_apply_eq_ofReal_expect _ _ _ (isCylinder_sawPathEvent d R).measurableSet]
  apply ENNReal.ofReal_le_ofReal
  let codes := Finset.univ.filter (IsEdgeSimpleCode (d := d) (R := R))
  have hpointwise : ∀ ω : ↥(boxEdgeFinset d n) → Bool,
      (if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ sawPathEvent d R then (1 : ℝ) else 0) ≤
        ∑ γ ∈ codes,
          if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then (1 : ℝ) else 0 := by
    intro ω
    by_cases hmem : embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ sawPathEvent d R
    · rw [if_pos hmem]
      simp only [sawPathEvent, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨γ₀, hsimp₀, hopen₀⟩
      have hγ₀ : γ₀ ∈ codes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimp₀⟩
      calc (1 : ℝ)
          = if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ₀
            then (1 : ℝ) else 0 := (if_pos hopen₀).symm
        _ ≤ ∑ γ ∈ codes,
              if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ
              then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun γ => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then (1 : ℝ) else 0) (fun γ _ => by split_ifs <;> norm_num) hγ₀
    · rw [if_neg hmem]
      exact Finset.sum_nonneg fun γ _ => by split_ifs <;> norm_num
  have hsum_expect :
      (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1).expect
        (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ sawPathEvent d R then 1 else 0) ≤
      ∑ γ ∈ codes,
        (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1).expect
          (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then 1 else 0) := by
    unfold FinDist.expect
    calc ∑ ω, (bernoulliDist p hp0 hp1).p ω *
            (if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ sawPathEvent d R then 1 else 0)
        ≤ ∑ ω, (bernoulliDist p hp0 hp1).p ω *
            ∑ γ ∈ codes,
              (if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then 1 else 0) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hpointwise ω) ((bernoulliDist p hp0 hp1).nonneg ω)
      _ = ∑ γ ∈ codes, ∑ ω, (bernoulliDist p hp0 hp1).p ω *
            (if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then 1 else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  -- Each edge-simple code `γ` has exact Bernoulli open probability `p ^ R`
  have heach : ∀ γ ∈ codes,
      (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1).expect
        (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then 1 else 0) =
      p ^ R := by
    intro γ hγ
    have hsimp : IsEdgeSimpleCode γ := (Finset.mem_filter.mp hγ).2
    let edgeOf : Fin R → ↥(boxEdgeFinset d n) :=
      fun k => ⟨walkCodeEdge γ k, boxEdgeFinset_mono hn (walkCodeEdge_mem_box γ k)⟩
    have hedgeOf_inj : Function.Injective edgeOf := fun k₁ k₂ h =>
      hsimp (congrArg Subtype.val h)
    let S : Finset ↥(boxEdgeFinset d n) := Finset.univ.image edgeOf
    have hS_card : S.card = R := by
      rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_univ, Fintype.card_fin]
    have hev_iff : ∀ ω : ↥(boxEdgeFinset d n) → Bool,
        (embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ) ↔
          (∀ e ∈ S, ω e = true) := by
      intro ω
      have heval : ∀ k : Fin R,
          let uv := canonicalEdge d (walkCodeEdge γ k)
          embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω uv.1 uv.2 = ω (edgeOf k) ∧
          embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω uv.2 uv.1 = ω (edgeOf k) := by
        intro k
        dsimp only
        constructor
        · unfold embedConfig
          let uv := canonicalEdge d (walkCodeEdge γ k)
          have hex : ∃ e : ↥(boxEdgeFinset d n),
              freeEdgeMap d (boxEdgeFinset d n) e = (uv.1, uv.2) ∨
              freeEdgeMap d (boxEdgeFinset d n) e = (uv.2, uv.1) :=
            ⟨edgeOf k, Or.inl rfl⟩
          rw [dif_pos hex]
          have hch : Classical.choose hex = edgeOf k :=
            freeEdgeMap_undirectedInj d (boxEdgeFinset d n) _ _ (Classical.choose_spec hex)
          rw [hch]
        · unfold embedConfig
          let uv := canonicalEdge d (walkCodeEdge γ k)
          have hex : ∃ e : ↥(boxEdgeFinset d n),
              freeEdgeMap d (boxEdgeFinset d n) e = (uv.2, uv.1) ∨
              freeEdgeMap d (boxEdgeFinset d n) e = (uv.1, uv.2) :=
            ⟨edgeOf k, Or.inr rfl⟩
          rw [dif_pos hex]
          have hch : Classical.choose hex = edgeOf k := by
            apply freeEdgeMap_undirectedInj d (boxEdgeFinset d n)
            rcases Classical.choose_spec hex with ha | hb
            · right; exact ha
            · left; exact hb
          rw [hch]
      constructor
      · intro hopen e he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        have hk := hopen k
        dsimp only at hk
        have ⟨h1, h2⟩ := heval k
        rw [h1, h2] at hk
        exact hk.elim id id
      · intro hall k
        have ⟨h1, _⟩ := heval k
        left; rw [h1]; exact hall (edgeOf k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    have hexp_eq :
        (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1).expect
          (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ walkCodeOpenEvent γ then 1 else 0) =
        (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1).expect
          (fun ω => if ∀ e ∈ S, ω e = true then 1 else 0) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp_rw [hev_iff ω]
    rw [hexp_eq, bernoulliDist_allOpen_prob hp0 hp1 S, hS_card]
  have hcard_le : (codes.card : ℝ) ≤ (2 * (d : ℝ)) ^ R := by
    have hnat : codes.card ≤ (2 * d) ^ R := by
      calc codes.card ≤ Fintype.card (Fin R → Fin d × Bool) := Finset.card_le_univ _
        _ = (d * 2) ^ R := by simp [Fintype.card_fun, Fintype.card_prod]
        _ = (2 * d) ^ R := by ring
    exact_mod_cast hnat
  calc (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1).expect
          (fun ω => if embedConfig (freeEdgeMap d (boxEdgeFinset d n)) ξ ω ∈ sawPathEvent d R then 1 else 0)
      ≤ ∑ γ ∈ codes, p ^ R := by
        refine le_trans hsum_expect (le_of_eq (Finset.sum_congr rfl fun γ hγ => heach γ hγ))
    _ = (codes.card : ℝ) * p ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (d : ℝ)) ^ R * p ^ R :=
        mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hp0.le R)
    _ = (2 * (d : ℝ) * p) ^ R := (mul_pow _ _ R).symm

/-- **Subcritical Extinction for Wired Infinite-Volume FK Measure (`0 < p < 1 / (2d)`)**:
    for `d ≥ 1`, `q ≥ 1`, and `0 < p < 1 / (2 * d)`, `ϕ¹_{ℤ^d, p, q}(bulkPercolationEvent d) = 0`. -/
theorem wiredFKMeasure_bulk_zero_of_lt_inv_two_mul_dim {d : ℕ} (hd : 1 ≤ d)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (hp_small : p < 1 / (2 * (d : ℝ))) :
    wiredFKMeasure hd hp0 hp1 hq (bulkPercolationEvent d) = 0 := by
  have h2dp_lt : 2 * (d : ℝ) * p < 1 := by
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    calc 2 * (d : ℝ) * p < 2 * (d : ℝ) * (1 / (2 * (d : ℝ))) :=
          mul_lt_mul_of_pos_left hp_small hd_pos
      _ = 1 := by field_simp [hd_pos.ne']
  have h2dp_nonneg : 0 ≤ 2 * (d : ℝ) * p := by positivity
  -- For every `R`, `wiredFKMeasure (sawPathEvent d R) ≤ (2 * d * p) ^ R`
  have hbound : ∀ R : ℕ,
      wiredFKMeasure hd hp0 hp1 hq (bulkPercolationEvent d) ≤
        ENNReal.ofReal ((2 * (d : ℝ) * p) ^ R) := by
    intro R
    have hstep1 : wiredFKMeasure hd hp0 hp1 hq (bulkPercolationEvent d) ≤
        wiredFKMeasure hd hp0 hp1 hq (sawPathEvent d R) :=
      measure_mono (bulkPercolationEvent_subset_sawPathEvent d R)
    have hstep2 : wiredFKMeasure hd hp0 hp1 hq (sawPathEvent d R) ≤
        ENNReal.ofReal ((2 * (d : ℝ) * p) ^ R) := by
      have htend := wiredFKMeasure_tendsto hd hp0 hp1 hq (isCylinder_sawPathEvent d R)
      refine le_of_tendsto htend ?_
      rw [Filter.eventually_atTop]
      refine ⟨R, fun n hn => ?_⟩
      have hdom : CylinderStochDom
          (wiredBoxFKMeasure d n p q hp0 hp1 (by linarith))
          (embedFinDist (freeEdgeMap d (boxEdgeFinset d n)) (allOpenConfig d)
            (bernoulliDist (E := ↥(boxEdgeFinset d n)) p hp0 hp1)) :=
        embedFinDist_stochDom_of_fin_stochDom _ _
          (bernoulli_ub_dom_fk (wiredBoxEdgeEnds d n) hp0 hp1 hq)
      exact le_trans (hdom _ (isCylinder_sawPathEvent d R) (increasing_sawPathEvent d R))
        (bernoulli_sawPathEvent_le hn (allOpenConfig d) hp0 hp1)
    exact le_trans hstep1 hstep2
  -- As `R → ∞`, `ENNReal.ofReal ((2 * d * p) ^ R) → 0`
  have htend0 : Tendsto (fun R : ℕ => ENNReal.ofReal ((2 * (d : ℝ) * p) ^ R)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one h2dp_nonneg h2dp_lt)
  exact le_antisymm (ge_of_tendsto htend0 (Filter.Eventually.of_forall hbound)) zero_le

/-- **Explicit Subcritical Lower Bound on `p_c` for the Genuine `ℤ^d` Wired FK Model**:
    `1 / (2 * d) ≤ p_c(wiredFKFamily d q)`. -/
theorem wiredFKFamily_p_c_ge (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    1 / (2 * (d : ℝ)) ≤ (wiredFKFamily d q hd hq).toPercolationModel.p_c := by
  unfold PercolationModel.p_c
  refine le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, (wiredFKFamily d q hd hq).toPercolationModel.θ_one_pos⟩⟩ ?_
  intro p hp
  by_contra hlt
  push Not at hlt
  have hθ0 : (wiredFKFamily d q hd hq).toPercolationModel.θ p = 0 := by
    change ((wiredFKFamily d q hd hq).μ_bulk p (bulkPercolationEvent d)).toReal = 0
    unfold wiredFKFamily extendUnitIntervalMeasure
    dsimp only
    by_cases hp0 : 0 < p
    · have hp1 : p < 1 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      simp only [hp0, hp1, ↓reduceDIte]
      rw [wiredFKMeasure_bulk_zero_of_lt_inv_two_mul_dim (by omega : 1 ≤ d) hp0 hp1
        (by exact_mod_cast (by omega : 1 ≤ q)) hlt]
      simp
    · simp only [hp0, ↓reduceDIte]
      rw [Measure.dirac_apply' _ (measurableSet_bulkPercolationEvent d)]
      simp [Set.indicator_of_notMem (allClosed_not_percolates d)]
  exact (ne_of_gt hp.2) hθ0

/-- **Explicit Subcritical Lower Bound on `p_c` for the Genuine `ℤ^d` Free FK Model**:
    `1 / (2 * d) ≤ p_c(freeFKFamily d q)`. -/
theorem freeFKFamily_p_c_ge (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    1 / (2 * (d : ℝ)) ≤ (freeFKFamily d q hd hq).toPercolationModel.p_c := by
  unfold PercolationModel.p_c
  refine le_csInf ⟨1, ⟨⟨zero_le_one, le_rfl⟩, (freeFKFamily d q hd hq).toPercolationModel.θ_one_pos⟩⟩ ?_
  intro p hp
  by_contra hlt
  push Not at hlt
  have hθ0 : (freeFKFamily d q hd hq).toPercolationModel.θ p = 0 := by
    change ((freeFKFamily d q hd hq).μ_bulk p (bulkPercolationEvent d)).toReal = 0
    unfold freeFKFamily extendUnitIntervalMeasure
    dsimp only
    by_cases hp0 : 0 < p
    · have hp1 : p < 1 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith
      simp only [hp0, hp1, ↓reduceDIte]
      have hle := free_bulk_percolation_le_wired_bulk_percolation (by omega : 1 ≤ d) (q := (q : ℝ)) hp0 hp1
        (by exact_mod_cast (by omega : 1 ≤ q))
      rw [wiredFKMeasure_bulk_zero_of_lt_inv_two_mul_dim (by omega : 1 ≤ d) hp0 hp1
        (by exact_mod_cast (by omega : 1 ≤ q)) hlt] at hle
      rw [le_antisymm hle zero_le]
      simp
    · simp only [hp0, ↓reduceDIte]
      rw [Measure.dirac_apply' _ (measurableSet_bulkPercolationEvent d)]
      simp [Set.indicator_of_notMem (allClosed_not_percolates d)]
  exact (ne_of_gt hp.2) hθ0

theorem wiredFKFamily_p_c_pos (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    0 < (wiredFKFamily d q hd hq).toPercolationModel.p_c :=
  lt_of_lt_of_le (by positivity) (wiredFKFamily_p_c_ge d q hd hq)

theorem freeFKFamily_p_c_pos (d q : ℕ) (hd : 3 ≤ d) (hq : 2 ≤ q) :
    0 < (freeFKFamily d q hd hq).toPercolationModel.p_c :=
  lt_of_lt_of_le (by positivity) (freeFKFamily_p_c_ge d q hd hq)

end SubcriticalLowerBound

end SlabPercolation
