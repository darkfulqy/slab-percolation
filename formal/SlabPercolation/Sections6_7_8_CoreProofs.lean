/-
  SlabPercolation/Sections6_7_8_CoreProofs.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete proofs closing the core technical mechanisms
  of Sections 6, 7, and 8 (`three.tex`, `transfer.tex`, `glue.tex`):

    1. Section 6.1 (`eq:edge`): Exact derivative in `s = log(p / (1 - p))` of
       the log-ratio of wired vs free finite-graph partition functions, and the
       boundary component-counting bound `0 ≤ log Z₁(s) - log Z₂(s) ≤ B * log q`.
    2. Section 7.1 (`lem:penalty`): Concrete finite-graph spin-to-bond transfer
       combining log-partition convexity (`logPartition_supporting_plane`),
       1-Lipschitzness (`logPartition_lipschitz`), and conditional Jensen on
       the Edwards–Sokal coupling.
    3. Section 7.2 (`lem:transferred`): Concrete Donsker–Varadhan entropy
       transfer bounding `Q.expect B ≥ (ρ - ε) / c_q - 6 * h / (u * c_q)`.
    4. Section 8.2 (`lem:merge`): Exact multi-round cluster-count halving
       termination (`N 0 ≤ 2 ^ J` and `N (i+1) ≤ max 1 (N i / 2)` ⇒ `N J ≤ 1`).
    5. Section 8.4 (`glue.tex` High-density estimates):
       - Exact greedy sup-distance-`R` independent set lemma on `Fin j → ℤ`:
         `∃ I ⊆ S`, pairwise `‖x - y‖_∞ ≥ R` and `S.card ≤ (2 * R - 1) ^ j * I.card`,
         specializing at `R = 20` to the exact paper constant `39 ^ j`.
       - Exact successive-conditioning product bound `P(⋂_{i < m} A_i) ≤ η ^ m`.
-/

import SlabPercolation.FiniteFK
import SlabPercolation.PressureAndTransfer
import SlabPercolation.ConcreteSectionBindings

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Section 6.1 (`eq:edge`) — Log-Ratio Derivative & Boundary Bound -/

section Section6LogRatio

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Number of open edges in a bond configuration `ω : E → Bool`. -/
def openEdgeCount (ω : E → Bool) : ℝ :=
  ∑ e : E, if ω e then (1 : ℝ) else 0

/-- Exponentially parametrized partition function `Z(w, s) = ∑ ω, w ω * exp (s * |ω|)`. -/
noncomputable def expPartFn (w : (E → Bool) → ℝ) (s : ℝ) : ℝ :=
  ∑ ω : E → Bool, w ω * Real.exp (s * openEdgeCount ω)

lemma expPartFn_pos {w : (E → Bool) → ℝ} (hw : ∀ ω, 0 < w ω) (s : ℝ) :
    0 < expPartFn w s := by
  unfold expPartFn
  refine Finset.sum_pos (fun ω _ => mul_pos (hw ω) (Real.exp_pos _)) Finset.univ_nonempty

/-- Edge marginal under the exponentially parametrized measure `w ω * exp(s * |ω|) / Z(w, s)`. -/
noncomputable def expEdgeProb (w : (E → Bool) → ℝ) (s : ℝ) (e : E) : ℝ :=
  (∑ ω : E → Bool, (if ω e then (1 : ℝ) else 0) * (w ω * Real.exp (s * openEdgeCount ω))) /
    expPartFn w s

/-- Exact derivative of `s ↦ log (expPartFn w s)`: equals the sum of edge open probabilities. -/
theorem hasDerivAt_log_expPartFn {w : (E → Bool) → ℝ} (hw : ∀ ω, 0 < w ω) (s : ℝ) :
    HasDerivAt (fun t => Real.log (expPartFn w t)) (∑ e : E, expEdgeProb w s e) s := by
  have hZpos : 0 < expPartFn w s := expPartFn_pos hw s
  have hderiv_Z : HasDerivAt (fun t => expPartFn w t)
      (∑ ω : E → Bool, w ω * (Real.exp (s * openEdgeCount ω) * openEdgeCount ω)) s := by
    unfold expPartFn
    refine HasDerivAt.fun_sum fun ω _ => ?_
    have h1 : HasDerivAt (fun t => t * openEdgeCount ω) (openEdgeCount ω) s := by
      simpa using (hasDerivAt_id s).mul_const (openEdgeCount ω)
    have h2 : HasDerivAt (fun t => Real.exp (t * openEdgeCount ω))
        (Real.exp (s * openEdgeCount ω) * openEdgeCount ω) s := h1.exp
    exact h2.const_mul (w ω)
  have hlog : HasDerivAt (fun t => Real.log (expPartFn w t))
      ((∑ ω : E → Bool, w ω * (Real.exp (s * openEdgeCount ω) * openEdgeCount ω)) /
        expPartFn w s) s :=
    hderiv_Z.log hZpos.ne'
  convert hlog using 1
  unfold expEdgeProb
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold openEdgeCount
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **Section 6.1 (`eq:edge`) Derivative Identity**:
    The derivative in `s = log(p / (1 - p))` of `log Z₁(s) - log Z₂(s)` equals
    `∑ e, (φ₁(ω_e) - φ₂(ω_e))`. -/
theorem fkLogRatio_hasDerivAt {w₁ w₂ : (E → Bool) → ℝ}
    (hw₁ : ∀ ω, 0 < w₁ ω) (hw₂ : ∀ ω, 0 < w₂ ω) (s : ℝ) :
    HasDerivAt (fun t => Real.log (expPartFn w₁ t) - Real.log (expPartFn w₂ t))
      (∑ e : E, (expEdgeProb w₁ s e - expEdgeProb w₂ s e)) s := by
  rw [Finset.sum_sub_distrib]
  exact (hasDerivAt_log_expPartFn hw₁ s).sub (hasDerivAt_log_expPartFn hw₂ s)

/-- **Section 6.1 Component-Counting Log-Ratio Bound**:
    If `q ≥ 1` and `w₂ ω ≤ w₁ ω ≤ q ^ B * w₂ ω` for all `ω` (e.g., comparing free vs wired
    boundary conditions on a box with boundary size `B`), then
    `0 ≤ log Z₁(s) - log Z₂(s) ≤ B * log q`. -/
theorem fkLogRatio_bound_by_boundary {w₁ w₂ : (E → Bool) → ℝ}
    (hw₁ : ∀ ω, 0 < w₁ ω) (hw₂ : ∀ ω, 0 < w₂ ω)
    {q : ℝ} (hq : 1 ≤ q) (B : ℕ)
    (hlo : ∀ ω, w₂ ω ≤ w₁ ω) (hhi : ∀ ω, w₁ ω ≤ q ^ B * w₂ ω) (s : ℝ) :
    0 ≤ Real.log (expPartFn w₁ s) - Real.log (expPartFn w₂ s) ∧
      Real.log (expPartFn w₁ s) - Real.log (expPartFn w₂ s) ≤ (B : ℝ) * Real.log q := by
  have hZ1 : 0 < expPartFn w₁ s := expPartFn_pos hw₁ s
  have hZ2 : 0 < expPartFn w₂ s := expPartFn_pos hw₂ s
  have hqpos : 0 < q := by linarith
  have hZ_lo : expPartFn w₂ s ≤ expPartFn w₁ s :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_right (hlo ω) (Real.exp_pos _).le
  have hZ_hi : expPartFn w₁ s ≤ q ^ B * expPartFn w₂ s := by
    unfold expPartFn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hhi ω) (Real.exp_pos _).le
  constructor
  · linarith [Real.log_le_log hZ2 hZ_lo]
  · have hlog_hi : Real.log (expPartFn w₁ s) ≤ Real.log (q ^ B * expPartFn w₂ s) :=
      Real.log_le_log hZ1 hZ_hi
    rw [Real.log_mul (pow_pos hqpos B).ne' hZ2.ne', Real.log_pow] at hlog_hi
    linarith

end Section6LogRatio

/-! ### Part 2: Section 7.1 (`lem:penalty`) — Concrete Spin-to-Bond Penalty Transfer -/

section Section7PenaltyTransfer

/-- **Concrete Lemma 7.1 (`transfer.tex` §7.1)**:
    Combines:
    1. Log-partition convexity at the perturbed potential `V` (`logPartition_supporting_plane`),
    2. 1-Lipschitzness in sup-norm (`logPartition_lipschitz`), and
    3. Conditional Jensen over cluster colourings (`lemma_7_1_conditional_jensen`).
    Given a finite spin space `Σ` with base weight `w_spin`, a bond space `Ω` with base
    distribution `P`, a column penalty `V₀`, a perturbed potential `V` within `δ` of `V₀`,
    and a bond observable `B_pen` satisfying the Edwards–Sokal conditional Jensen bound
    `∑ ω, P.p ω * exp (B_pen ω) ≤ partFn w_spin V₀ / partFn w_spin 0`, we obtain:
    `log (P.expect (fun ω => exp (B_pen ω))) ≤ ∑ σ, gibbsProb w_spin V σ * V σ + δ`. -/
theorem concrete_lemma_7_1_penalty_transfer
    {Sp Ω : Type*} [Fintype Sp] [Fintype Ω]
    {w_spin : Sp → ℝ} (hw : ∀ σ, 0 ≤ w_spin σ) (hw_pos : 0 < ∑ σ, w_spin σ)
    (P : FinDist Ω)
    (V₀ V : Sp → ℝ) (δ : ℝ) (hdiff : ∀ σ, |V₀ σ - V σ| ≤ δ)
    (B_pen : Ω → ℝ)
    (hES_jensen : P.expect (fun ω => Real.exp (B_pen ω)) ≤
      partFn w_spin V₀ / partFn w_spin (fun _ => 0)) :
    Real.log (P.expect (fun ω => Real.exp (B_pen ω))) ≤
      (∑ σ : Sp, gibbsProb w_spin V σ * V σ) + δ := by
  have hPexp_pos : 0 < P.expect (fun ω => Real.exp (B_pen ω)) := by
    unfold FinDist.expect
    have hex : ∃ ω₀ : Ω, 0 < P.p ω₀ := by
      by_contra h
      push_neg at h
      have h0 : ∑ ω : Ω, P.p ω ≤ 0 := Finset.sum_nonpos fun ω _ => h ω
      linarith [P.sum_eq_one]
    rcases hex with ⟨ω₀, hω₀⟩
    exact Finset.sum_pos' (fun ω _ => mul_nonneg (P.nonneg ω) (Real.exp_pos _).le)
      ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (Real.exp_pos _)⟩
  have hZ0 : 0 < partFn w_spin (fun _ => 0) := partFn_pos hw hw_pos _
  have hZV0 : 0 < partFn w_spin V₀ := partFn_pos hw hw_pos _
  have h1 : Real.log (P.expect (fun ω => Real.exp (B_pen ω))) ≤
      logPartition w_spin V₀ - logPartition w_spin (fun _ => 0) := by
    have hlog := Real.log_le_log hPexp_pos hES_jensen
    rw [Real.log_div hZV0.ne' hZ0.ne'] at hlog
    exact hlog
  -- Convexity at V: P(0) ≥ P(V) + E_V[0 - V] ⇒ P(V) - P(0) ≤ E_V[V]
  have hconv : logPartition w_spin V - logPartition w_spin (fun _ => 0) ≤
      ∑ σ : Sp, gibbsProb w_spin V σ * V σ := by
    have hsup := logPartition_supporting_plane hw hw_pos V (fun _ => 0)
    have hneg : ∑ σ : Sp, gibbsProb w_spin V σ * ((0 : ℝ) - V σ) =
        -(∑ σ : Sp, gibbsProb w_spin V σ * V σ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    linarith
  -- 1-Lipschitzness: P(V₀) - P(V) ≤ δ
  have hlip : logPartition w_spin V₀ - logPartition w_spin V ≤ δ :=
    (abs_le.mp (logPartition_lipschitz hw hw_pos V V₀ δ hdiff)).2
  linarith

/-! ### Part 3: Section 7.2 (`lem:transferred`) — Concrete Entropy Transfer Lower Bound -/

/-- **Concrete Lemma 7.2 (`transfer.tex` §7.2)**:
    Given finite distributions `Q P : FinDist Ω` with `AbsCont Q P`, if
    1. `klDiv Q.p P.p ≤ K_ent`, and
    2. `log (P.expect (fun ω => exp (-u * c_q * A * B ω))) ≤ -u * A * (ρ - ε)`,
    with `u > 0`, `c_q > 0`, `A > 0`, then
    `Q.expect B ≥ (ρ - ε) / c_q - K_ent / (u * c_q * A)`. -/
theorem concrete_lemma_7_2_entropy_transfer
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Q P : FinDist Ω) (hac : AbsCont Q P)
    (B : Ω → ℝ) {u c_q A K_ent ρ ε : ℝ}
    (hu : 0 < u) (hcq : 0 < c_q) (hA : 0 < A)
    (hkl : klDiv Q.p P.p ≤ K_ent)
    (hpen : Real.log (P.expect (fun ω => Real.exp (-u * c_q * A * B ω))) ≤ -u * A * (ρ - ε)) :
    (ρ - ε) / c_q - K_ent / (u * c_q * A) ≤ Q.expect B := by
  have hdv := donsker_varadhan Q P hac (fun ω => -u * c_q * A * B ω)
  have hlin : Q.expect (fun ω => -u * c_q * A * B ω) = -u * c_q * A * Q.expect B := by
    unfold FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hlin] at hdv
  have hcomb : -u * c_q * A * Q.expect B ≤ K_ent + (-u * A * (ρ - ε)) := by linarith
  have hdenom : 0 < u * c_q * A := mul_pos (mul_pos hu hcq) hA
  have hmul : (u * c_q * A) * ((ρ - ε) / c_q - K_ent / (u * c_q * A)) ≤
      (u * c_q * A) * Q.expect B := by
    have hlhs : (u * c_q * A) * ((ρ - ε) / c_q - K_ent / (u * c_q * A)) =
        u * A * (ρ - ε) - K_ent := by
      field_simp [hu.ne', hcq.ne', hA.ne']
    rw [hlhs]
    linarith
  exact le_of_mul_le_mul_left hmul hdenom

end Section7PenaltyTransfer

/-! ### Part 4: Section 8.2 (`lem:merge`) — Multi-Round Halving Termination -/

section Section8MergingHalving

/-- **Section 8.2 (`lem:merge`) Halving Termination**:
    If `N 0 ≤ 2 ^ J` and each round halves the active group count down to at most `max 1 (N i / 2)`,
    then after `J` rounds `N J ≤ 1`. -/
theorem multi_round_halving_le_one (N : ℕ → ℕ) (J : ℕ)
    (h0 : N 0 ≤ 2 ^ J)
    (hstep : ∀ i < J, N (i + 1) ≤ max 1 (N i / 2)) :
    N J ≤ 1 := by
  have hbound : ∀ i ≤ J, N i ≤ 2 ^ (J - i) := by
    intro i hi
    induction i with
    | zero => simpa using h0
    | succ k ih =>
      have hk : k < J := Nat.lt_of_succ_le hi
      have ihk : N k ≤ 2 ^ (J - k) := ih (Nat.le_of_lt hk)
      have h1 : N (k + 1) ≤ max 1 (N k / 2) := hstep k hk
      have hpow : 2 ^ (J - k) = 2 * 2 ^ (J - (k + 1)) := by
        have heq : J - k = (J - (k + 1)) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      have hdiv : N k / 2 ≤ 2 ^ (J - (k + 1)) := by
        rw [hpow] at ihk
        omega
      have hone : 1 ≤ 2 ^ (J - (k + 1)) := Nat.one_le_pow _ _ (by decide)
      exact le_trans h1 (max_le hone hdiv)
  simpa using hbound J le_rfl

end Section8MergingHalving

/-! ### Part 5: Section 8.4 (`glue.tex`) — Greedy `39^j` Independent Set & Conditioning Bound -/

section Section8GreedyCutCounting

/-- Coordinate box `[x_k - (R - 1), x_k + (R - 1)]^j` in `Fin j → ℤ`, which contains every
    point within sup-distance strictly less than `R` from `x`. -/
def supBall (j R : ℕ) (x : Fin j → ℤ) : Finset (Fin j → ℤ) :=
  Fintype.piFinset fun k : Fin j =>
    Finset.Icc (x k - ((R - 1 : ℕ) : ℤ)) (x k + ((R - 1 : ℕ) : ℤ))

lemma mem_supBall_of_lt {j R : ℕ} (hR : 1 ≤ R) (x y : Fin j → ℤ)
    (h : ∀ k : Fin j, Int.natAbs (x k - y k) < R) :
    y ∈ supBall j R x := by
  unfold supBall
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have hk := h k
  omega

lemma card_supBall (j R : ℕ) (hR : 1 ≤ R) (x : Fin j → ℤ) :
    (supBall j R x).card = (2 * R - 1) ^ j := by
  unfold supBall
  rw [Fintype.card_piFinset]
  have h1 : ∀ k : Fin j,
      (Finset.Icc (x k - ((R - 1 : ℕ) : ℤ)) (x k + ((R - 1 : ℕ) : ℤ))).card = 2 * R - 1 := by
    intro k
    rw [Int.card_Icc]
    omega
  simp [h1]

/-- **Section 8.4 (`glue.tex`) Greedy Sup-Distance-`R` Independent Set Lemma**:
    From any finite set `S ⊆ ℤ^j`, one can greedily select a subset `I ⊆ S` whose points are
    at pairwise sup-distance at least `R`, with `S.card ≤ (2 * R - 1) ^ j * I.card`. -/
theorem greedy_sup_dist_indep_set (j R : ℕ) (hR : 1 ≤ R) (S : Finset (Fin j → ℤ)) :
    ∃ I ⊆ S,
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ k : Fin j, R ≤ Int.natAbs (x k - y k)) ∧
      S.card ≤ (2 * R - 1) ^ j * I.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S = ∅
    · subst hS
      exact ⟨∅, Finset.Subset.refl _, fun _ hx => (Finset.notMem_empty _ hx).elim, by simp [← hn]⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨x, hx⟩
      let S' := S \ supBall j R x
      have hx_ball : x ∈ supBall j R x :=
        mem_supBall_of_lt hR x x (fun k => by simp; omega)
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hS'_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS'_sub, fun heq => by
            have : x ∈ S' := heq.symm ▸ hx
            exact (Finset.mem_sdiff.mp this).2 hx_ball⟩)
      rcases ih S'.card hS'_lt S' rfl with ⟨I', hI'_sub, hI'_sep, hI'_card⟩
      have hx_not_I' : x ∉ I' := fun hxI' => (Finset.mem_sdiff.mp (hI'_sub hxI')).2 hx_ball
      refine ⟨insert x I', Finset.insert_subset_iff.mpr ⟨hx, Finset.Subset.trans hI'_sub hS'_sub⟩,
        ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · by_contra hnear
          push_neg at hnear
          exact (Finset.mem_sdiff.mp (hI'_sub hb')).2 (mem_supBall_of_lt hR a b hnear)
        · by_contra hnear
          push_neg at hnear
          have hnear' : ∀ k : Fin j, Int.natAbs (b k - a k) < R := fun k => by
            have := hnear k
            omega
          exact (Finset.mem_sdiff.mp (hI'_sub ha')).2 (mem_supBall_of_lt hR b a hnear')
        · exact hI'_sep a ha' b hb' hab
      · rw [Finset.card_insert_of_notMem hx_not_I', Nat.mul_succ]
        have hdecomp : S.card ≤ S'.card + (supBall j R x).card := by
          have hsub : S ⊆ S' ∪ supBall j R x := by
            intro y hy
            by_cases hyb : y ∈ supBall j R x
            · exact Finset.mem_union_right _ hyb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyb⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [card_supBall j R hR x] at hdecomp
        omega

/-- **Exact `glue.tex` Line 164 Constant (`39^j`)**:
    For sup-distance threshold `R = 20`, any finite set `S ⊆ ℤ^j` contains a subset `I ⊆ S`
    at pairwise sup-distance `≥ 20` with `S.card ≤ 39 ^ j * I.card`. -/
theorem glue_greedy_39_bound (j : ℕ) (S : Finset (Fin j → ℤ)) :
    ∃ I ⊆ S,
      (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ k : Fin j, 20 ≤ Int.natAbs (x k - y k)) ∧
      S.card ≤ 39 ^ j * I.card := by
  simpa using greedy_sup_dist_indep_set j 20 (by decide) S

/-- **Section 8.4 Successive Conditioning Product Bound (`glue.tex` line 165)**:
    If a list of events `A : List (Ω → Prop)` satisfies that each event has probability at most
    `η` times the probability of the intersection of the previous events, then the probability
    of the intersection of all events is at most `η ^ A.length`. -/
theorem successive_conditioning_prod_le {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) {η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    (A : Fin m → Ω → Prop) [∀ k, DecidablePred (A k)]
    (hcond : ∀ (i : ℕ) (hi : i < m),
      (∑ ω : Ω, if (∀ k : Fin (i + 1), A ⟨k.1, by omega⟩ ω) then P.p ω else 0) ≤
        η * (∑ ω : Ω, if (∀ k : Fin i, A ⟨k.1, by omega⟩ ω) then P.p ω else 0)) :
    (∑ ω : Ω, if (∀ k : Fin m, A k ω) then P.p ω else 0) ≤ η ^ m := by
  have hprefix : ∀ r (hr : r ≤ m),
      (∑ ω : Ω, if (∀ k : Fin r, A ⟨k.1, by omega⟩ ω) then P.p ω else 0) ≤ η ^ r := by
    intro r hr
    induction r with
    | zero =>
      simp [P.sum_eq_one]
    | succ k ih =>
      have hk : k < m := Nat.lt_of_succ_le hr
      have hstep := hcond k hk
      have hih := ih (Nat.le_of_lt hk)
      calc
        (∑ ω : Ω, if (∀ j : Fin (k + 1), A ⟨j.1, by omega⟩ ω) then P.p ω else 0)
            ≤ η * (∑ ω : Ω, if (∀ j : Fin k, A ⟨j.1, by omega⟩ ω) then P.p ω else 0) := hstep
        _ ≤ η * η ^ k := mul_le_mul_of_nonneg_left hih hη
        _ = η ^ (k + 1) := by rw [pow_succ']
  simpa using hprefix m le_rfl

end Section8GreedyCutCounting

end SlabPercolation
