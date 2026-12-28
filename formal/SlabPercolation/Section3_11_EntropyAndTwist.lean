/-
  SlabPercolation/Section3_11_EntropyAndTwist.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of:

  Part 1 (`main.tex` §3 — Concrete Lemma 3.1 `eq:window-error`):
    1. `klDiv_event_pinsker_sq`: For any finite distributions `Q P : FinDist α`
       with `AbsCont Q P` and any event `B : α → Prop`,
       `2 * (Q(B) - P(B))^2 ≤ klDiv Q.p P.p`.
    2. `jensen_sq_finDist`: For any `FinDist α` and `f : α → ℝ`,
       `(μ.expect f)^2 ≤ μ.expect (fun x => (f x)^2)`.
    3. `klDiv_chain_step_window_sq`: Single-step conditional Pinsker + Jensen
       chain-rule step on `α × β`.
    4. `klDiv_multi_window_lower_bound` & `eq_3_1_window_error`:
       **Concrete Lemma 3.1 (`eq:window-error`)** — For any `k`-window joint
       distribution `Q P : FinDist (Fin k → α)` (`1 ≤ k`) with `AbsCont Q P`,
       if each window `r < k` has `Q`-probability `a` for `B` and `P`-conditional
       probability given the prefix `ω_{<r}` in `[lo, hi]`, then for any `d ≥ 0`
       with `d ≤ lo - a ∨ d ≤ a - hi`:
       `2 * k * d^2 ≤ klDiv Q.p P.p` and `d ≤ √(klDiv Q.p P.p / (2 * k))`.

  Part 2 (`ends.tex` §11 — Concrete Theorem 11.1 Cyclic Twist & `eq:signed`):
    5. `w_sub_Pw_eq`: For `q ≥ 1`, `w_c = -c`, and cyclic shift `(P v)_c = v_{(c-1) mod q}`,
       `w_c - (P w)_c = (if c = 0 then q else 0) - 1`.
    6. `cyclicPermVec_inner` & `twist_contrast_inner`: Orthogonality of `P` and
       `⟨w - P w, m⟩ = q * m_0 - 1` for every probability vector `m`.
    7. `eq_11_2_signed_contrast`: Exact orthogonal seam-cancellation telescoping
       identities for `U^j` and `U^{-j}` (`1 ≤ j ≤ n`) on heights `[-n, n-1]`,
       yielding `\eqref{eq:signed}` of `ends.tex`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Section 3 (`main.tex` Lemma 3.1 `eq:window-error`) -/

section Section3WindowEntropy

/-- **Binary Event Pinsker Inequality on `FinDist`**:
    For any `Q P : FinDist α` with `AbsCont Q P` and any event `B : α → Prop`,
    `2 * (Q(B) - P(B))^2 ≤ klDiv Q.p P.p`. -/
theorem klDiv_event_pinsker_sq {α : Type*} [Fintype α] [DecidableEq α]
    (Q P : FinDist α) (hac : AbsCont Q P) (B : α → Prop) [DecidablePred B] :
    2 * (Q.expect (fun x => if B x then (1 : ℝ) else 0) -
         P.expect (fun x => if B x then (1 : ℝ) else 0)) ^ 2 ≤ klDiv Q.p P.p := by
  set a := Q.expect (fun x => if B x then (1 : ℝ) else 0)
  set b := P.expect (fun x => if B x then (1 : ℝ) else 0)
  have ha_eq : a = ∑ x ∈ Finset.univ.filter B, Q.p x := by
    change ∑ x : α, Q.p x * (if B x then (1 : ℝ) else 0) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by by_cases h : B x <;> simp [h]
  have hb_eq : b = ∑ x ∈ Finset.univ.filter B, P.p x := by
    change ∑ x : α, P.p x * (if B x then (1 : ℝ) else 0) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by by_cases h : B x <;> simp [h]
  have ha0 : 0 ≤ a := by
    rw [ha_eq]; exact Finset.sum_nonneg fun x _ => Q.nonneg x
  have ha1 : a ≤ 1 := by
    rw [ha_eq, ← Q.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg Q.nonneg
  have hb0 : 0 ≤ b := by
    rw [hb_eq]; exact Finset.sum_nonneg fun x _ => P.nonneg x
  have hb1 : b ≤ 1 := by
    rw [hb_eq, ← P.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg P.nonneg
  -- Handle boundary cases b = 0 or b = 1 using AbsCont Q P
  by_cases hb_zero : b = 0
  · have hP0 : ∀ x, B x → P.p x = 0 := by
      intro x hx
      have hle : P.p x ≤ b := by
        rw [hb_eq]
        exact Finset.single_le_sum (fun y _ => P.nonneg y)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      linarith [P.nonneg x]
    have ha_zero : a = 0 := by
      rw [ha_eq]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_contra hQ
      have hPpos := hac x hQ
      linarith [hP0 x (Finset.mem_filter.mp hx).2]
    rw [ha_zero, hb_zero]
    simpa using klDiv_nonneg Q P hac
  · by_cases hb_one : b = 1
    · have hPc0 : ∀ x, ¬ B x → P.p x = 0 := by
        intro x hx
        have hcomp : ∑ y ∈ Finset.univ.filter (fun y => ¬ B y), P.p y = 0 := by
          have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ B P.p
          rw [← hb_eq, hb_one, P.sum_eq_one] at hsplit
          linarith
        have hle : P.p x ≤ ∑ y ∈ Finset.univ.filter (fun y => ¬ B y), P.p y :=
          Finset.single_le_sum (fun y _ => P.nonneg y)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        linarith [P.nonneg x]
      have ha_one : a = 1 := by
        have hcomp : ∑ y ∈ Finset.univ.filter (fun y => ¬ B y), Q.p y = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          by_contra hQ
          have hPpos := hac x hQ
          linarith [hPc0 x (Finset.mem_filter.mp hx).2]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ B Q.p
        rw [← ha_eq, hcomp, Q.sum_eq_one] at hsplit
        linarith
      rw [ha_one, hb_one]
      simpa using klDiv_nonneg Q P hac
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_zero)
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 hb_one
      -- Push forward to Bool × α and apply klDiv_marginal_le + binary_pinsker
      let pairQ : FinDist (Bool × α) :=
        { p := fun z => if z.1 = decide (B z.2) then Q.p z.2 else 0
          nonneg := fun z => by split_ifs <;> [exact Q.nonneg z.2; exact le_rfl]
          sum_eq_one := by
            rw [Fintype.sum_prod_type_right]
            have h : ∀ x : α, (∑ c : Bool, if c = decide (B x) then Q.p x else 0) = Q.p x :=
              fun x => by rw [Finset.sum_ite_eq' Finset.univ (decide (B x))]; simp
            simp_rw [h]; exact Q.sum_eq_one }
      let pairP : FinDist (Bool × α) :=
        { p := fun z => if z.1 = decide (B z.2) then P.p z.2 else 0
          nonneg := fun z => by split_ifs <;> [exact P.nonneg z.2; exact le_rfl]
          sum_eq_one := by
            rw [Fintype.sum_prod_type_right]
            have h : ∀ x : α, (∑ c : Bool, if c = decide (B x) then P.p x else 0) = P.p x :=
              fun x => by rw [Finset.sum_ite_eq' Finset.univ (decide (B x))]; simp
            simp_rw [h]; exact P.sum_eq_one }
      have hac_pair : AbsCont pairQ pairP := by
        intro z hz
        dsimp [pairQ, pairP] at hz ⊢
        split_ifs at hz ⊢ with h
        · exact hac z.2 hz
        · exact absurd rfl hz
      have hpair_eq : klDiv pairQ.p pairP.p = klDiv Q.p P.p := by
        unfold klDiv
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_bool]
        cases hB : decide (B x) <;> simp [pairQ, pairP, hB]
      have hmarg := klDiv_marginal_le pairQ pairP hac_pair
      rw [hpair_eq] at hmarg
      have hQt : pairQ.fst.p true = a := by
        dsimp [FinDist.fst, pairQ]
        rw [ha_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by by_cases h : B x <;> simp [h]
      have hQf : pairQ.fst.p false = 1 - a := by
        have h1 := pairQ.fst.sum_eq_one
        rw [Fintype.sum_bool, hQt] at h1
        linarith
      have hPt : pairP.fst.p true = b := by
        dsimp [FinDist.fst, pairP]
        rw [hb_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by by_cases h : B x <;> simp [h]
      have hPf : pairP.fst.p false = 1 - b := by
        have h1 := pairP.fst.sum_eq_one
        rw [Fintype.sum_bool, hPt] at h1
        linarith
      have hkl_bin : klDiv pairQ.fst.p pairP.fst.p = klBin a b := by
        unfold klDiv klBin
        rw [Fintype.sum_bool, hQt, hQf, hPt, hPf]
        by_cases ha0' : a = 0 <;> by_cases ha1' : a = 1
        · linarith
        · simp [ha0']
        · simp [ha1']
        · have hsub : 1 - a ≠ 0 := by intro h; apply ha1'; linarith
          simp [ha0', ha1', hsub]
      rw [hkl_bin] at hmarg
      exact le_trans (binary_pinsker a b ha0 ha1 hb_pos hb_lt1) hmarg

/-- **Jensen's Inequality for Squares on `FinDist`**:
    `(μ.expect f)^2 ≤ μ.expect (fun x => (f x)^2)`. -/
theorem jensen_sq_finDist {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) :
    (μ.expect f) ^ 2 ≤ μ.expect (fun x => (f x) ^ 2) := by
  have hnn : 0 ≤ μ.expect (fun x => (f x - μ.expect f) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _)
  have hexp : μ.expect (fun x => (f x - μ.expect f) ^ 2) =
      μ.expect (fun x => (f x) ^ 2) - (μ.expect f) ^ 2 := by
    unfold FinDist.expect
    have h1 : ∀ x : α, μ.p x * (f x - ∑ y, μ.p y * f y) ^ 2 =
        μ.p x * (f x) ^ 2 - 2 * (∑ y, μ.p y * f y) * (μ.p x * f x) +
          (∑ y, μ.p y * f y) ^ 2 * μ.p x := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.sum_eq_one]
    ring
  linarith

/-- Reindexing equivalence between `(Fin (k + 1) → α)` and `(Fin k → α) × α` splitting off
    the last coordinate `Fin.last k`. -/
def finSuccEquivProd (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ (Fin k → α) × α where
  toFun ω := (fun i => ω i.castSucc, ω (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv ω := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i
    · simp
    · simp

/-- Pushforward of a `FinDist` along an equivalence `e : α ≃ β` preserves `klDiv`. -/
def FinDist.mapEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ : FinDist α) : FinDist β where
  p := fun b => μ.p (e.symm b)
  nonneg := fun b => μ.nonneg (e.symm b)
  sum_eq_one := by
    rw [Fintype.sum_equiv e.symm _ (fun a => μ.p a) (fun _ => rfl)]
    exact μ.sum_eq_one

lemma klDiv_mapEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Q P : FinDist α) :
    klDiv (Q.mapEquiv e).p (P.mapEquiv e).p = klDiv Q.p P.p := by
  unfold klDiv FinDist.mapEquiv
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma absCont_mapEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {Q P : FinDist α} (hac : AbsCont Q P) :
    AbsCont (Q.mapEquiv e) (P.mapEquiv e) :=
  fun b hb => hac (e.symm b) hb

lemma absCont_fst {α β : Type*} [Fintype α] [Fintype β]
    {Q P : FinDist (α × β)} (hac : AbsCont Q P) :
    AbsCont Q.fst P.fst := by
  intro x hxQ
  have hex : ∃ y : β, Q.p (x, y) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hxQ
    exact Finset.sum_eq_zero fun y _ => hall y
  rcases hex with ⟨y, hQxy⟩
  have hPxy : 0 < P.p (x, y) := hac (x, y) hQxy
  have hle : P.p (x, y) ≤ P.fst.p x :=
    Finset.single_le_sum (f := fun y' => P.p (x, y'))
      (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y)
  linarith

/-- Marginal obtained by dropping the last coordinate of a `(k + 1)`-window distribution. -/
def FinDist.dropLast {α : Type*} [Fintype α] {k : ℕ}
    (μ : FinDist (Fin (k + 1) → α)) : FinDist (Fin k → α) :=
  (μ.mapEquiv (finSuccEquivProd α k)).fst

/-- Single-step conditional Pinsker + Jensen lower bound on a product `α × β`:
    if `Q, P : FinDist (α × β)` with `AbsCont Q P` satisfy
    `Q(B(y)) = a` and for every `x` with `Q_X(x) ≠ 0`, `P(B(y) | X = x) ∈ [lo, hi]`,
    and `d ≥ 0` satisfies `d ≤ lo - a ∨ d ≤ a - hi`, then
    `klDiv Q.fst.p P.fst.p + 2 * d ^ 2 ≤ klDiv Q.p P.p`. -/
theorem klDiv_chain_step_window_sq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Q P : FinDist (α × β)) (hac : AbsCont Q P)
    (B : β → Prop) [DecidablePred B] {a lo hi d : ℝ}
    (hd0 : 0 ≤ d) (hdist : d ≤ lo - a ∨ d ≤ a - hi)
    (hQa : Q.expect (fun z => if B z.2 then (1 : ℝ) else 0) = a)
    (hPcond : ∀ (x : α) (_hxQ : Q.fst.p x ≠ 0) (hxP : P.fst.p x ≠ 0),
      lo ≤ (P.cond x hxP).expect (fun y => if B y then (1 : ℝ) else 0) ∧
      (P.cond x hxP).expect (fun y => if B y then (1 : ℝ) else 0) ≤ hi) :
    klDiv Q.fst.p P.fst.p + 2 * d ^ 2 ≤ klDiv Q.p P.p := by
  rw [klDiv_chain_rule Q P hac]
  have hxP_of_Q : ∀ x : α, Q.fst.p x ≠ 0 → P.fst.p x ≠ 0 :=
    fun x hxQ => (absCont_fst hac x hxQ).ne'
  let Δ : α → ℝ := fun x =>
    if hx : Q.fst.p x = 0 then 0
    else (Q.cond x hx).expect (fun y => if B y then (1 : ℝ) else 0) -
         (P.cond x (hxP_of_Q x hx)).expect (fun y => if B y then (1 : ℝ) else 0)
  -- Step 1: By `klDiv_event_pinsker_sq`, each conditional KL is ≥ 2 * (Δ x)^2
  have hterm : ∀ x : α,
      2 * (Q.fst.p x * (Δ x) ^ 2) ≤
      (if hx : Q.fst.p x = 0 then 0
       else Q.fst.p x * klDiv (Q.cond x hx).p (P.cond x (hxP_of_Q x hx)).p) := by
    intro x
    by_cases hx : Q.fst.p x = 0
    · simp [Δ, hx]
    · simp only [hx, ↓reduceDIte, Δ]
      have hac_cond : AbsCont (Q.cond x hx) (P.cond x (hxP_of_Q x hx)) := by
        intro y hy
        dsimp [FinDist.cond] at hy ⊢
        have hQxy : Q.p (x, y) ≠ 0 := fun h0 => by simp [h0] at hy
        have hPpos : 0 < P.p (x, y) := hac (x, y) hQxy
        have hPx_pos : 0 < P.fst.p x := lt_of_le_of_ne (P.fst.nonneg x) (Ne.symm (hxP_of_Q x hx))
        exact div_pos hPpos hPx_pos
      have hpin := klDiv_event_pinsker_sq (Q.cond x hx) (P.cond x (hxP_of_Q x hx)) hac_cond B
      have hQx_nn : 0 ≤ Q.fst.p x := Q.fst.nonneg x
      nlinarith
  -- Step 2: By Jensen's inequality for squares, `2 * (Q.fst.expect Δ)^2 ≤ 2 * Q.fst.expect (Δ^2)`
  have hsum_le : 2 * (Q.fst.expect Δ) ^ 2 ≤
      ∑ x : α, (if hx : Q.fst.p x = 0 then 0
        else Q.fst.p x * klDiv (Q.cond x hx).p (P.cond x (hxP_of_Q x hx)).p) := by
    calc
      2 * (Q.fst.expect Δ) ^ 2 ≤ 2 * Q.fst.expect (fun x => (Δ x) ^ 2) :=
        mul_le_mul_of_nonneg_left (jensen_sq_finDist Q.fst Δ) (by norm_num)
      _ = ∑ x : α, 2 * (Q.fst.p x * (Δ x) ^ 2) := by
            unfold FinDist.expect; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hterm x
  -- Step 3: Compute Q.fst.expect Δ = a - b_avg where b_avg ∈ [lo, hi], so |Q.fst.expect Δ| ≥ d!
  have hQ_law : Q.fst.expect (fun x =>
      if hx : Q.fst.p x = 0 then 0
      else (Q.cond x hx).expect (fun y => if B y then (1 : ℝ) else 0)) = a := by
    rw [← hQa]
    unfold FinDist.expect
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : Q.fst.p x = 0
    · simp only [hx, ↓reduceDIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      have hQxy : Q.p (x, y) = 0 := by
        have hle : Q.p (x, y) ≤ Q.fst.p x :=
          Finset.single_le_sum (f := fun y' => Q.p (x, y'))
            (fun y' _ => Q.nonneg (x, y')) (Finset.mem_univ y)
        linarith [Q.nonneg (x, y)]
      simp [hQxy]
    · simp only [hx, ↓reduceDIte, FinDist.cond]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      field_simp [hx]
  let b_avg := Q.fst.expect (fun x =>
      if hx : Q.fst.p x = 0 then lo
      else (P.cond x (hxP_of_Q x hx)).expect (fun y => if B y then (1 : ℝ) else 0))
  have hb_lo : lo ≤ b_avg := by
    calc
      lo = ∑ x : α, Q.fst.p x * lo := by rw [← Finset.sum_mul, Q.fst.sum_eq_one, one_mul]
      _ ≤ b_avg := by
        unfold b_avg FinDist.expect
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : Q.fst.p x = 0
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          exact mul_le_mul_of_nonneg_left (hPcond x hx (hxP_of_Q x hx)).1 (Q.fst.nonneg x)
  have hb_hi : b_avg ≤ hi := by
    calc
      b_avg ≤ ∑ x : α, Q.fst.p x * hi := by
        unfold b_avg FinDist.expect
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : Q.fst.p x = 0
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          exact mul_le_mul_of_nonneg_left (hPcond x hx (hxP_of_Q x hx)).2 (Q.fst.nonneg x)
      _ = hi := by rw [← Finset.sum_mul, Q.fst.sum_eq_one, one_mul]
  have hΔ_eq : Q.fst.expect Δ = a - b_avg := by
    rw [← hQ_law]
    change ∑ x : α, Q.fst.p x * Δ x =
      (∑ x : α, Q.fst.p x * (if hx : Q.fst.p x = 0 then 0
        else (Q.cond x hx).expect (fun y => if B y then (1 : ℝ) else 0))) -
      (∑ x : α, Q.fst.p x * (if hx : Q.fst.p x = 0 then lo
        else (P.cond x (hxP_of_Q x hx)).expect (fun y => if B y then (1 : ℝ) else 0)))
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : Q.fst.p x = 0
    · simp [Δ, hx]
    · simp only [Δ, hx, ↓reduceDIte]
      ring
  have hd_sq : d ^ 2 ≤ (Q.fst.expect Δ) ^ 2 := by
    rw [hΔ_eq]
    rcases hdist with h1 | h2
    · have : d ≤ b_avg - a := by linarith
      nlinarith
    · have : d ≤ a - b_avg := by linarith
      nlinarith
  linarith

/-- Recursive hypothesis for **Concrete Lemma 3.1 (`main.tex` `eq:window-error`)**:
    for every window `r < k`, the `r`-th marginal `Q`-probability of `B` equals `a`,
    and conditional on any positive-mass prefix `ω_{<r}`, the `P`-conditional probability
    of `B(ω_r)` lies in `[lo, hi]`. -/
def WindowCondBounds {α : Type*} [Fintype α] [DecidableEq α]
    (B : α → Prop) [DecidablePred B] (a lo hi : ℝ) :
    ∀ {k : ℕ}, FinDist (Fin k → α) → FinDist (Fin k → α) → Prop
  | 0, _, _ => True
  | k + 1, Q, P =>
    Q.expect (fun ω => if B (ω (Fin.last k)) then (1 : ℝ) else 0) = a ∧
    (∀ (x : Fin k → α) (_hxQ : Q.dropLast.p x ≠ 0) (hxP : P.dropLast.p x ≠ 0),
      lo ≤ ((P.mapEquiv (finSuccEquivProd α k)).cond x hxP).expect
              (fun y => if B y then (1 : ℝ) else 0) ∧
      ((P.mapEquiv (finSuccEquivProd α k)).cond x hxP).expect
              (fun y => if B y then (1 : ℝ) else 0) ≤ hi) ∧
    WindowCondBounds B a lo hi Q.dropLast P.dropLast

/-- **Concrete Lemma 3.1 (`main.tex` `eq:window-error`) — Multi-Window Chain-Rule Bound**:
    For any `k : ℕ` and `Q P : FinDist (Fin k → α)` with `AbsCont Q P` satisfying
    `WindowCondBounds B a lo hi Q P` and `0 ≤ d` with `d ≤ lo - a ∨ d ≤ a - hi`:
    `2 * k * d^2 ≤ klDiv Q.p P.p`. -/
theorem klDiv_multi_window_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    (B : α → Prop) [DecidablePred B] {a lo hi d : ℝ}
    (hd0 : 0 ≤ d) (hdist : d ≤ lo - a ∨ d ≤ a - hi) :
    ∀ {k : ℕ} (Q P : FinDist (Fin k → α)),
      AbsCont Q P →
      WindowCondBounds B a lo hi Q P →
      2 * (k : ℝ) * d ^ 2 ≤ klDiv Q.p P.p
  | 0, Q, P, hac, _ => by
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact klDiv_nonneg Q P hac
  | k + 1, Q, P, hac, ⟨hQa, hPcond, hprev⟩ => by
      let e := finSuccEquivProd α k
      let Q' := Q.mapEquiv e
      let P' := P.mapEquiv e
      have hac' : AbsCont Q' P' := absCont_mapEquiv e hac
      have hQa' : Q'.expect (fun z => if B z.2 then (1 : ℝ) else 0) = a := by
        rw [← hQa]
        dsimp only [Q', FinDist.expect, FinDist.mapEquiv]
        exact Fintype.sum_equiv e.symm _ _ (fun z => by
          simp [e, finSuccEquivProd])
      have hstep := klDiv_chain_step_window_sq Q' P' hac' B hd0 hdist hQa' hPcond
      have hih := klDiv_multi_window_lower_bound B hd0 hdist Q.dropLast P.dropLast
        (absCont_fst hac') hprev
      have hkl_eq : klDiv Q'.p P'.p = klDiv Q.p P.p := klDiv_mapEquiv e Q P
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      change 2 * ((k : ℝ) + 1) * d ^ 2 ≤ klDiv Q.p P.p
      change 2 * (k : ℝ) * d ^ 2 ≤ klDiv Q'.fst.p P'.fst.p at hih
      linarith

/-- **Section 3 (`main.tex` `eq:window-error`) Square-Root Form**:
    From `2 * k * d^2 ≤ H` with `1 ≤ k`, `0 ≤ d`, we obtain `d ≤ √(H / (2 * k))`. -/
theorem window_error_sqrt_bound {k : ℕ} (hk : 1 ≤ k) {d H : ℝ}
    (hd0 : 0 ≤ d) (hbound : 2 * (k : ℝ) * d ^ 2 ≤ H) :
    d ≤ Real.sqrt (H / (2 * (k : ℝ))) := by
  have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hsq : d ^ 2 ≤ H / (2 * (k : ℝ)) := by
    rw [le_div_iff₀ hkpos]
    linarith
  calc
    d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd0).symm
    _ ≤ Real.sqrt (H / (2 * (k : ℝ))) := Real.sqrt_le_sqrt hsq

/-- **End-to-End Concrete Lemma 3.1 (`main.tex` `eq:window-error`)**:
    For `1 ≤ k` windows under `WindowCondBounds B a lo hi Q P` and `AbsCont Q P`,
    `d ≤ √(klDiv Q.p P.p / (2 * k))`. -/
theorem eq_3_1_window_error {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (Q P : FinDist (Fin k → α)) (hac : AbsCont Q P)
    (B : α → Prop) [DecidablePred B] {a lo hi d : ℝ}
    (hd0 : 0 ≤ d) (hdist : d ≤ lo - a ∨ d ≤ a - hi)
    (hwin : WindowCondBounds B a lo hi Q P) :
    d ≤ Real.sqrt (klDiv Q.p P.p / (2 * (k : ℝ))) :=
  window_error_sqrt_bound hk hd0 (klDiv_multi_window_lower_bound B hd0 hdist Q P hac hwin)

end Section3WindowEntropy

/-! ### Part 2: Section 11 (`ends.tex` Theorem 11.1 Cyclic Twist & `\eqref{eq:signed}`) -/

section Section11CyclicTwist

/-- Cyclic shift on `Fin q`: `c ↦ (c + 1) mod q`. -/
def cyclicShift (q : ℕ) (hq : 0 < q) (c : Fin q) : Fin q :=
  ⟨(c.1 + 1) % q, Nat.mod_lt _ hq⟩

/-- Inverse cyclic shift on `Fin q`: `c ↦ (c + q - 1) mod q`. -/
def cyclicShiftInv (q : ℕ) (hq : 0 < q) (c : Fin q) : Fin q :=
  ⟨(c.1 + q - 1) % q, Nat.mod_lt _ hq⟩

lemma cyclicShift_inv_left (q : ℕ) (hq : 0 < q) (c : Fin q) :
    cyclicShiftInv q hq (cyclicShift q hq c) = c := by
  apply Fin.ext
  unfold cyclicShiftInv cyclicShift
  dsimp only
  have hc := c.2
  by_cases hlast : c.1 + 1 = q
  · rw [hlast, Nat.mod_self]
    simp only [zero_add]
    have : q - 1 < q := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  · have hlt : c.1 + 1 < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : c.1 + 1 + q - 1 = c.1 + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

lemma cyclicShift_inv_right (q : ℕ) (hq : 0 < q) (c : Fin q) :
    cyclicShift q hq (cyclicShiftInv q hq c) = c := by
  apply Fin.ext
  unfold cyclicShiftInv cyclicShift
  dsimp only
  have hc := c.2
  by_cases h0 : c.1 = 0
  · rw [h0]
    simp only [zero_add]
    have hlt : q - 1 < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : q - 1 + 1 = q := by omega
    rw [heq, Nat.mod_self]
  · have heq : c.1 + q - 1 = (c.1 - 1) + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.1 - 1 < q)]
    have heq2 : c.1 - 1 + 1 = c.1 := by omega
    rw [heq2, Nat.mod_eq_of_lt hc]

/-- Permutation operator `P` on `ℝ^q`: `(P v)_c = v_{P⁻¹ c}` (so `P e_j = e_{j+1 mod q}`). -/
def cyclicPermVec (q : ℕ) (hq : 0 < q) (v : Fin q → ℝ) : Fin q → ℝ :=
  fun c => v (cyclicShiftInv q hq c)

/-- Weight vector `w_c = -c` from `ends.tex` line 167. -/
def twistWeight (q : ℕ) (c : Fin q) : ℝ := -(c.1 : ℝ)

/-- **Section 11 (`ends.tex` line 169) Exact Contrast Vector Identity**:
    `w - P w = q e_0 - 1`, i.e., for every colour `c : Fin q`,
    `w_c - (P w)_c = (if c.1 = 0 then q else 0) - 1`. -/
theorem w_sub_Pw_eq (q : ℕ) (hq : 0 < q) (c : Fin q) :
    twistWeight q c - cyclicPermVec q hq (twistWeight q) c =
      (if c.1 = 0 then (q : ℝ) else 0) - 1 := by
  unfold twistWeight cyclicPermVec cyclicShiftInv
  dsimp only
  have hc := c.2
  by_cases h0 : c.1 = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, zero_add]
    have hlt : q - 1 < q := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    ring
  · simp only [h0, ↓reduceIte]
    have heq : c.1 + q - 1 = (c.1 - 1) + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.1 - 1 < q),
        Nat.cast_sub (by omega : 1 ≤ c.1)]
    push_cast
    ring

/-- Orthogonality of `P`: `∑ c, (P u)_c * (P v)_c = ∑ c, u_c * v_c`. -/
theorem cyclicPermVec_inner (q : ℕ) (hq : 0 < q) (u v : Fin q → ℝ) :
    ∑ c : Fin q, cyclicPermVec q hq u c * cyclicPermVec q hq v c =
      ∑ c : Fin q, u c * v c := by
  unfold cyclicPermVec
  let e : Fin q ≃ Fin q :=
    ⟨cyclicShiftInv q hq, cyclicShift q hq, cyclicShift_inv_right q hq, cyclicShift_inv_left q hq⟩
  exact Fintype.sum_equiv e (fun c => u (cyclicShiftInv q hq c) * v (cyclicShiftInv q hq c))
    (fun c => u c * v c) (fun _ => rfl)

/-- Inner product of `(w - P w)` with any probability vector `m` (`∑ c, m c = 1`) equals
    `q * m 0 - 1` (`ends.tex` line 182). -/
theorem twist_contrast_inner (q : ℕ) (hq : 0 < q) (m : Fin q → ℝ) (hm : ∑ c : Fin q, m c = 1) :
    ∑ c : Fin q, (twistWeight q c - cyclicPermVec q hq (twistWeight q) c) * m c =
      (q : ℝ) * m ⟨0, hq⟩ - 1 := by
  simp_rw [w_sub_Pw_eq q hq, sub_mul, one_mul, Finset.sum_sub_distrib, hm]
  congr 1
  have hsingle : ∀ c : Fin q,
      (if c.1 = 0 then (q : ℝ) else 0) * m c =
      if c = ⟨0, hq⟩ then (q : ℝ) * m ⟨0, hq⟩ else 0 := by
    intro c
    by_cases hc : c = ⟨0, hq⟩
    · subst hc; simp
    · have hne : c.1 ≠ 0 := fun h => hc (Fin.ext h)
      simp [hc, hne]
  simp_rw [hsingle]
  simp

/-- **Section 11 (`ends.tex` `\eqref{eq:signed}`) Exact Telescoping Sign Inequality**:
    On heights `Fin (2 * n)` (representing `[-n, n-1]` shifted by `+n`, with `z < n` negative
    and `z ≥ n` nonnegative), let `T z = if z < n then P w else w` and let `m : Fin (2 * n) → Fin q → ℝ`
    be a column of probability vectors. For any `1 ≤ j ≤ n`:
    1. The upward cyclic shift by `j` (with seam twist `P`) gives
       `∑ z, ⟨T z, (U^j m)_z - m_z⟩ = ∑_{z ∈ [n-j, n-1]} (q * m_z(0) - 1)`.
    2. The downward cyclic shift by `j` (with seam twist `P⁻¹`) gives
       `∑ z, ⟨T z, (U^{-j} m)_z - m_z⟩ = - ∑_{z ∈ [n, n+j-1]} (q * m_z(0) - 1)`.
    Hence if both inner products are `≤ 0` (by convexity and `U`-invariance of pressure),
    `∑_{z ∈ [n-j, n-1]} (q * m_z(0) - 1) ≤ 0 ≤ ∑_{z ∈ [n, n+j-1]} (q * m_z(0) - 1)`. -/
theorem eq_11_2_signed_contrast {q n j : ℕ} (hq : 0 < q) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (m : Fin (2 * n) → Fin q → ℝ)
    (hm : ∀ z : Fin (2 * n), ∑ c : Fin q, m z c = 1) :
    let T : Fin (2 * n) → Fin q → ℝ := fun z =>
      if z.1 < n then cyclicPermVec q hq (twistWeight q) else twistWeight q
    let Upos : Fin (2 * n) → Fin q → ℝ := fun z =>
      if h : j ≤ z.1 then m ⟨z.1 - j, by omega⟩
      else cyclicPermVec q hq (m ⟨z.1 + 2 * n - j, by omega⟩)
    let Uneg : Fin (2 * n) → Fin q → ℝ := fun z =>
      if h : z.1 + j < 2 * n then m ⟨z.1 + j, h⟩
      else fun c => m ⟨z.1 + j - 2 * n, by omega⟩ (cyclicShift q hq c)
    (∑ z : Fin (2 * n), ∑ c : Fin q, T z c * (Upos z c - m z c) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (2 * n) => n - j ≤ z.1 ∧ z.1 < n),
        ((q : ℝ) * m z ⟨0, hq⟩ - 1)) ∧
    (∑ z : Fin (2 * n), ∑ c : Fin q, T z c * (Uneg z c - m z c) =
      -(∑ z ∈ Finset.univ.filter (fun z : Fin (2 * n) => n ≤ z.1 ∧ z.1 < n + j),
        ((q : ℝ) * m z ⟨0, hq⟩ - 1))) := by
  intro T Upos Uneg
  have h2n : 0 < 2 * n := by omega
  let σp : Fin (2 * n) ≃ Fin (2 * n) :=
    { toFun := fun z => ⟨(z.1 + j) % (2 * n), Nat.mod_lt _ h2n⟩
      invFun := fun z => ⟨(z.1 + 2 * n - j) % (2 * n), Nat.mod_lt _ h2n⟩
      left_inv := fun z => by
        apply Fin.ext; dsimp only
        have hz := z.2
        by_cases h : z.1 + j < 2 * n
        · rw [Nat.mod_eq_of_lt h]
          have : z.1 + j + 2 * n - j = z.1 + 2 * n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
        · have heq : z.1 + j = (z.1 + j - 2 * n) + 2 * n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : z.1 + j - 2 * n < 2 * n)]
          have : z.1 + j - 2 * n + 2 * n - j = z.1 := by omega
          rw [this, Nat.mod_eq_of_lt hz]
      right_inv := fun z => by
        apply Fin.ext; dsimp only
        have hz := z.2
        by_cases h : j ≤ z.1
        · have heq : z.1 + 2 * n - j = (z.1 - j) + 2 * n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : z.1 - j < 2 * n)]
          have : z.1 - j + j = z.1 := by omega
          rw [this, Nat.mod_eq_of_lt hz]
        · rw [Nat.mod_eq_of_lt (by omega : z.1 + 2 * n - j < 2 * n)]
          have heq : z.1 + 2 * n - j + j = z.1 + 2 * n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hz] }
  constructor
  · -- Part A: Positive shift Upos
    have hsplit : ∑ z : Fin (2 * n), ∑ c : Fin q, T z c * (Upos z c - m z c) =
        (∑ z : Fin (2 * n), ∑ c : Fin q, T z c * Upos z c) -
        (∑ z : Fin (2 * n), ∑ c : Fin q, T z c * m z c) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    have hreindex : ∑ z : Fin (2 * n), ∑ c : Fin q, T z c * Upos z c =
        ∑ z : Fin (2 * n), ∑ c : Fin q, T (σp z) c * Upos (σp z) c :=
      (Fintype.sum_equiv σp _ _ (fun _ => rfl)).symm
    rw [hreindex, ← Finset.sum_sub_distrib]
    have hterm : ∀ z : Fin (2 * n),
        (∑ c : Fin q, T (σp z) c * Upos (σp z) c) - (∑ c : Fin q, T z c * m z c) =
        if n - j ≤ z.1 ∧ z.1 < n then (q : ℝ) * m z ⟨0, hq⟩ - 1 else 0 := by
      intro z
      have hz := z.2
      by_cases hwrap : z.1 + j < 2 * n
      · have hσval : (σp z).1 = z.1 + j := Nat.mod_eq_of_lt hwrap
        have hUeq : Upos (σp z) = m z := by
          unfold Upos
          have hge : j ≤ (σp z).1 := by omega
          simp only [hge, ↓reduceDIte]
          have hidx : (⟨(σp z).1 - j, by omega⟩ : Fin (2 * n)) = z := by
            apply Fin.ext; dsimp only; omega
          rw [hidx]
        rw [hUeq]
        by_cases hmid : n - j ≤ z.1 ∧ z.1 < n
        · simp only [hmid, and_self, ↓reduceIte]
          have hTz : T z = cyclicPermVec q hq (twistWeight q) := by
            unfold T; simp only [hmid.2, ↓reduceIte]
          have hTσ : T (σp z) = twistWeight q := by
            unfold T; have : ¬ (σp z).1 < n := by omega
            simp only [this, ↓reduceIte]
          rw [hTz, hTσ, ← Finset.sum_sub_distrib]
          have hsub : ∀ c : Fin q,
              twistWeight q c * m z c - cyclicPermVec q hq (twistWeight q) c * m z c =
              (twistWeight q c - cyclicPermVec q hq (twistWeight q) c) * m z c := fun c => by ring
          simp_rw [hsub]
          exact twist_contrast_inner q hq (m z) (hm z)
        · simp only [hmid, ↓reduceIte]
          have hTeq : T (σp z) = T z := by
            unfold T
            by_cases hlt : z.1 < n
            · have hlt' : (σp z).1 < n := by omega
              simp only [hlt, hlt', ↓reduceIte]
            · have hlt' : ¬ (σp z).1 < n := by omega
              simp only [hlt, hlt', ↓reduceIte]
          rw [hTeq, sub_self]
      · have hnotmid : ¬ (n - j ≤ z.1 ∧ z.1 < n) := by omega
        simp only [hnotmid, ↓reduceIte]
        have hσval : (σp z).1 = z.1 + j - 2 * n := by
          change (z.1 + j) % (2 * n) = z.1 + j - 2 * n
          have heq : z.1 + j = (z.1 + j - 2 * n) + 2 * n := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : z.1 + j - 2 * n < 2 * n)]
        have hUeq : Upos (σp z) = cyclicPermVec q hq (m z) := by
          unfold Upos
          have hltj : ¬ j ≤ (σp z).1 := by omega
          simp only [hltj, ↓reduceDIte]
          have hidx : (⟨(σp z).1 + 2 * n - j, by omega⟩ : Fin (2 * n)) = z := by
            apply Fin.ext; dsimp only; omega
          rw [hidx]
        have hTz : T z = twistWeight q := by
          unfold T; have : ¬ z.1 < n := by omega
          simp only [this, ↓reduceIte]
        have hTσ : T (σp z) = cyclicPermVec q hq (twistWeight q) := by
          unfold T; have : (σp z).1 < n := by omega
          simp only [this, ↓reduceIte]
        rw [hUeq, hTz, hTσ, cyclicPermVec_inner q hq (twistWeight q) (m z), sub_self]
    simp_rw [hterm, Finset.sum_filter]
  · -- Part B: Negative shift Uneg (reindex by σp.symm)
    have hsplit : ∑ z : Fin (2 * n), ∑ c : Fin q, T z c * (Uneg z c - m z c) =
        (∑ z : Fin (2 * n), ∑ c : Fin q, T z c * Uneg z c) -
        (∑ z : Fin (2 * n), ∑ c : Fin q, T z c * m z c) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit]
    have hreindex : ∑ z : Fin (2 * n), ∑ c : Fin q, T z c * Uneg z c =
        ∑ z : Fin (2 * n), ∑ c : Fin q, T (σp.symm z) c * Uneg (σp.symm z) c :=
      (Fintype.sum_equiv σp.symm _ _ (fun _ => rfl)).symm
    rw [hreindex, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have hterm : ∀ z : Fin (2 * n),
        (∑ c : Fin q, T (σp.symm z) c * Uneg (σp.symm z) c) - (∑ c : Fin q, T z c * m z c) =
        if n ≤ z.1 ∧ z.1 < n + j then -((q : ℝ) * m z ⟨0, hq⟩ - 1) else 0 := by
      intro z
      have hz := z.2
      by_cases hge : j ≤ z.1
      · have hσval : (σp.symm z).1 = z.1 - j := by
          change (z.1 + 2 * n - j) % (2 * n) = z.1 - j
          have heq : z.1 + 2 * n - j = (z.1 - j) + 2 * n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : z.1 - j < 2 * n)]
        have hUeq : Uneg (σp.symm z) = m z := by
          unfold Uneg
          have hlt : (σp.symm z).1 + j < 2 * n := by omega
          simp only [hlt, ↓reduceDIte]
          have hidx : (⟨(σp.symm z).1 + j, hlt⟩ : Fin (2 * n)) = z := by
            apply Fin.ext; dsimp only; omega
          rw [hidx]
        rw [hUeq]
        by_cases hmid : n ≤ z.1 ∧ z.1 < n + j
        · simp only [hmid, and_self, ↓reduceIte]
          have hTz : T z = twistWeight q := by
            unfold T; have : ¬ z.1 < n := by omega
            simp only [this, ↓reduceIte]
          have hTσ : T (σp.symm z) = cyclicPermVec q hq (twistWeight q) := by
            unfold T; have : (σp.symm z).1 < n := by omega
            simp only [this, ↓reduceIte]
          rw [hTz, hTσ, ← Finset.sum_sub_distrib]
          have hsub : ∑ c : Fin q,
              (cyclicPermVec q hq (twistWeight q) c * m z c - twistWeight q c * m z c) =
              -(∑ c : Fin q, (twistWeight q c - cyclicPermVec q hq (twistWeight q) c) * m z c) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => by ring
          rw [hsub, twist_contrast_inner q hq (m z) (hm z)]
        · simp only [hmid, ↓reduceIte]
          have hTeq : T (σp.symm z) = T z := by
            unfold T
            by_cases hlt : z.1 < n
            · have hlt' : (σp.symm z).1 < n := by omega
              simp only [hlt, hlt', ↓reduceIte]
            · have hlt' : ¬ (σp.symm z).1 < n := by omega
              simp only [hlt, hlt', ↓reduceIte]
          rw [hTeq, sub_self]
      · have hnotmid : ¬ (n ≤ z.1 ∧ z.1 < n + j) := by omega
        simp only [hnotmid, ↓reduceIte]
        have hσval : (σp.symm z).1 = z.1 + 2 * n - j := by
          change (z.1 + 2 * n - j) % (2 * n) = z.1 + 2 * n - j
          exact Nat.mod_eq_of_lt (by omega)
        have hUeq : Uneg (σp.symm z) = fun c => m z (cyclicShift q hq c) := by
          unfold Uneg
          have hnotlt : ¬ (σp.symm z).1 + j < 2 * n := by omega
          simp only [hnotlt, ↓reduceDIte]
          funext c
          have hidx : (⟨(σp.symm z).1 + j - 2 * n, by omega⟩ : Fin (2 * n)) = z := by
            apply Fin.ext; dsimp only; omega
          rw [hidx]
        have hTz : T z = cyclicPermVec q hq (twistWeight q) := by
          unfold T; have : z.1 < n := by omega
          simp only [this, ↓reduceIte]
        have hTσ : T (σp.symm z) = twistWeight q := by
          unfold T; have : ¬ (σp.symm z).1 < n := by omega
          simp only [this, ↓reduceIte]
        rw [hUeq, hTz, hTσ]
        have hseam : ∑ c : Fin q, twistWeight q c * m z (cyclicShift q hq c) =
            ∑ c : Fin q, cyclicPermVec q hq (twistWeight q) c * m z c := by
          let e : Fin q ≃ Fin q :=
            ⟨cyclicShift q hq, cyclicShiftInv q hq, cyclicShift_inv_left q hq, cyclicShift_inv_right q hq⟩
          refine Fintype.sum_equiv e _ _ (fun c => ?_)
          unfold cyclicPermVec
          change twistWeight q c * m z (cyclicShift q hq c) =
            twistWeight q (cyclicShiftInv q hq (cyclicShift q hq c)) * m z (cyclicShift q hq c)
          rw [cyclicShift_inv_left q hq c]
        rw [hseam, sub_self]
    simp_rw [hterm, Finset.sum_filter]

end Section11CyclicTwist

end SlabPercolation
