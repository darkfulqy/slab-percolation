/-
  SlabPercolation/Section10_EntropyAndEnds.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of Section 10 (`ends.tex`
  Lemma 10.1 `lem:entropy2` and Proposition 10.2 `prop:ends`):

  1. `FinDist.coordMarg` & `FinDist.prodDist`:
     Coordinate marginals and product Bernoulli distributions on `E → Bool`.
  2. `klDiv_product_subadditivity`:
     **Exact Subadditivity of Relative Entropy against a Product Measure**:
     `∑ e : E, klDiv (Q.coordMarg e).p (r e).p ≤ klDiv Q.p (FinDist.prodDist r).p`,
     proved via the exact identity
     `klDiv Q P - ∑ e, klDiv Q_e P_e = klDiv Q (⊗_e Q_e) ≥ 0`.
  3. `klDiv_le_log_of_density_le` & `klDiv_recolouring_surface_bound`:
     **Surface-Order Entropy Upper Bound (`ends.tex` `\eqref{eq:surface-ent}`)**:
     if `Q.p x ≤ C * P.p x` for all `x` (`C > 0`), then `AbsCont Q P` and
     `klDiv Q.p P.p ≤ Real.log C`; hence for `C = exp(b * |∂_E W|) * q^{|∂ W|}`,
     `klDiv Q.p P.p ≤ b * |∂_E W| + |∂ W| * log q`.
  4. `concrete_lemma_10_1_product_cond_l2` & `concrete_lemma_10_1_edwards_sokal_l2`:
     **Exact Lemma 10.1 (`ends.tex` lines 52–60)**:
     For `Q P : FinDist (S × (E → Bool))` where `P(· | s)` is a product law `⊗_e r(s, e)`,
     `2 * ∑ e, (Q(ω_e = 1) - E_{Q_S}[r(s, e)(true)])^2 ≤ klDiv Q.p P.p`,
     and under the Edwards–Sokal recolouring identity `Q(ω_e = 1) = p * (Q(agree_e) - a_e)`:
     `2 * p^2 * ∑ e, a_e^2 ≤ klDiv Q.p P.p`.
  5. `lemma_10_1_box_l2_bound`:
     Combining (3) and (4) yields `∑ e, a_e^2 ≤ (b * |∂_E W| + |∂ W| * log q) / (2 * p^2)`.
  6. `lemma_10_1_insertion_tolerance_lb`:
     **Exact `ends.tex` lines 72–83 Single-Edge Insertion Tolerance**:
     from `x ≥ (v / q) * (y - a_e)` with `v = p / (1 - p)`, deduces
     `x ≥ (p / (p + q * (1 - p))) * (x + y - a_e)`.
  7. `colour_interval_sep`:
     **Exact `ends.tex` lines 8–12 & Proposition 10.2**:
     for distinct colours `a ≠ b`, any `u ∈ ℐ_a` and `v ∈ ℐ_b` satisfy `u a - v a ≥ θ_f`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import SlabPercolation.Section3_11_EntropyAndTwist

open scoped BigOperators
open Finset Real

namespace SlabPercolation

section Section10EntropyAndEnds

/-- Single-coordinate marginal of a finite distribution on `E → Bool`. -/
def FinDist.coordMarg {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (e : E) : FinDist Bool where
  p := fun b => ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ω e = b), μ.p ω
  nonneg := fun b => Finset.sum_nonneg fun ω _ => μ.nonneg ω
  sum_eq_one := by
    rw [Fintype.sum_bool]
    have hpart :
        (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ω e = true), μ.p ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ω e = false), μ.p ω) =
        ∑ ω : E → Bool, μ.p ω := by
      have hsub : Finset.univ.filter (fun ω : E → Bool => ω e = false) =
          Finset.univ.filter (fun ω : E → Bool => ¬ (ω e = true)) := by
        ext ω; simp
      rw [hsub, Finset.sum_filter_add_sum_filter_not]
    rw [hpart, μ.sum_eq_one]

/-- Product distribution `⊗_{e : E} r e` on `E → Bool`. -/
def FinDist.prodDist {E : Type*} [Fintype E] [DecidableEq E]
    (r : E → FinDist Bool) : FinDist (E → Bool) where
  p := fun ω => ∏ e : E, (r e).p (ω e)
  nonneg := fun ω => Finset.prod_nonneg fun e _ => (r e).nonneg (ω e)
  sum_eq_one := by
    have h := (Fintype.prod_sum (fun (e : E) (b : Bool) => (r e).p b)).symm
    rw [h]
    exact Finset.prod_eq_one fun e _ => (r e).sum_eq_one

lemma coordMarg_ge_point {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (e : E) (ω : E → Bool) :
    μ.p ω ≤ (μ.coordMarg e).p (ω e) :=
  Finset.single_le_sum (fun ω' _ => μ.nonneg ω')
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)

lemma absCont_self_prodMarg {E : Type*} [Fintype E] [DecidableEq E]
    (Q : FinDist (E → Bool)) :
    AbsCont Q (FinDist.prodDist (fun e => Q.coordMarg e)) := by
  intro ω hQ
  change 0 < ∏ e : E, (Q.coordMarg e).p (ω e)
  apply Finset.prod_pos
  intro e _
  have hQpos : 0 < Q.p ω := lt_of_le_of_ne (Q.nonneg ω) (Ne.symm hQ)
  exact lt_of_lt_of_le hQpos (coordMarg_ge_point Q e ω)

/-- **Subadditivity of Relative Entropy against a Product Measure**:
    For any `Q : FinDist (E → Bool)` and `r : E → FinDist Bool` with
    `AbsCont Q (FinDist.prodDist r)`,
    `∑ e : E, klDiv (Q.coordMarg e).p (r e).p ≤ klDiv Q.p (FinDist.prodDist r).p`. -/
theorem klDiv_product_subadditivity {E : Type*} [Fintype E] [DecidableEq E]
    (Q : FinDist (E → Bool)) (r : E → FinDist Bool)
    (hac : AbsCont Q (FinDist.prodDist r)) :
    ∑ e : E, klDiv (Q.coordMarg e).p (r e).p ≤ klDiv Q.p (FinDist.prodDist r).p := by
  let Qprod := FinDist.prodDist (fun e => Q.coordMarg e)
  have hQprod_ac : AbsCont Q Qprod := absCont_self_prodMarg Q
  have hnn : 0 ≤ klDiv Q.p Qprod.p := klDiv_nonneg Q Qprod hQprod_ac
  -- Helper: for each e : E, rewrite klDiv (Q.coordMarg e).p (r e).p as a sum over ω : E → Bool
  have hcoord : ∀ e : E,
      klDiv (Q.coordMarg e).p (r e).p =
      ∑ ω : E → Bool, if Q.p ω = 0 then 0
        else Q.p ω * Real.log ((Q.coordMarg e).p (ω e) / (r e).p (ω e)) := by
    intro e
    unfold klDiv
    rw [Fintype.sum_bool]
    have hsplit : ∀ b : Bool,
        (if (Q.coordMarg e).p b = 0 then 0
         else (Q.coordMarg e).p b * Real.log ((Q.coordMarg e).p b / (r e).p b)) =
        ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ω e = b),
          (if Q.p ω = 0 then 0 else Q.p ω * Real.log ((Q.coordMarg e).p (ω e) / (r e).p (ω e))) := by
      intro b
      by_cases hb : (Q.coordMarg e).p b = 0
      · simp only [hb, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun ω hω => ?_
        have hωe : ω e = b := (Finset.mem_filter.mp hω).2
        have hle : Q.p ω ≤ (Q.coordMarg e).p b := by
          rw [← hωe]; exact coordMarg_ge_point Q e ω
        have hQ0 : Q.p ω = 0 := le_antisymm (by linarith) (Q.nonneg ω)
        simp [hQ0]
      · simp only [hb, ↓reduceIte]
        have hsum_eq : (Q.coordMarg e).p b =
            ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => ω e = b), Q.p ω := rfl
        nth_rw 1 [hsum_eq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωe : ω e = b := (Finset.mem_filter.mp hω).2
        by_cases hQ0 : Q.p ω = 0
        · simp [hQ0]
        · simp [hQ0, hωe]
    rw [hsplit true, hsplit false]
    have hsub : Finset.univ.filter (fun ω : E → Bool => ω e = false) =
        Finset.univ.filter (fun ω : E → Bool => ¬ (ω e = true)) := by
      ext ω; simp
    rw [hsub, Finset.sum_filter_add_sum_filter_not]
  -- Exact identity: klDiv Q P - ∑ e, klDiv Q_e P_e = klDiv Q Qprod
  have hident : klDiv Q.p (FinDist.prodDist r).p - ∑ e : E, klDiv (Q.coordMarg e).p (r e).p =
      klDiv Q.p Qprod.p := by
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    unfold klDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hQ0 : Q.p ω = 0
    · simp [hQ0]
    · simp only [hQ0, ↓reduceIte]
      have hQpos : 0 < Q.p ω := lt_of_le_of_ne (Q.nonneg ω) (Ne.symm hQ0)
      have hPpos : 0 < (FinDist.prodDist r).p ω := hac ω hQ0
      have hQppos : 0 < Qprod.p ω := hQprod_ac ω hQ0
      have hre_pos : ∀ e : E, 0 < (r e).p (ω e) := by
        intro e
        by_contra hle
        push Not at hle
        have h0 : (r e).p (ω e) = 0 := le_antisymm hle ((r e).nonneg (ω e))
        have hprod0 : (FinDist.prodDist r).p ω = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e) h0
        linarith
      have hQe_pos : ∀ e : E, 0 < (Q.coordMarg e).p (ω e) := fun e =>
        lt_of_lt_of_le hQpos (coordMarg_ge_point Q e ω)
      rw [← Finset.mul_sum]
      have hlog_sum :
          ∑ e : E, Real.log ((Q.coordMarg e).p (ω e) / (r e).p (ω e)) =
          Real.log (Qprod.p ω / (FinDist.prodDist r).p ω) := by
        rw [← Real.log_prod (fun e _ => (div_pos (hQe_pos e) (hre_pos e)).ne')]
        congr 1
        simp [Qprod, FinDist.prodDist, Finset.prod_div_distrib]
      rw [hlog_sum, ← mul_sub]
      congr 1
      rw [Real.log_div hQpos.ne' hPpos.ne', Real.log_div hQppos.ne' hPpos.ne',
          Real.log_div hQpos.ne' hQppos.ne']
      ring
  linarith

/-- **Density-Ratio Relative Entropy Upper Bound (`ends.tex` `\eqref{eq:surface-ent}`)**:
    If `Q, P : FinDist α` and `C > 0` satisfy `Q.p x ≤ C * P.p x` for all `x`, then
    `AbsCont Q P` and `klDiv Q.p P.p ≤ Real.log C`. -/
theorem absCont_of_density_le {α : Type*} [Fintype α]
    (Q P : FinDist α) {C : ℝ} (_hC : 0 < C) (hdens : ∀ x : α, Q.p x ≤ C * P.p x) :
    AbsCont Q P := by
  intro x hQ
  have hQpos : 0 < Q.p x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hQ)
  have hle := hdens x
  by_contra hP
  push Not at hP
  have hP0 : P.p x = 0 := le_antisymm hP (P.nonneg x)
  rw [hP0, mul_zero] at hle
  linarith

theorem klDiv_le_log_of_density_le {α : Type*} [Fintype α]
    (Q P : FinDist α) {C : ℝ} (hC : 0 < C) (hdens : ∀ x : α, Q.p x ≤ C * P.p x) :
    klDiv Q.p P.p ≤ Real.log C := by
  have hac := absCont_of_density_le Q P hC hdens
  calc
    klDiv Q.p P.p
      ≤ ∑ x : α, Q.p x * Real.log C := by
        unfold klDiv
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hQ0 : Q.p x = 0
        · simp [hQ0]
        · simp only [hQ0, ↓reduceIte]
          have hQpos : 0 < Q.p x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hQ0)
          have hPpos : 0 < P.p x := hac x hQ0
          have hrat : Q.p x / P.p x ≤ C := (div_le_iff₀ hPpos).mpr (by linarith [hdens x])
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos hQpos hPpos) hrat) hQpos.le
    _ = Real.log C := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]

/-- **Surface-Order Entropy Bound (`ends.tex` `\eqref{eq:surface-ent}`)**:
    If `Q.p x ≤ exp (b * bdryE) * (q : ℝ) ^ bdryV * P.p x` for all `x` (`q ≥ 1`), then
    `klDiv Q.p P.p ≤ b * bdryE + (bdryV : ℝ) * Real.log q`. -/
theorem klDiv_recolouring_surface_bound {α : Type*} [Fintype α]
    (Q P : FinDist α) {b bdryE : ℝ} {q bdryV : ℕ} (hq : 1 ≤ q)
    (hdens : ∀ x : α, Q.p x ≤ Real.exp (b * bdryE) * (q : ℝ) ^ bdryV * P.p x) :
    klDiv Q.p P.p ≤ b * bdryE + (bdryV : ℝ) * Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hCpos : 0 < Real.exp (b * bdryE) * (q : ℝ) ^ bdryV :=
    mul_pos (Real.exp_pos _) (pow_pos hqpos _)
  have hle := klDiv_le_log_of_density_le Q P hCpos hdens
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hqpos _).ne',
      Real.log_exp, Real.log_pow] at hle
  exact hle

/-- **Concrete Lemma 10.1 (`ends.tex` lines 52–58) General Product-Conditional Lower Bound**:
    Let `Q, P : FinDist (S × (E → Bool))` with `AbsCont Q P`. Suppose that for every
    spin configuration `s : S` with `P.fst.p s ≠ 0`, the `P`-conditional bond law
    `P.cond s _` equals the product distribution `FinDist.prodDist (r s)`.
    Then:
    `2 * ∑ e : E, (Q(ω_e = true) - E_{Q_S}[(r s e).p true])^2 ≤ klDiv Q.p P.p`. -/
theorem concrete_lemma_10_1_product_cond_l2 {S E : Type*}
    [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (Q P : FinDist (S × (E → Bool))) (hac : AbsCont Q P)
    (r : S → E → FinDist Bool)
    (hPprod : ∀ (s : S) (hsP : P.fst.p s ≠ 0), P.cond s hsP = FinDist.prodDist (r s)) :
    2 * ∑ e : E,
      (Q.expect (fun z => if z.2 e = true then (1 : ℝ) else 0) -
       Q.fst.expect (fun s => (r s e).p true)) ^ 2 ≤ klDiv Q.p P.p := by
  rw [klDiv_chain_rule Q P hac]
  have hfst_nn : 0 ≤ klDiv Q.fst.p P.fst.p := klDiv_nonneg Q.fst P.fst (absCont_fst hac)
  have hsP_of_Q : ∀ s : S, Q.fst.p s ≠ 0 → P.fst.p s ≠ 0 :=
    fun s hsQ => (absCont_fst hac s hsQ).ne'
  -- For each edge e, define Δ_e(s) = Q(ω_e = true | s) - (r s e).p true
  let Δ : E → S → ℝ := fun e s =>
    if hs : Q.fst.p s = 0 then 0
    else (Q.cond s hs).expect (fun ω => if ω e = true then (1 : ℝ) else 0) - (r s e).p true
  -- Step 1: For each s with Q_S(s) ≠ 0, subadditivity + binary Pinsker on each edge e
  have hcond_lb : ∀ s : S,
      (∑ e : E, 2 * (Q.fst.p s * (Δ e s) ^ 2)) ≤
      (if hs : Q.fst.p s = 0 then 0
       else Q.fst.p s * klDiv (Q.cond s hs).p (P.cond s (hsP_of_Q s hs)).p) := by
    intro s
    by_cases hs : Q.fst.p s = 0
    · simp [Δ, hs]
    · simp only [hs, ↓reduceDIte]
      have hac_s : AbsCont (Q.cond s hs) (P.cond s (hsP_of_Q s hs)) := by
        intro ω hω
        dsimp [FinDist.cond] at hω ⊢
        have hQsw : Q.p (s, ω) ≠ 0 := fun h0 => by simp [h0] at hω
        have hPpos : 0 < P.p (s, ω) := hac (s, ω) hQsw
        have hPs_pos : 0 < P.fst.p s := lt_of_le_of_ne (P.fst.nonneg s) (Ne.symm (hsP_of_Q s hs))
        exact div_pos hPpos hPs_pos
      rw [hPprod s (hsP_of_Q s hs)] at hac_s ⊢
      have hsub := klDiv_product_subadditivity (Q.cond s hs) (r s) hac_s
      have hedge : ∀ e : E, 2 * (Δ e s) ^ 2 ≤ klDiv ((Q.cond s hs).coordMarg e).p (r s e).p := by
        intro e
        have hac_e : AbsCont ((Q.cond s hs).coordMarg e) (r s e) := by
          intro b hb
          have hex : ∃ ω : E → Bool, ω e = b ∧ (Q.cond s hs).p ω ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hb
            exact Finset.sum_eq_zero fun ω hω => hall ω (Finset.mem_filter.mp hω).2
          rcases hex with ⟨ω, hωe, hωne⟩
          have hprod_pos : 0 < (FinDist.prodDist (r s)).p ω := hac_s ω hωne
          by_contra hle
          push Not at hle
          have h0 : (r s e).p b = 0 := le_antisymm hle ((r s e).nonneg b)
          have hprod0 : (FinDist.prodDist (r s)).p ω = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
            rw [hωe]; exact h0
          linarith
        have hpin := klDiv_event_pinsker_sq ((Q.cond s hs).coordMarg e) (r s e) hac_e (fun b => b = true)
        have hQe_eq : ((Q.cond s hs).coordMarg e).expect (fun b => if b = true then (1 : ℝ) else 0) =
            (Q.cond s hs).expect (fun ω => if ω e = true then (1 : ℝ) else 0) := by
          unfold FinDist.expect FinDist.coordMarg
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ => by by_cases h : ω e = true <;> simp [h]
        have hre_eq : (r s e).expect (fun b => if b = true then (1 : ℝ) else 0) = (r s e).p true := by
          unfold FinDist.expect
          rw [Fintype.sum_bool]
          simp
        rw [hQe_eq, hre_eq] at hpin
        simpa [Δ, hs] using hpin
      have hsum_e : ∑ e : E, 2 * (Δ e s) ^ 2 ≤ klDiv (Q.cond s hs).p (FinDist.prodDist (r s)).p :=
        le_trans (Finset.sum_le_sum fun e _ => hedge e) hsub
      have hmul := mul_le_mul_of_nonneg_left hsum_e (Q.fst.nonneg s)
      rw [Finset.mul_sum] at hmul
      refine le_trans ?_ hmul
      refine Finset.sum_le_sum fun e _ => le_of_eq (by ring)
  -- Step 2: Sum over s, swap sums, apply Jensen in s for each e
  have hsum_s :
      2 * ∑ e : E, (Q.fst.expect (Δ e)) ^ 2 ≤
      ∑ s : S, (if hs : Q.fst.p s = 0 then 0
        else Q.fst.p s * klDiv (Q.cond s hs).p (P.cond s (hsP_of_Q s hs)).p) := by
    calc
      2 * ∑ e : E, (Q.fst.expect (Δ e)) ^ 2
        = ∑ e : E, 2 * (Q.fst.expect (Δ e)) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ e : E, 2 * Q.fst.expect (fun s => (Δ e s) ^ 2) :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (jensen_sq_finDist Q.fst (Δ e)) (by norm_num)
      _ = ∑ e : E, ∑ s : S, 2 * (Q.fst.p s * (Δ e s) ^ 2) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold FinDist.expect; rw [Finset.mul_sum]
      _ = ∑ s : S, ∑ e : E, 2 * (Q.fst.p s * (Δ e s) ^ 2) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun s _ => hcond_lb s
  -- Step 3: Compute Q.fst.expect (Δ e) = Q(ω_e = true) - Q.fst.expect (fun s => (r s e).p true)
  have hΔ_exp : ∀ e : E,
      Q.fst.expect (Δ e) =
      Q.expect (fun z => if z.2 e = true then (1 : ℝ) else 0) -
      Q.fst.expect (fun s => (r s e).p true) := by
    intro e
    have hlaw : Q.fst.expect (fun s =>
        if hs : Q.fst.p s = 0 then 0
        else (Q.cond s hs).expect (fun ω => if ω e = true then (1 : ℝ) else 0)) =
        Q.expect (fun z => if z.2 e = true then (1 : ℝ) else 0) := by
      unfold FinDist.expect
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : Q.fst.p s = 0
      · simp only [hs, ↓reduceDIte, zero_mul]
        symm
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hQsw : Q.p (s, ω) = 0 := by
          have hle : Q.p (s, ω) ≤ Q.fst.p s :=
            Finset.single_le_sum (f := fun ω' => Q.p (s, ω'))
              (fun ω' _ => Q.nonneg (s, ω')) (Finset.mem_univ ω)
          linarith [Q.nonneg (s, ω)]
        simp [hQsw]
      · simp only [hs, ↓reduceDIte, FinDist.cond]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        field_simp [hs]
    rw [← hlaw]
    change ∑ s : S, Q.fst.p s * Δ e s =
      (∑ s : S, Q.fst.p s * (if hs : Q.fst.p s = 0 then 0
        else (Q.cond s hs).expect (fun ω => if ω e = true then (1 : ℝ) else 0))) -
      (∑ s : S, Q.fst.p s * (r s e).p true)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : Q.fst.p s = 0
    · simp [Δ, hs]
    · simp only [Δ, hs, ↓reduceDIte]
      ring
  simp_rw [hΔ_exp] at hsum_s
  linarith

/-- **Concrete Lemma 10.1 (`ends.tex` lines 57–59) Edwards–Sokal `2 p^2 ∑ a_e^2` Bound**:
    Specializing `concrete_lemma_10_1_product_cond_l2` to Edwards–Sokal conditional bond
    parameters `(r s e).p true = if agree e s then p else 0` and the recolouring identity
    `Q(ω_e = true) = p * (Q(agree e) - a e)` gives:
    `2 * p^2 * ∑ e : E, (a e)^2 ≤ klDiv Q.p P.p`. -/
theorem concrete_lemma_10_1_edwards_sokal_l2 {S E : Type*}
    [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (Q P : FinDist (S × (E → Bool))) (hac : AbsCont Q P)
    (r : S → E → FinDist Bool)
    (hPprod : ∀ (s : S) (hsP : P.fst.p s ≠ 0), P.cond s hsP = FinDist.prodDist (r s))
    (agree : E → S → Prop) [∀ e, DecidablePred (agree e)]
    (p : ℝ) (a : E → ℝ)
    (hr_es : ∀ (s : S) (e : E), (r s e).p true = if agree e s then p else 0)
    (hrecol : ∀ e : E,
      Q.expect (fun z => if z.2 e = true then (1 : ℝ) else 0) =
      p * (Q.fst.expect (fun s => if agree e s then (1 : ℝ) else 0) - a e)) :
    2 * p ^ 2 * ∑ e : E, (a e) ^ 2 ≤ klDiv Q.p P.p := by
  have hmain := concrete_lemma_10_1_product_cond_l2 Q P hac r hPprod
  have heq : ∀ e : E,
      (Q.expect (fun z => if z.2 e = true then (1 : ℝ) else 0) -
       Q.fst.expect (fun s => (r s e).p true)) ^ 2 = p ^ 2 * (a e) ^ 2 := by
    intro e
    have hre_exp : Q.fst.expect (fun s => (r s e).p true) =
        p * Q.fst.expect (fun s => if agree e s then (1 : ℝ) else 0) := by
      unfold FinDist.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only
      rw [hr_es s e]
      by_cases h : agree e s <;> simp [h]; ring
    rw [hrecol e, hre_exp]
    ring
  simp_rw [heq, ← Finset.mul_sum] at hmain
  linarith

/-- **Lemma 10.1 Finite-Box `L^2` Summability Bound (`ends.tex` Lemma 10.1)**:
    Combining `klDiv_recolouring_surface_bound` and `concrete_lemma_10_1_edwards_sokal_l2`
    yields `∑ e : E, (a e)^2 ≤ (b * bdryE + bdryV * log q) / (2 * p^2)`. -/
theorem lemma_10_1_box_l2_bound {S E : Type*}
    [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (Q P : FinDist (S × (E → Bool)))
    (r : S → E → FinDist Bool)
    (hPprod : ∀ (s : S) (hsP : P.fst.p s ≠ 0), P.cond s hsP = FinDist.prodDist (r s))
    (agree : E → S → Prop) [∀ e, DecidablePred (agree e)]
    {p b bdryE : ℝ} {q bdryV : ℕ} (hp : 0 < p) (hq : 1 ≤ q) (a : E → ℝ)
    (hdens : ∀ z : S × (E → Bool),
      Q.p z ≤ Real.exp (b * bdryE) * (q : ℝ) ^ bdryV * P.p z)
    (hr_es : ∀ (s : S) (e : E), (r s e).p true = if agree e s then p else 0)
    (hrecol : ∀ e : E,
      Q.expect (fun z => if z.2 e = true then (1 : ℝ) else 0) =
      p * (Q.fst.expect (fun s => if agree e s then (1 : ℝ) else 0) - a e)) :
    ∑ e : E, (a e) ^ 2 ≤ (b * bdryE + (bdryV : ℝ) * Real.log (q : ℝ)) / (2 * p ^ 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hCpos : 0 < Real.exp (b * bdryE) * (q : ℝ) ^ bdryV :=
    mul_pos (Real.exp_pos _) (pow_pos hqpos _)
  have hac := absCont_of_density_le Q P hCpos hdens
  have hlb := concrete_lemma_10_1_edwards_sokal_l2 Q P hac r hPprod agree p a hr_es hrecol
  have hub := klDiv_recolouring_surface_bound Q P hq hdens
  have hden : 0 < 2 * p ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  linarith

/-- **Lemma 10.1 Single-Edge Insertion Tolerance Lower Bound (`ends.tex` lines 72–83)**:
    From `x = P(F, ω_e = 1)`, `y = P(F, ω_e = 0)`, `v = p / (1 - p)`, and
    `x ≥ (v / q) * (y - a_e)` (with `0 < p < 1`, `0 < q`), we obtain
    `x ≥ (p / (p + q * (1 - p))) * (x + y - a_e)`. -/
theorem lemma_10_1_insertion_tolerance_lb {p q x y a_e : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hrel : ((p / (1 - p)) / q) * (y - a_e) ≤ x) :
    (p / (p + q * (1 - p))) * (x + y - a_e) ≤ x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < p + q * (1 - p) := by nlinarith
  have hq1p : 0 < q * (1 - p) := mul_pos hq h1p
  have h1 : p * (y - a_e) ≤ q * (1 - p) * x := by
    have htmp : (p / (q * (1 - p))) * (y - a_e) ≤ x := by
      convert hrel using 1
      field_simp [h1p.ne', hq.ne']
    rw [div_mul_eq_mul_div, div_le_iff₀ hq1p] at htmp
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

/-- **Section 10 (`ends.tex` lines 8–12 & Proposition 10.2) Colour-Interval Separation**:
    For `q ≥ 2`, `0 < θ_f ≤ θ_w`, distinct colours `a ≠ b : Fin q`, and any
    `u = q⁻¹ 1 + s (e_a - q⁻¹ 1) ∈ ℐ_a`, `v = q⁻¹ 1 + t (e_b - q⁻¹ 1) ∈ ℐ_b`
    with `s, t ∈ [θ_f, θ_w]`, their `a`-coordinates differ by at least `θ_f`:
    `u a - v a ≥ θ_f`. -/
theorem colour_interval_sep {q : ℕ} (hq : 2 ≤ q) {a b : Fin q} (hab : a ≠ b)
    {θf s t : ℝ} (hs : θf ≤ s) (ht : θf ≤ t) :
    let vec (c : Fin q) (r : ℝ) : Fin q → ℝ := fun i =>
      (1 : ℝ) / (q : ℝ) + r * ((if i = c then (1 : ℝ) else 0) - (1 : ℝ) / (q : ℝ))
    θf ≤ vec a s a - vec b t a := by
  intro vec
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  dsimp only [vec]
  simp only [↓reduceIte, hab, ↓reduceIte]
  have hsimp :
      ((1 : ℝ) / (q : ℝ) + s * (1 - (1 : ℝ) / (q : ℝ))) -
      ((1 : ℝ) / (q : ℝ) + t * (0 - (1 : ℝ) / (q : ℝ))) =
      (((q : ℝ) - 1) * s + t) / (q : ℝ) := by
    field_simp [hqpos.ne']
    ring
  rw [hsimp, le_div_iff₀ hqpos]
  nlinarith

end Section10EntropyAndEnds

end SlabPercolation
