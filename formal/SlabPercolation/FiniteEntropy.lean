/-
  SlabPercolation/FiniteEntropy.lean
  =============================================================================
  Zero-axiom, complete finite-space information theory used throughout
  Sections 3, 7, and 10:
    1. Gibbs' inequality: `0 ≤ klDiv Q P`
    2. Donsker–Varadhan variational inequality (Lemma 7.2):
       `E_Q[F] ≤ klDiv Q P + log E_P[exp F]`
    3. Chain rule for relative entropy on product spaces & marginal contraction
       (Lemmas 3.1, 10.1, Corollary 10.2)
    4. Binary Pinsker's inequality: `2 (a - b)² ≤ kl_bin(a || b)`
    5. Pushforward fibre-counting entropy bound (Lemma 10.1 recolouring bound)
-/

import SlabPercolation.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- A finite probability distribution on `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x : α, p x = 1

/-- Expectation under a finite distribution. -/
def FinDist.expect {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, μ.p x * f x

/-- Absolute continuity: `Q ≪ P` on a finite type. -/
def AbsCont {α : Type*} [Fintype α] (Q P : FinDist α) : Prop :=
  ∀ x, Q.p x ≠ 0 → 0 < P.p x

/-- **Gibbs' Inequality**: `0 ≤ klDiv Q.p P.p` whenever `Q ≪ P`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] (Q P : FinDist α) (hac : AbsCont Q P) :
    0 ≤ klDiv Q.p P.p := by
  unfold klDiv
  have hpt : ∀ x : α,
      P.p x - Q.p x ≥ -(if Q.p x = 0 then 0 else Q.p x * Real.log (Q.p x / P.p x)) := by
    intro x
    by_cases hx : Q.p x = 0
    · simp only [hx, ↓reduceIte, neg_zero, sub_zero, ge_iff_le]
      exact P.nonneg x
    · simp only [hx, ↓reduceIte, ge_iff_le]
      have hQpos : 0 < Q.p x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx)
      have hPpos : 0 < P.p x := hac x hx
      have hlog : Real.log (P.p x / Q.p x) ≤ P.p x / Q.p x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hPpos hQpos)
      have hinv : Real.log (P.p x / Q.p x) = -Real.log (Q.p x / P.p x) := by
        rw [Real.log_div hPpos.ne' hQpos.ne', Real.log_div hQpos.ne' hPpos.ne']
        ring
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hQpos.le
      have hsimp : Q.p x * (P.p x / Q.p x - 1) = P.p x - Q.p x := by
        field_simp [hQpos.ne']
      linarith
  have hsum : ∑ x : α, -(if Q.p x = 0 then 0 else Q.p x * Real.log (Q.p x / P.p x)) ≤
      ∑ x : α, (P.p x - Q.p x) :=
    Finset.sum_le_sum (fun x _ => hpt x)
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self] at hsum
  linarith

/-- **Donsker–Varadhan Variational Inequality** (used in Lemma 7.2):
    for any `F : α → ℝ` and `Q ≪ P`,
    `E_Q[F] ≤ klDiv Q P + log E_P[exp F]`. -/
theorem donsker_varadhan {α : Type*} [Fintype α] [Nonempty α]
    (Q P : FinDist α) (hac : AbsCont Q P) (F : α → ℝ) :
    Q.expect F ≤ klDiv Q.p P.p + Real.log (P.expect (fun x => Real.exp (F x))) := by
  let Z : ℝ := P.expect (fun x => Real.exp (F x))
  have hZpos : 0 < Z := by
    unfold Z FinDist.expect
    have hex : ∃ x₀ : α, 0 < P.p x₀ := by
      by_contra hall
      push_neg at hall
      have hzero : ∑ x : α, P.p x = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        exact le_antisymm (hall x) (P.nonneg x)
      linarith [P.sum_eq_one]
    rcases hex with ⟨x₀, hx₀⟩
    have hle := Finset.single_le_sum
      (f := fun x : α => P.p x * Real.exp (F x))
      (fun x _ => mul_nonneg (P.nonneg x) (Real.exp_pos _).le)
      (Finset.mem_univ x₀)
    exact lt_of_lt_of_le (mul_pos hx₀ (Real.exp_pos _)) hle
  let PF : FinDist α := {
    p := fun x => P.p x * Real.exp (F x) / Z
    nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg x) (Real.exp_pos _).le) hZpos.le
    sum_eq_one := by
      rw [← Finset.sum_div]
      exact div_self hZpos.ne'
  }
  have hacPF : AbsCont Q PF := by
    intro x hx
    exact div_pos (mul_pos (hac x hx) (Real.exp_pos _)) hZpos
  have hgibbs := klDiv_nonneg Q PF hacPF
  have hexpand : klDiv Q.p PF.p = klDiv Q.p P.p - Q.expect F + Real.log Z := by
    unfold klDiv FinDist.expect
    have hpt : ∀ x : α,
        (if Q.p x = 0 then 0 else Q.p x * Real.log (Q.p x / PF.p x)) =
        (if Q.p x = 0 then 0 else Q.p x * Real.log (Q.p x / P.p x)) -
        Q.p x * F x + Q.p x * Real.log Z := by
      intro x
      by_cases hx : Q.p x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hQpos : 0 < Q.p x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx)
        have hPpos : 0 < P.p x := hac x hx
        have hPF_eq : Q.p x / PF.p x = (Q.p x / P.p x) * Z / Real.exp (F x) := by
          dsimp [PF]
          field_simp [hPpos.ne', hZpos.ne', (Real.exp_pos (F x)).ne']
        rw [hPF_eq, Real.log_div (mul_pos (div_pos hQpos hPpos) hZpos).ne' (Real.exp_pos _).ne',
            Real.log_mul (div_pos hQpos hPpos).ne' hZpos.ne', Real.log_exp]
        ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_eq_one,
             one_mul]
  linarith

/-- First-coordinate marginal of a joint distribution on `α × β`. -/
def FinDist.fst {α β : Type*} [Fintype α] [Fintype β] (μ : FinDist (α × β)) : FinDist α where
  p := fun x => ∑ y : β, μ.p (x, y)
  nonneg := fun x => Finset.sum_nonneg (fun y _ => μ.nonneg (x, y))
  sum_eq_one := by
    rw [← Fintype.sum_prod_type']
    exact μ.sum_eq_one

/-- Conditional distribution on `β` given `x : α` when `μ.fst.p x ≠ 0`. -/
noncomputable def FinDist.cond {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist (α × β)) (x : α) (hx : μ.fst.p x ≠ 0) : FinDist β where
  p := fun y => μ.p (x, y) / μ.fst.p x
  nonneg := fun y => div_nonneg (μ.nonneg (x, y)) (μ.fst.nonneg x)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self hx

/-- **Chain Rule for Relative Entropy** on a finite product space `α × β`:
    `D(Q || P) = D(Q_X || P_X) + ∑_{x : Q_X(x) ≠ 0} Q_X(x) · D(Q_{Y|x} || P_{Y|x})`. -/
theorem klDiv_chain_rule {α β : Type*} [Fintype α] [Fintype β]
    (Q P : FinDist (α × β)) (hac : AbsCont Q P) :
    klDiv Q.p P.p =
      klDiv Q.fst.p P.fst.p +
      ∑ x : α, (if hx : Q.fst.p x = 0 then 0
                else Q.fst.p x * klDiv (Q.cond x hx).p (P.cond x (by
                  -- Since Q_X(x) > 0, some y has Q(x,y) > 0, hence P(x,y) > 0, hence P_X(x) > 0.
                  intro hPx
                  apply hx
                  apply Finset.sum_eq_zero
                  intro y _
                  by_contra hQxy
                  have hPxy : 0 < P.p (x, y) := hac (x, y) hQxy
                  have hle : P.p (x, y) ≤ P.fst.p x :=
                    Finset.single_le_sum (f := fun y' => P.p (x, y'))
                      (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y)
                  linarith)).p) := by
  have hac_fst : AbsCont Q.fst P.fst := by
    intro x hx
    have hex : ∃ y : β, Q.p (x, y) ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hx
      exact Finset.sum_eq_zero (fun y _ => hall y)
    rcases hex with ⟨y, hy⟩
    have hPxy : 0 < P.p (x, y) := hac (x, y) hy
    have hle : P.p (x, y) ≤ P.fst.p x :=
      Finset.single_le_sum (f := fun y' => P.p (x, y'))
        (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y)
    linarith
  unfold klDiv
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Q.fst.p x = 0
  · simp only [hx, ↓reduceIte, ↓reduceDIte, add_zero]
    apply Finset.sum_eq_zero
    intro y _
    have hQxy : Q.p (x, y) = 0 := by
      have hle : Q.p (x, y) ≤ Q.fst.p x :=
        Finset.single_le_sum (f := fun y' => Q.p (x, y'))
          (fun y' _ => Q.nonneg (x, y')) (Finset.mem_univ y)
      linarith [Q.nonneg (x, y)]
    simp [hQxy]
  · simp only [hx, ↓reduceIte, ↓reduceDIte]
    have hQx_pos : 0 < Q.fst.p x := lt_of_le_of_ne (Q.fst.nonneg x) (Ne.symm hx)
    have hPx_pos : 0 < P.fst.p x := hac_fst x hx
    rw [Finset.mul_sum]
    have hsum_id : Q.fst.p x * Real.log (Q.fst.p x / P.fst.p x) =
        ∑ y : β, (if Q.p (x, y) = 0 then 0 else Q.p (x, y) * Real.log (Q.fst.p x / P.fst.p x)) := by
      have hpt : ∀ y : β,
          (if Q.p (x, y) = 0 then 0 else Q.p (x, y) * Real.log (Q.fst.p x / P.fst.p x)) =
          Q.p (x, y) * Real.log (Q.fst.p x / P.fst.p x) := by
        intro y
        by_cases hy : Q.p (x, y) = 0 <;> simp [hy]
      simp_rw [hpt, ← Finset.sum_mul]
      rfl
    rw [hsum_id, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : Q.p (x, y) = 0
    · simp [FinDist.cond, hy]
    · have hQxy_pos : 0 < Q.p (x, y) := lt_of_le_of_ne (Q.nonneg (x, y)) (Ne.symm hy)
      have hPxy_pos : 0 < P.p (x, y) := hac (x, y) hy
      have hcond_ne : (Q.cond x hx).p y ≠ 0 := by
        dsimp [FinDist.cond]
        exact div_ne_zero hy hx
      simp only [hy, hcond_ne, ↓reduceIte]
      dsimp [FinDist.cond]
      have hratio : Q.p (x, y) / P.p (x, y) =
          (Q.fst.p x / P.fst.p x) * ((Q.p (x, y) / Q.fst.p x) / (P.p (x, y) / P.fst.p x)) := by
        field_simp [hQx_pos.ne', hPx_pos.ne', hPxy_pos.ne']
      rw [hratio, Real.log_mul (div_pos hQx_pos hPx_pos).ne'
            (div_pos (div_pos hQxy_pos hQx_pos) (div_pos hPxy_pos hPx_pos)).ne']
      field_simp [hQx_pos.ne']

/-- **Marginal Contraction (Data Processing Inequality for projections)**:
    `D(Q_X || P_X) ≤ D(Q || P)`. -/
theorem klDiv_marginal_le {α β : Type*} [Fintype α] [Fintype β]
    (Q P : FinDist (α × β)) (hac : AbsCont Q P) :
    klDiv Q.fst.p P.fst.p ≤ klDiv Q.p P.p := by
  rw [klDiv_chain_rule Q P hac]
  suffices h : 0 ≤ ∑ x : α, (if hx : Q.fst.p x = 0 then 0
      else Q.fst.p x * klDiv (Q.cond x hx).p (P.cond x (by
        intro hPx; apply hx; apply Finset.sum_eq_zero; intro y _
        by_contra hQxy
        have hPxy := hac (x, y) hQxy
        have hle : P.p (x, y) ≤ P.fst.p x := Finset.single_le_sum (f := fun y' => P.p (x, y'))
          (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y)
        linarith)).p) by linarith
  apply Finset.sum_nonneg
  intro x _
  by_cases hx : Q.fst.p x = 0
  · simp [hx]
  · simp only [hx, ↓reduceDIte]
    apply mul_nonneg (Q.fst.nonneg x)
    apply klDiv_nonneg
    intro y hy
    dsimp [FinDist.cond] at hy ⊢
    have hQxy : Q.p (x, y) ≠ 0 := fun h => hy (by simp [h])
    have hPxy : 0 < P.p (x, y) := hac (x, y) hQxy
    have hPx : 0 < P.fst.p x := lt_of_lt_of_le hPxy
      (Finset.single_le_sum (f := fun y' => P.p (x, y'))
        (fun y' _ => P.nonneg (x, y')) (Finset.mem_univ y))
    exact div_pos hPxy hPx

/-- Binary relative entropy `kl_bin(a || b)`. -/
noncomputable def klBin (a b : ℝ) : ℝ :=
  (if a = 0 then 0 else a * Real.log (a / b)) +
  (if a = 1 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b)))

/-- **Binary Pinsker's Inequality** (core of Lemma 3.1, Lemma 10.1, Corollary 10.2):
    for all `a ∈ [0, 1]` and `b ∈ (0, 1)`, `2 (a - b)² ≤ klBin a b`. -/
theorem binary_pinsker (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ klBin a b := by
  let g : ℝ → ℝ := fun t => Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (1 / t + 1 / (1 - t) - 4) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have h1 : HasDerivAt (fun s => Real.log (s / b)) (1 / t) t := by
      have hdiv : HasDerivAt (fun s => s / b) (1 / b) t := (hasDerivAt_id t).div_const b
      have hcomp := hdiv.log (div_pos ht.1 hb0).ne'
      convert hcomp using 1
      field_simp [ht0, hb0.ne']
    have h2 : HasDerivAt (fun s => Real.log ((1 - s) / (1 - b))) (-(1 / (1 - t))) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        have h : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        simpa using h
      have hdiv : HasDerivAt (fun s => (1 - s) / (1 - b)) (-1 / (1 - b)) t :=
        hsub.div_const (1 - b)
      have hcomp := hdiv.log (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hb1)).ne'
      convert hcomp using 1
      field_simp [ht1, (sub_pos.mpr hb1).ne']
    have h3 : HasDerivAt (fun s => 4 * (s - b)) 4 t := by
      simpa using ((hasDerivAt_id t).sub_const b).const_mul (4 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    ring
  have hg_deriv_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 / t + 1 / (1 - t) - 4 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hident : 1 / t + 1 / (1 - t) - 4 = (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
      field_simp [ht0.ne', ht1.ne']
      ring
    rw [hident]
    exact div_nonneg (sq_nonneg _) (mul_pos ht0 ht1).le
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using ht
        rw [(hg_deriv t ht').deriv]
        exact hg_deriv_nonneg t ht')
  have hgb : g b = 0 := by
    dsimp [g]
    rw [div_self hb0.ne', div_self (sub_pos.mpr hb1).ne', Real.log_one, sub_self]
    ring
  let f : ℝ → ℝ := fun t => klBin t b - 2 * (t - b) ^ 2
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have heq : f =ᶠ[nhds t] fun s =>
        s * Real.log (s / b) + (1 - s) * Real.log ((1 - s) / (1 - b)) - 2 * (s - b) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      dsimp [f, klBin]
      simp [hs.1.ne', hs.2.ne]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hlog1 : HasDerivAt (fun s => Real.log (s / b)) (1 / t) t := by
      have hdiv : HasDerivAt (fun s => s / b) (1 / b) t := (hasDerivAt_id t).div_const b
      have hcomp := hdiv.log (div_pos ht.1 hb0).ne'
      convert hcomp using 1; field_simp [ht0, hb0.ne']
    have hterm1 : HasDerivAt (fun s => s * Real.log (s / b)) (Real.log (t / b) + 1) t := by
      have hmul : HasDerivAt (fun s => s * Real.log (s / b)) (1 * Real.log (t / b) + t * (1 / t)) t :=
        (hasDerivAt_id t).mul hlog1
      convert hmul using 1
      field_simp [ht0]
    have hlog2 : HasDerivAt (fun s => Real.log ((1 - s) / (1 - b))) (-(1 / (1 - t))) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        have h : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        simpa using h
      have := (hsub.div_const (1 - b)).log (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hb1)).ne'
      convert this using 1
      field_simp [ht1, (sub_pos.mpr hb1).ne']
    have hterm2 : HasDerivAt (fun s => (1 - s) * Real.log ((1 - s) / (1 - b)))
        (-Real.log ((1 - t) / (1 - b)) - 1) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        have h : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        simpa using h
      convert hsub.mul hlog2 using 1
      field_simp [ht1]; ring
    have hterm3 : HasDerivAt (fun s => 2 * (s - b) ^ 2) (4 * (t - b)) t := by
      have hsq : HasDerivAt (fun s => (s - b) ^ 2) (2 * (t - b)) t := by
        have h : HasDerivAt (fun s : ℝ => (s - b) ^ 2) ((2 : ℕ) * (t - b) ^ (2 - 1) * 1) t :=
          ((hasDerivAt_id t).sub_const b).pow 2
        convert h using 1; ring
      convert hsq.const_mul (2 : ℝ) using 1; ring
    convert (hterm1.add hterm2).sub hterm3 using 1
    dsimp [g]; ring
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun t : ℝ => if t = 0 then 0 else t * Real.log (t / b)) (Set.Icc 0 1) := by
      have hfun : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (if t = 0 then 0 else t * Real.log (t / b)) = t * Real.log t - t * Real.log b := by
        intro t _
        by_cases h0 : t = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          rw [Real.log_div h0 hb0.ne']
          ring
      refine ContinuousOn.congr ?_ hfun
      exact (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).continuousOn
    have hc2 : ContinuousOn (fun t : ℝ => if t = 1 then 0 else (1 - t) * Real.log ((1 - t) / (1 - b))) (Set.Icc 0 1) := by
      have hfun : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (if t = 1 then 0 else (1 - t) * Real.log ((1 - t) / (1 - b))) =
            (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b) := by
        intro t _
        by_cases h1 : t = 1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
          rw [Real.log_div hne (sub_pos.mpr hb1).ne']
          ring
      refine ContinuousOn.congr ?_ hfun
      have hsub : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
      exact ((Real.continuous_mul_log.comp hsub).sub (hsub.mul continuous_const)).continuousOn
    have hc3 : ContinuousOn (fun t : ℝ => 2 * (t - b) ^ 2) (Set.Icc 0 1) := by
      fun_prop
    exact (hc1.add hc2).sub hc3
  have hfb : f b = 0 := by
    dsimp [f, klBin]
    simp [hb0.ne', hb1.ne, div_self hb0.ne', div_self (sub_pos.mpr hb1).ne']
  rcases le_total b a with hba | hab
  · have hmono : MonotoneOn f (Set.Icc b 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc b 1)
        (hf_cont.mono (Set.Icc_subset_Icc hb0.le le_rfl))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hf_deriv t ⟨lt_trans hb0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hb0 ht.1, ht.2⟩
          rw [(hf_deriv t htIoo).deriv, ← hgb]
          exact hg_mono ⟨hb0, hb1⟩ htIoo ht.1.le)
    have hle := hmono ⟨le_rfl, hb1.le⟩ ⟨hba, ha1⟩ hba
    dsimp [f] at hle hfb
    linarith
  · have hanti : AntitoneOn f (Set.Icc 0 b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
        (hf_cont.mono (Set.Icc_subset_Icc le_rfl hb1.le))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hf_deriv t ⟨ht.1, lt_trans ht.2 hb1⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hb1⟩
          rw [(hf_deriv t htIoo).deriv, ← hgb]
          exact hg_mono htIoo ⟨hb0, hb1⟩ ht.2.le)
    have hle := hanti ⟨ha0, hab⟩ ⟨hb0.le, le_rfl⟩ hab
    dsimp [f] at hle hfb
    linarith

/-- **Lemma 10.1 Pushforward Recolouring Entropy Upper Bound** (exact finite-box proof):
    If `Q_W(y) ≤ M · C · P_W(y)` for every output `y` with `Q_W(y) > 0`,
    then `klDiv Q_W P_W ≤ log C + log M`. -/
theorem recolouring_pushforward_entropy_bound {α : Type*} [Fintype α]
    (QW PW : FinDist α) (C M : ℝ) (hC : 0 < C) (hM : 0 < M)
    (hbound : ∀ y, QW.p y ≠ 0 → 0 < PW.p y ∧ QW.p y ≤ M * C * PW.p y) :
    klDiv QW.p PW.p ≤ Real.log C + Real.log M := by
  unfold klDiv
  calc
    ∑ y : α, (if QW.p y = 0 then 0 else QW.p y * Real.log (QW.p y / PW.p y))
      ≤ ∑ y : α, QW.p y * (Real.log C + Real.log M) := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hy : QW.p y = 0
          · simp [hy]
          · simp only [hy, ↓reduceIte]
            have hQpos : 0 < QW.p y := lt_of_le_of_ne (QW.nonneg y) (Ne.symm hy)
            have ⟨hPpos, hle⟩ := hbound y hy
            have hdiv : QW.p y / PW.p y ≤ M * C := (div_le_iff₀ hPpos).mpr hle
            have hlog : Real.log (QW.p y / PW.p y) ≤ Real.log C + Real.log M := by
              calc
                Real.log (QW.p y / PW.p y) ≤ Real.log (M * C) :=
                  Real.log_le_log (div_pos hQpos hPpos) hdiv
                _ = Real.log M + Real.log C := Real.log_mul hM.ne' hC.ne'
                _ = Real.log C + Real.log M := add_comm _ _
            exact mul_le_mul_of_nonneg_left hlog hQpos.le
    _ = (∑ y : α, QW.p y) * (Real.log C + Real.log M) := by rw [← Finset.sum_mul]
    _ = Real.log C + Real.log M := by rw [QW.sum_eq_one, one_mul]

end SlabPercolation
