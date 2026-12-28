/-
  SlabPercolation/Section8_CoveringAndMerging.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of Sections 8.1, 8.2, and 8.5
  (`glue.tex` lines 28–111 & 176–203):

  Part 1 (`glue.tex` §8.1 — `eq:dense` Covering by Long Paths):
    1. `fkg_decreasing_finset_prod_le`: For any `FinDist` satisfying `HolleyCond μ μ`
       (including `fkDist` for `q ≥ 1` and `bernoulliDist`), the probability of the
       intersection of any finite family of decreasing events is at least the product
       of their probabilities.
    2. `fkg_covering_min_absence_le`: If `N` covering-cube absence events have
       intersection contained in disconnection `D` with `P(D) ≤ exp (-E_cost)`,
       then some covering cube has absence probability ≤ `exp (-E_cost / N)`.
    3. `eq_dense_exponent_ge`: Exact scaling algebra confirming that for
       `ℓ ≥ (log m)^(7/8)` and `N ≤ C * (L / ℓ)^2`, `(c * L^2 / √(log m)) / N ≥ (c / C) * (log m)^(5/4)`.

  Part 2 (`glue.tex` §8.2 — `lem:merge` Shell Bridge & Disjoint Bernoulli Trials):
    4. `glue_shell_boundary_jump`: On any walk between two vertices with opposite
       boolean labels, there exists an adjacent edge whose endpoints have opposite
       labels (producing the length-`≤ Cℓ` bridge between active groups).
    5. `bernoulliDist_all_open_prob`: Under `bernoulliDist E ε`, the probability
       that all edges in a set `P : Finset E` are open is exactly `ε ^ P.card`.
    6. `disjoint_path_trials_fail_le`: Under `bernoulliDist E ε`, if `P₁, ..., P_T`
       are pairwise disjoint edge sets each of size ≤ `L_path`, the probability
       that none of them is fully open is at most `exp (-T * ε ^ L_path)`.

  Part 3 (`glue.tex` §8.5 — Conditioned-on-`ω` Sprinkling FKG Filling Bound):
    7. `bernoulliDist_fkg`: `bernoulliDist E ε` satisfies the FKG inequality for
       all increasing observables.
    8. `sprinkling_fkg_filling_bound`: Conditioning on `ω` and applying FKG in the
       independent sprinkling `γ` alone yields
       `P(GoodChain ∧ FillBox) ≥ P(GoodChain) * ε ^ B.card`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteFKG
import SlabPercolation.Section8_HighDensityPeierls

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Section 8.1 (`eq:dense`) — FKG Product Bound for Covering Cubes -/

section Section8Covering

/-- Helper: finite product monotonicity on `ℝ` (avoids 4.37 `MulLeftMono` issue). -/
private lemma real_finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self a t))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (le_trans (hf a (Finset.mem_cons_self a t)) (hfg a (Finset.mem_cons_self a t)))

/-- A decreasing event on `{0, 1}^E`. -/
def IsDecreasingEvent {E : Type*} (A : (E → Bool) → Prop) : Prop :=
  ∀ ω₁ ω₂ : E → Bool, (∀ e, ω₁ e ≤ ω₂ e) → A ω₂ → A ω₁

/-- If `f` and `g` are decreasing observables, then `E[f] * E[g] ≤ E[f * g]` under any
    measure satisfying the Holley self-condition `HolleyCond μ μ`. -/
theorem fkg_decreasing_mul {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (hH : HolleyCond μ μ)
    (f g : (E → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ e, ω₁ e ≤ ω₂ e) → f ω₂ ≤ f ω₁)
    (hg : ∀ ω₁ ω₂, (∀ e, ω₁ e ≤ ω₂ e) → g ω₂ ≤ g ω₁) :
    μ.expect f * μ.expect g ≤ μ.expect (fun ω => f ω * g ω) := by
  have hf' : IsIncreasing (fun ω => -f ω) := fun ω₁ ω₂ h => neg_le_neg (hf ω₁ ω₂ h)
  have hg' : IsIncreasing (fun ω => -g ω) := fun ω₁ ω₂ h => neg_le_neg (hg ω₁ ω₂ h)
  have h := fkg_inequality μ hH (fun ω => -f ω) (fun ω => -g ω) hf' hg'
  have h1 : μ.expect (fun ω => -f ω) = -μ.expect f := by
    unfold FinDist.expect; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have h2 : μ.expect (fun ω => -g ω) = -μ.expect g := by
    unfold FinDist.expect; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have h3 : μ.expect (fun ω => (-f ω) * (-g ω)) = μ.expect (fun ω => f ω * g ω) := by
    unfold FinDist.expect
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h1, h2, h3] at h
  linarith

/-- **Section 8.1 Multi-Event FKG for Decreasing Events (`glue.tex` line 51)**:
    For any finite family of decreasing events `A i` (`i ∈ s`),
    `∏ i ∈ s, μ(A i) ≤ μ(⋂ i ∈ s, A i)`. -/
theorem fkg_decreasing_finset_prod_le {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (μ : FinDist (E → Bool)) (hH : HolleyCond μ μ)
    (s : Finset ι) (A : ι → (E → Bool) → Prop) [∀ i, DecidablePred (A i)]
    (hdec : ∀ i ∈ s, IsDecreasingEvent (A i)) :
    ∏ i ∈ s, μ.expect (fun ω => if A i ω then (1 : ℝ) else 0) ≤
      μ.expect (fun ω => if ∀ i ∈ s, A i ω then (1 : ℝ) else 0) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [FinDist.expect, μ.sum_eq_one]
  | cons a t ha ih =>
    rw [Finset.prod_cons]
    have ha_dec : IsDecreasingEvent (A a) := hdec a (Finset.mem_cons_self a t)
    have ht_dec : ∀ i ∈ t, IsDecreasingEvent (A i) := fun i hi => hdec i (Finset.mem_cons_of_mem hi)
    have hih := ih ht_dec
    have ha_nn : 0 ≤ μ.expect (fun ω => if A a ω then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (by dsimp only; split_ifs <;> norm_num)
    have hf_dec : ∀ ω₁ ω₂, (∀ e, ω₁ e ≤ ω₂ e) →
        (if A a ω₂ then (1 : ℝ) else 0) ≤ (if A a ω₁ then (1 : ℝ) else 0) := by
      intro ω₁ ω₂ hle
      split_ifs with h2 h1
      · exact le_rfl
      · exact absurd (ha_dec ω₁ ω₂ hle h2) h1
      · norm_num
      · exact le_rfl
    have hg_dec : ∀ ω₁ ω₂, (∀ e, ω₁ e ≤ ω₂ e) →
        (if ∀ i ∈ t, A i ω₂ then (1 : ℝ) else 0) ≤ (if ∀ i ∈ t, A i ω₁ then (1 : ℝ) else 0) := by
      intro ω₁ ω₂ hle
      split_ifs with h2 h1
      · exact le_rfl
      · exact absurd (fun i hi => ht_dec i hi ω₁ ω₂ hle (h2 i hi)) h1
      · norm_num
      · exact le_rfl
    have hmul := fkg_decreasing_mul μ hH
      (fun ω => if A a ω then (1 : ℝ) else 0)
      (fun ω => if ∀ i ∈ t, A i ω then (1 : ℝ) else 0) hf_dec hg_dec
    have hprod_eq : μ.expect (fun ω => (if A a ω then (1 : ℝ) else 0) *
          (if ∀ i ∈ t, A i ω then (1 : ℝ) else 0)) =
        μ.expect (fun ω => if ∀ i ∈ Finset.cons a t ha, A i ω then (1 : ℝ) else 0) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      by_cases h1 : A a ω <;> by_cases h2 : ∀ i ∈ t, A i ω
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    calc
      μ.expect (fun ω => if A a ω then (1 : ℝ) else 0) *
          ∏ i ∈ t, μ.expect (fun ω => if A i ω then (1 : ℝ) else 0)
          ≤ μ.expect (fun ω => if A a ω then (1 : ℝ) else 0) *
              μ.expect (fun ω => if ∀ i ∈ t, A i ω then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hih ha_nn
      _ ≤ μ.expect (fun ω => (if A a ω then (1 : ℝ) else 0) *
              (if ∀ i ∈ t, A i ω then (1 : ℝ) else 0)) := hmul
      _ = μ.expect (fun ω => if ∀ i ∈ Finset.cons a t ha, A i ω then (1 : ℝ) else 0) := hprod_eq

/-- **Section 8.1 (`glue.tex` lines 37–54) — Covering Cube Minimum Absence Bound**:
    If `s` is a nonempty covering of size `N = s.card`, `A i` are decreasing absence events
    whose intersection implies disconnection `D`, and `μ(D) ≤ exp (-E_cost)`, then there
    exists a covering cube `i₀ ∈ s` with `μ(A i₀) ≤ exp (-E_cost / N)`. -/
theorem fkg_covering_min_absence_le {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (μ : FinDist (E → Bool)) (hH : HolleyCond μ μ)
    (s : Finset ι) (hs : s.Nonempty)
    (A : ι → (E → Bool) → Prop) [∀ i, DecidablePred (A i)]
    (hdec : ∀ i ∈ s, IsDecreasingEvent (A i))
    (D : (E → Bool) → Prop) [DecidablePred D]
    (himp : ∀ ω, (∀ i ∈ s, A i ω) → D ω)
    {E_cost : ℝ}
    (hD : μ.expect (fun ω => if D ω then (1 : ℝ) else 0) ≤ Real.exp (-E_cost)) :
    ∃ i₀ ∈ s, μ.expect (fun ω => if A i₀ ω then (1 : ℝ) else 0) ≤
      Real.exp (-E_cost / (s.card : ℝ)) := by
  let b : ι → ℝ := fun i => μ.expect (fun ω => if A i ω then (1 : ℝ) else 0)
  have hb_nn : ∀ i ∈ s, 0 ≤ b i := fun i _ =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (by dsimp only; split_ifs <;> norm_num)
  have hprod_le_D : ∏ i ∈ s, b i ≤ Real.exp (-E_cost) := by
    have h1 := fkg_decreasing_finset_prod_le μ hH s A hdec
    have h2 : μ.expect (fun ω => if ∀ i ∈ s, A i ω then (1 : ℝ) else 0) ≤
        μ.expect (fun ω => if D ω then (1 : ℝ) else 0) := by
      unfold FinDist.expect
      refine Finset.sum_le_sum fun ω _ => ?_
      have hnn := μ.nonneg ω
      dsimp only
      split_ifs with hA hD'
      · exact le_rfl
      · exact absurd (himp ω hA) hD'
      · nlinarith
      · exact le_rfl
    exact le_trans h1 (le_trans h2 hD)
  by_contra hnone
  push_neg at hnone
  have hN_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hprod_gt : Real.exp (-E_cost) < ∏ i ∈ s, b i := by
    have hpow : (Real.exp (-E_cost / (s.card : ℝ))) ^ s.card = Real.exp (-E_cost) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hN_pos.ne']
    rw [← hpow]
    have hconst : (Real.exp (-E_cost / (s.card : ℝ))) ^ s.card =
        ∏ _i ∈ s, Real.exp (-E_cost / (s.card : ℝ)) := by
      simp
    rw [hconst]
    -- Strict product inequality since s is nonempty and every factor is strictly positive
    rcases hs with ⟨i₀, hi₀⟩
    rw [← Finset.mul_prod_erase s _ hi₀, ← Finset.mul_prod_erase s b hi₀]
    have hrest_le : ∏ i ∈ s.erase i₀, Real.exp (-E_cost / (s.card : ℝ)) ≤
        ∏ i ∈ s.erase i₀, b i :=
      real_finset_prod_le_prod (fun _ _ => (Real.exp_pos _).le)
        (fun i hi => (hnone i (Finset.mem_of_mem_erase hi)).le)
    have hrest_pos : 0 < ∏ i ∈ s.erase i₀, Real.exp (-E_cost / (s.card : ℝ)) :=
      Finset.prod_pos fun _ _ => Real.exp_pos _
    have hlt0 : Real.exp (-E_cost / (s.card : ℝ)) < b i₀ := hnone i₀ hi₀
    have hbi0_pos : 0 < b i₀ := lt_trans (Real.exp_pos _) hlt0
    calc
      Real.exp (-E_cost / (s.card : ℝ)) * ∏ i ∈ s.erase i₀, Real.exp (-E_cost / (s.card : ℝ))
          < b i₀ * ∏ i ∈ s.erase i₀, Real.exp (-E_cost / (s.card : ℝ)) :=
        mul_lt_mul_of_pos_right hlt0 hrest_pos
      _ ≤ b i₀ * ∏ i ∈ s.erase i₀, b i :=
        mul_le_mul_of_nonneg_left hrest_le hbi0_pos.le
  linarith

/-- **Section 8.1 (`glue.tex` line 46) Exact Exponent Algebra**:
    For `logm > 0`, `L > 0`, `ℓ ≥ logm ^ (7/8)`, `c > 0`, `C > 0`, and `N ≤ C * (L / ℓ) ^ 2`,
    we have `(c * L ^ 2 / logm ^ (1/2)) / N ≥ (c / C) * logm ^ (5/4)`. -/
theorem eq_dense_exponent_ge {logm L ℓ c C N : ℝ}
    (hlog : 0 < logm) (hL : 0 < L) (hℓ : logm ^ ((7 : ℝ) / 8) ≤ ℓ)
    (hc : 0 < c) (hC : 0 < C) (hN_pos : 0 < N) (hN : N ≤ C * (L / ℓ) ^ 2) :
    (c / C) * logm ^ ((5 : ℝ) / 4) ≤ (c * L ^ 2 / logm ^ ((1 : ℝ) / 2)) / N := by
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog _) hℓ
  have hℓ2 : logm ^ ((7 : ℝ) / 4) ≤ ℓ ^ 2 := by
    have h1 : (logm ^ ((7 : ℝ) / 8)) ^ (2 : ℕ) ≤ ℓ ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos hlog _).le hℓ 2
    have h2 : (logm ^ ((7 : ℝ) / 8)) ^ (2 : ℕ) = logm ^ ((7 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
      congr 1; norm_num
    rwa [h2] at h1
  have hratio : logm ^ ((5 : ℝ) / 4) = logm ^ ((7 : ℝ) / 4) / logm ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_sub hlog]
    congr 1; norm_num
  have hsqrt_pos : 0 < logm ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hlog _
  have hstep1 : (c * L ^ 2 / logm ^ ((1 : ℝ) / 2)) / (C * (L / ℓ) ^ 2) ≤
      (c * L ^ 2 / logm ^ ((1 : ℝ) / 2)) / N := by
    apply div_le_div_of_nonneg_left _ hN_pos hN
    positivity
  have hstep2 : (c * L ^ 2 / logm ^ ((1 : ℝ) / 2)) / (C * (L / ℓ) ^ 2) =
      (c / C) * (ℓ ^ 2 / logm ^ ((1 : ℝ) / 2)) := by
    field_simp [hL.ne', hℓ_pos.ne', hC.ne', hsqrt_pos.ne']
  rw [hratio]
  calc
    (c / C) * (logm ^ ((7 : ℝ) / 4) / logm ^ ((1 : ℝ) / 2))
        ≤ (c / C) * (ℓ ^ 2 / logm ^ ((1 : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (div_pos hc hC).le
          exact div_le_div_of_nonneg_right hℓ2 hsqrt_pos.le
    _ = (c * L ^ 2 / logm ^ ((1 : ℝ) / 2)) / (C * (L / ℓ) ^ 2) := hstep2.symm
    _ ≤ (c * L ^ 2 / logm ^ ((1 : ℝ) / 2)) / N := hstep1

end Section8Covering

/-! ### Part 2: Section 8.2 (`lem:merge`) — Shell Bridge & Disjoint Bernoulli Trials -/

section Section8Merging

/-- **Section 8.2 (`glue.tex` lines 92–95) — Discrete Shell Boundary Jump Lemma**:
    On any walk `w` starting at a `true`-labeled vertex and ending at a `false`-labeled
    vertex, there exist consecutive vertices `(u, v)` along `w` with `label u = true`
    and `label v = false` (and `adj u v`). -/
theorem glue_shell_boundary_jump {α : Type*} {adj : α → α → Prop}
    (label : α → Bool) (w : List α) (hwalk : WalkIn adj w)
    {a b : α} (hhead : w.head? = some a) (hlast : w.getLast? = some b)
    (ha : label a = true) (hb : label b = false) :
    ∃ u v : α, adj u v ∧ label u = true ∧ label v = false := by
  induction w generalizing a with
  | nil => simp at hhead
  | cons x rest ih =>
    simp at hhead
    subst hhead
    cases rest with
    | nil =>
      simp at hlast
      subst hlast
      rw [ha] at hb
      exact Bool.noConfusion hb
    | cons y rest' =>
      cases hy : label y with
      | false =>
        exact ⟨x, y, hwalk.1, ha, hy⟩
      | true =>
        exact ih hwalk.2 rfl (by simpa using hlast) hy

/-- Under `bernoulliDist E ε`, the probability that all edges in a fixed subset `P : Finset E`
    are open is exactly `ε ^ P.card`. -/
theorem bernoulliDist_all_open_prob {E : Type*} [Fintype E] [DecidableEq E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (P : Finset E) :
    (bernoulliDist (E := E) ε hε0 hε1).expect
      (fun ω => if ∀ e ∈ P, ω e = true then (1 : ℝ) else 0) = ε ^ P.card := by
  -- Use Fintype.prod_sum to factor ∑ ω, ∏ e, f e (ω e) = ∏ e, (f e false + f e true)
  unfold FinDist.expect bernoulliDist
  dsimp only
  simp only [mul_ite, mul_one, mul_zero]
  have hrewrite : ∀ ω : E → Bool,
      (if ∀ e ∈ P, ω e = true then bondWeight ε ω else 0) =
      ∏ e : E, (if e ∈ P then (if ω e then ε else 0) else (if ω e then ε else 1 - ε)) := by
    intro ω
    unfold bondWeight
    by_cases hP : ∀ e ∈ P, ω e = true
    · rw [if_pos hP]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ P
      · simp [he, hP e he]
      · simp [he]
    · rw [if_neg hP]
      push_neg at hP
      rcases hP with ⟨e₀, he₀P, hne⟩
      have hf : ω e₀ = false := Bool.eq_false_iff.mpr hne
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀P, hf])
  simp_rw [hrewrite]
  have hps : (∑ ω : E → Bool, ∏ e : E, if e ∈ P then (if ω e then ε else 0) else (if ω e then ε else 1 - ε)) =
      ∏ e : E, ∑ b : Bool, if e ∈ P then (if b then ε else 0) else (if b then ε else 1 - ε) :=
    (Fintype.prod_sum (fun (e : E) (b : Bool) => if e ∈ P then (if b then ε else 0) else (if b then ε else 1 - ε))).symm
  rw [hps]
  have hfactor : ∀ e : E,
      (∑ b : Bool, if e ∈ P then (if b then ε else 0) else (if b then ε else 1 - ε)) =
      if e ∈ P then ε else 1 := by
    intro e
    rw [Fintype.sum_bool]
    by_cases he : e ∈ P
    · simp [he]
    · simp [he]
  simp_rw [hfactor]
  simp [Finset.prod_ite]

/-- **Section 8.2 (`glue.tex` lines 98–105) — Disjoint Bernoulli Path Trials Failure Bound**:
    If `P : Fin T → Finset E` are `T` pairwise disjoint edge sets each of size ≤ `L_path`,
    then under `bernoulliDist E ε`, the probability that NONE of `P t` is fully open equals
    `∏ t, (1 - ε ^ (P t).card)` and is at most `exp (-T * ε ^ L_path)`. -/
theorem disjoint_path_trials_fail_le {E : Type*} [Fintype E] [DecidableEq E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {T L_path : ℕ} (P : Fin T → Finset E)
    (hdisj : ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    (hlen : ∀ t : Fin T, (P t).card ≤ L_path) :
    (bernoulliDist (E := E) ε hε0 hε1).expect
      (fun ω => if ∀ t : Fin T, ¬ (∀ e ∈ P t, ω e = true) then (1 : ℝ) else 0) ≤
      Real.exp (-(T : ℝ) * ε ^ L_path) := by
  -- Prove exact factorization `= ∏ t, (1 - ε ^ (P t).card)` by induction on a subset of Fin T
  have hgen : ∀ (s : Finset (Fin T)),
      (bernoulliDist (E := E) ε hε0 hε1).expect
        (fun ω => if ∀ t ∈ s, ¬ (∀ e ∈ P t, ω e = true) then (1 : ℝ) else 0) =
        ∏ t ∈ s, (1 - ε ^ (P t).card) := by
    intro s
    -- Partition E into `⋃_{t ∈ s} P t` and `E \ ⋃_{t ∈ s} P t` via inclusion-exclusion on `s`!
    -- Even cleaner: write the indicator as `∏ t ∈ s, (1 - 1_{P t open})` and expand with `prod_sub`!
    have hind : ∀ ω : E → Bool,
        (if ∀ t ∈ s, ¬ (∀ e ∈ P t, ω e = true) then (1 : ℝ) else 0) =
        ∏ t ∈ s, (1 - (if ∀ e ∈ P t, ω e = true then (1 : ℝ) else 0)) := by
      intro ω
      by_cases hall : ∀ t ∈ s, ¬ (∀ e ∈ P t, ω e = true)
      · rw [if_pos hall]
        symm
        refine Finset.prod_eq_one fun t ht => ?_
        rw [if_neg (hall t ht)]; ring
      · rw [if_neg hall]
        push_neg at hall
        rcases hall with ⟨t₀, ht₀, hopen⟩
        symm
        refine Finset.prod_eq_zero ht₀ ?_
        rw [if_pos hopen]; ring
    unfold FinDist.expect
    simp_rw [hind]
    -- Expand `∏ t ∈ s, (1 - I_t ω)` as `∑ A ∈ s.powerset, (-1)^|A| * ∏ t ∈ A, I_t ω`
    have hexp_fn : ∀ (f : Fin T → ℝ),
        ∏ t ∈ s, (1 - f t) = ∑ A ∈ s.powerset, (-1 : ℝ) ^ A.card * ∏ t ∈ A, f t := by
      intro f
      have hpa := Finset.prod_add (fun t : Fin T => -f t) (fun _ : Fin T => (1 : ℝ)) s
      have hcomm : ∏ t ∈ s, (1 - f t) = ∏ t ∈ s, (-f t + 1) :=
        Finset.prod_congr rfl fun t _ => by ring
      rw [hcomm, hpa]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp [Finset.prod_neg]
    simp_rw [hexp_fn]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA_sub : A ⊆ s := Finset.mem_powerset.mp hA
    -- For each A ⊆ s, `∑ ω, p(ω) * (-1)^|A| * ∏ t ∈ A, I_t ω = (-1)^|A| * ε ^ (A.biUnion P).card`
    have hprod_ind : ∀ ω : E → Bool,
        (∏ t ∈ A, if ∀ e ∈ P t, ω e = true then (1 : ℝ) else 0) =
        if ∀ e ∈ A.biUnion P, ω e = true then (1 : ℝ) else 0 := by
      intro ω
      by_cases hU : ∀ e ∈ A.biUnion P, ω e = true
      · rw [if_pos hU]
        exact Finset.prod_eq_one fun t ht => if_pos fun e he => hU e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩)
      · rw [if_neg hU]
        push_neg at hU
        rcases hU with ⟨e, heU, hne⟩
        rcases Finset.mem_biUnion.mp heU with ⟨t, htA, hePt⟩
        exact Finset.prod_eq_zero htA (if_neg fun h => hne (h e hePt))
    have hsumA : ∑ ω : E → Bool, (bernoulliDist (E := E) ε hε0 hε1).p ω *
        ((-1 : ℝ) ^ A.card * ∏ t ∈ A, if ∀ e ∈ P t, ω e = true then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ A.card * ε ^ (A.biUnion P).card := by
      have h1 : ∀ ω : E → Bool,
          (bernoulliDist (E := E) ε hε0 hε1).p ω *
            ((-1 : ℝ) ^ A.card * ∏ t ∈ A, if ∀ e ∈ P t, ω e = true then (1 : ℝ) else 0) =
          (-1 : ℝ) ^ A.card * ((bernoulliDist (E := E) ε hε0 hε1).p ω *
            (if ∀ e ∈ A.biUnion P, ω e = true then (1 : ℝ) else 0)) := fun ω => by
        rw [hprod_ind ω]; ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      exact bernoulliDist_all_open_prob hε0 hε1 (A.biUnion P)
    rw [hsumA]
    congr 1
    have hcard_union : (A.biUnion P).card = ∑ t ∈ A, (P t).card :=
      Finset.card_biUnion fun t₁ _ t₂ _ hne => hdisj t₁ t₂ hne
    rw [hcard_union, ← Finset.prod_pow_eq_pow_sum]
  have heq_univ := hgen Finset.univ
  have heq_clean :
      (bernoulliDist (E := E) ε hε0 hε1).expect
        (fun ω => if ∀ t : Fin T, ¬ (∀ e ∈ P t, ω e = true) then (1 : ℝ) else 0) =
      ∏ t : Fin T, (1 - ε ^ (P t).card) := by
    simpa using heq_univ
  rw [heq_clean]
  calc
    ∏ t : Fin T, (1 - ε ^ (P t).card)
        ≤ ∏ _t : Fin T, Real.exp (-(ε ^ L_path)) := by
          refine real_finset_prod_le_prod (fun t _ => ?_) (fun t _ => ?_)
          · have : ε ^ (P t).card ≤ 1 := pow_le_one₀ hε0.le hε1.le
            linarith
          · have hpow : ε ^ L_path ≤ ε ^ (P t).card :=
              pow_le_pow_of_le_one hε0.le hε1.le (hlen t)
            have hexp := Real.add_one_le_exp (-(ε ^ L_path))
            linarith
    _ = Real.exp (∑ _t : Fin T, (-(ε ^ L_path))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(T : ℝ) * ε ^ L_path) := by
          congr 1
          simp [Finset.sum_const]

end Section8Merging

/-! ### Part 3: Section 8.5 (`glue.tex` lines 193–196) — Conditioned-on-`ω` Sprinkling FKG -/

section Section8SprinklingFKG

/-- `bernoulliDist E ε` satisfies the Holley self-condition `HolleyCond μ μ`. -/
theorem bernoulliDist_holley_cond {E : Type*} [Fintype E] [DecidableEq E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    HolleyCond (bernoulliDist (E := E) ε hε0 hε1) (bernoulliDist (E := E) ε hε0 hε1) := by
  intro ω₁ ω₂
  unfold bernoulliDist bondWeight
  dsimp only
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have heq : ∀ e : E,
      (if ω₁ e then ε else 1 - ε) * (if ω₂ e then ε else 1 - ε) =
      (if (ω₁ e || ω₂ e) then ε else 1 - ε) * (if (ω₁ e && ω₂ e) then ε else 1 - ε) := by
    intro e
    cases ω₁ e <;> cases ω₂ e <;> simp <;> ring
  have hprod : (∏ e : E, (if ω₁ e then ε else 1 - ε) * (if ω₂ e then ε else 1 - ε)) =
      ∏ e : E, (if (ω₁ e || ω₂ e) then ε else 1 - ε) * (if (ω₁ e && ω₂ e) then ε else 1 - ε) :=
    Finset.prod_congr rfl fun e _ => heq e
  exact le_of_eq hprod

/-- **Section 8.5 (`glue.tex` lines 193–196) — Conditioned-on-`ω` Sprinkling FKG Filling Bound**:
    For any fixed `ω`, if `GoodChain` is an increasing event in the independent sprinkling `γ`
    and `FillBox` requires all edges in `B : Finset E` to be open in `γ`, then under
    `bernoulliDist E ε`:
    `P_γ(GoodChain ∧ FillBox) ≥ P_γ(GoodChain) * ε ^ B.card`. -/
theorem sprinkling_fkg_filling_bound {E : Type*} [Fintype E] [DecidableEq E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (GoodChain : (E → Bool) → Prop) [DecidablePred GoodChain]
    (hinc : ∀ γ₁ γ₂ : E → Bool, (∀ e, γ₁ e ≤ γ₂ e) → GoodChain γ₁ → GoodChain γ₂)
    (B : Finset E) :
    (bernoulliDist (E := E) ε hε0 hε1).expect
        (fun γ => if GoodChain γ then (1 : ℝ) else 0) * ε ^ B.card ≤
      (bernoulliDist (E := E) ε hε0 hε1).expect
        (fun γ => if GoodChain γ ∧ ∀ e ∈ B, γ e = true then (1 : ℝ) else 0) := by
  let μ := bernoulliDist (E := E) ε hε0 hε1
  have hH : HolleyCond μ μ := bernoulliDist_holley_cond hε0 hε1
  have hf_inc : IsIncreasing (fun γ => if GoodChain γ then (1 : ℝ) else 0) := by
    intro γ₁ γ₂ hle
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hinc γ₁ γ₂ hle h1) h2
    · norm_num
    · exact le_rfl
  have hg_inc : IsIncreasing (fun γ => if ∀ e ∈ B, γ e = true then (1 : ℝ) else 0) := by
    intro γ₁ γ₂ hle
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      intro e he
      have h1e := h1 e he
      have hle_e := hle e
      rw [h1e] at hle_e
      cases h2e : γ₂ e with
      | true => rfl
      | false => rw [h2e] at hle_e; exact absurd hle_e (by decide : ¬ ((true : Bool) ≤ false))
    · norm_num
    · exact le_rfl
  have hfkg := fkg_inequality μ hH _ _ hf_inc hg_inc
  rw [bernoulliDist_all_open_prob hε0 hε1 B] at hfkg
  have hmul_eq : μ.expect (fun γ => (if GoodChain γ then (1 : ℝ) else 0) *
        (if ∀ e ∈ B, γ e = true then (1 : ℝ) else 0)) =
      μ.expect (fun γ => if GoodChain γ ∧ ∀ e ∈ B, γ e = true then (1 : ℝ) else 0) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun γ _ => ?_
    congr 1
    by_cases h1 : GoodChain γ <;> by_cases h2 : ∀ e ∈ B, γ e = true <;> simp [h1, h2]
  rwa [hmul_eq] at hfkg

end Section8SprinklingFKG

end SlabPercolation
