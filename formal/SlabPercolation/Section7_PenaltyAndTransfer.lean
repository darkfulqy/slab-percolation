/-
  SlabPercolation/Section7_PenaltyAndTransfer.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of Section 7 (`transfer.tex`
  — Lemma 7.1 `lem:penalty`, Lemma 7.2 `lem:transferred`, and Proposition 7.3
  `prop:log`):

  1. `jensen_exp_finDist`:
     Exact exponential Jensen inequality on any finite distribution `μ : FinDist α`:
     `Real.exp (μ.expect f) ≤ μ.expect (fun x => Real.exp (f x))`.
  2. `gibbs_variational_entropy_ineq`:
     **Donsker–Varadhan / Gibbs Variational Principle on `FinDist`**:
     for any `Q P : FinDist α` with `AbsCont Q P` and any `F : α → ℝ`,
     `Q.expect F ≤ klDiv Q.p P.p + Real.log (P.expect (fun x => Real.exp (F x)))`.
  3. `unifColorDist` & `edwards_sokal_cond_mean_sq_eq`:
     **Exact Conditional Second Moment Identity (`transfer.tex` line 53)**:
     Under independent uniform cluster colouring `unifColorDist C q`, for any finite
     window `W` (`|W| = k ≥ 1`) with cluster assignment `comp : V → C`,
     `E[‖Y(W)‖_2^2 | ω] = (1 - 1 / q) * B(W)`.
  4. `lemma_7_1_cond_jensen_bond_bound`:
     **Concrete Lemma 7.1 (`transfer.tex` lines 54–59)**:
     Applying `jensen_exp_finDist` and `edwards_sokal_cond_mean_sq_eq` yields
     `exp (-u * c_q * ∑ x, B_x(W)) ≤ E_unif[exp (-u * ∑ x, ‖Y_x(W)‖_2^2)]`.
  5. `lemma_7_2_transferred_bond_lb`:
     **Concrete Lemma 7.2 (`transfer.tex` lines 103–110)**:
     Combining `gibbs_variational_entropy_ineq` with `H(Q_b | P) ≤ 6 * h * A`
     and `log E_P[exp (-u * c_q * ∑_x B_x(W))] ≤ -u * A * (ρ - ε)` yields
     `E_Q B_0(W) ≥ (ρ - ε - 6 * h / u) / c_q`.
  6. `prop_7_3_free_cost_per_area_lb` & `prop_7_3_disconnection_exp_bound`:
     **Concrete Proposition 7.3 (`transfer.tex` `\eqref{eq:logcost}`)**:
     Torus-to-free cutting cost bound `h * θ / 2 - 3 * b * (6 * m + 1) / s ≥ h * θ / 4`
     for `s ≥ 12 * b * (6 * m + 1) / (h * θ)` and exponential disconnection bound
     `φ(D) ≤ exp (- (h * θ / 4) * L^2)`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import SlabPercolation.Section6_QuantitativeSelection

open scoped BigOperators
open Finset Real

namespace SlabPercolation

section Section7PenaltyAndTransfer

/-- **Exponential Jensen's Inequality on `FinDist`**:
    For any `μ : FinDist α` and `f : α → ℝ`,
    `Real.exp (μ.expect f) ≤ μ.expect (fun x => Real.exp (f x))`. -/
theorem jensen_exp_finDist {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) :
    Real.exp (μ.expect f) ≤ μ.expect (fun x => Real.exp (f x)) := by
  set m := μ.expect f
  have hpt : ∀ x : α, μ.p x * (1 + (f x - m)) ≤ μ.p x * Real.exp (f x - m) := fun x =>
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (f x - m)]) (μ.nonneg x)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x
  have hlhs : ∑ x : α, μ.p x * (1 + (f x - m)) = 1 := by
    have h1 : ∀ x : α, μ.p x * (1 + (f x - m)) = μ.p x + μ.p x * f x - m * μ.p x := fun x => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_eq_one]
    change 1 + m - m * 1 = 1
    ring
  have hrhs : ∑ x : α, μ.p x * Real.exp (f x - m) =
      μ.expect (fun x => Real.exp (f x)) / Real.exp m := by
    unfold FinDist.expect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.exp_sub, mul_div_assoc]
  rw [hlhs, hrhs, le_div_iff₀ (Real.exp_pos m)] at hsum
  linarith

/-- **Gibbs Variational / Donsker–Varadhan Entropy Inequality on `FinDist`**
    (`transfer.tex` lines 104–108):
    For any `Q P : FinDist α` with `AbsCont Q P` and any `F : α → ℝ`,
    `Q.expect F ≤ klDiv Q.p P.p + Real.log (P.expect (fun x => Real.exp (F x)))`. -/
theorem gibbs_variational_entropy_ineq {α : Type*} [Fintype α]
    (Q P : FinDist α) (hac : AbsCont Q P) (F : α → ℝ) :
    Q.expect F ≤ klDiv Q.p P.p + Real.log (P.expect (fun x => Real.exp (F x))) := by
  set Z := P.expect (fun x => Real.exp (F x))
  have hZpos : 0 < Z := by
    have hex : ∃ x : α, P.p x ≠ 0 := by
      by_contra hall
      push Not at hall
      have := P.sum_eq_one
      simp [hall] at this
    rcases hex with ⟨x₀, hx₀⟩
    have hpos0 : 0 < P.p x₀ * Real.exp (F x₀) :=
      mul_pos (lt_of_le_of_ne (P.nonneg x₀) (Ne.symm hx₀)) (Real.exp_pos _)
    have hle : P.p x₀ * Real.exp (F x₀) ≤ Z :=
      Finset.single_le_sum (f := fun x => P.p x * Real.exp (F x))
        (fun x _ => mul_nonneg (P.nonneg x) (Real.exp_pos _).le) (Finset.mem_univ x₀)
    linarith
  let PF : FinDist α :=
    { p := fun x => P.p x * Real.exp (F x) / Z
      nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg x) (Real.exp_pos _).le) hZpos.le
      sum_eq_one := by
        rw [← Finset.sum_div]
        exact div_self hZpos.ne' }
  have hac_PF : AbsCont Q PF := fun x hx =>
    div_pos (mul_pos (hac x hx) (Real.exp_pos _)) hZpos
  have hnn : 0 ≤ klDiv Q.p PF.p := klDiv_nonneg Q PF hac_PF
  have hident : klDiv Q.p PF.p = klDiv Q.p P.p - Q.expect F + Real.log Z := by
    have hlogZ : Real.log Z = ∑ x : α, Q.p x * Real.log Z := by
      rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
    rw [hlogZ]
    unfold klDiv FinDist.expect
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hQ0 : Q.p x = 0
    · simp [hQ0]
    · simp only [hQ0, ↓reduceIte]
      have hQpos : 0 < Q.p x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hQ0)
      have hPpos : 0 < P.p x := hac x hQ0
      have hPFpos : 0 < PF.p x := hac_PF x hQ0
      dsimp only [PF]
      rw [Real.log_div hQpos.ne' (div_pos (mul_pos hPpos (Real.exp_pos _)) hZpos).ne',
          Real.log_div (mul_pos hPpos (Real.exp_pos _)).ne' hZpos.ne',
          Real.log_mul hPpos.ne' (Real.exp_pos _).ne',
          Real.log_exp,
          Real.log_div hQpos.ne' hPpos.ne']
      ring
  linarith

/-- Independent uniform cluster colouring distribution on `C → Fin q` (`q ≥ 1`). -/
noncomputable def unifColorDist (C : Type*) [Fintype C] [DecidableEq C]
    (q : ℕ) (hq : 0 < q) : FinDist (C → Fin q) where
  p := fun _ => ((1 : ℝ) / (q : ℝ)) ^ Fintype.card C
  nonneg := fun _ => by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    positivity
  sum_eq_one := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, one_div, inv_pow, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_pos hqpos _).ne'

/-- Expectation of `⟨X_{col c₁}, X_{col c₂}⟩` under independent uniform cluster colouring:
    equals `1 - 1 / q` if `c₁ = c₂`, and `0` if `c₁ ≠ c₂`. -/
theorem unifColor_centeredInd_inner_expect
    {C : Type*} [Fintype C] [DecidableEq C] {q : ℕ} (hq : 0 < q) (c₁ c₂ : C) :
    (unifColorDist C q hq).expect
      (fun col => ∑ i : Fin q, centeredInd q (col c₁) i * centeredInd q (col c₂) i) =
    if c₁ = c₂ then 1 - (1 : ℝ) / (q : ℝ) else 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  simp_rw [centeredInd_inner hq]
  by_cases hcc : c₁ = c₂
  · subst hcc
    simp only [↓reduceIte]
    unfold FinDist.expect
    rw [← Finset.sum_mul, (unifColorDist C q hq).sum_eq_one, one_mul]
  · simp only [hcc, ↓reduceIte]
    -- Count colourings with col c₁ = col c₂: exactly q^(|C| - 1) out of q^|C|!
    unfold FinDist.expect unifColorDist
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hcard_pos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₁⟩
    have hconst : ∑ _col : C → Fin q, (1 : ℝ) / (q : ℝ) =
        ((q : ℝ) ^ Fintype.card C) * ((1 : ℝ) / (q : ℝ)) := by
      simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    -- Bijection between {col : C → Fin q | col c₁ = col c₂} and {c : C // c ≠ c₂} → Fin q
    let S := Finset.univ.filter (fun col : C → Fin q => col c₁ = col c₂)
    have hmatch : ∑ col : C → Fin q, (if col c₁ = col c₂ then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [← Finset.sum_filter]
      simp [S]
    have hScard : S.card = q ^ (Fintype.card C - 1) := by
      -- Map col ∈ S to restriction on {c : C // c ≠ c₂}
      let e : {col : C → Fin q // col c₁ = col c₂} ≃ ({c : C // c ≠ c₂} → Fin q) :=
        { toFun := fun col x => col.1 x.1
          invFun := fun f =>
            ⟨fun c => if h : c = c₂ then f ⟨c₁, hcc⟩ else f ⟨c, h⟩,
             by simp [hcc]⟩
          left_inv := fun col => by
            apply Subtype.ext
            funext c
            by_cases h : c = c₂
            · subst h; simp [col.2]
            · simp [h]
          right_inv := fun f => by
            funext x
            simp [x.2] }
      have hcard_sub : S.card = Fintype.card {col : C → Fin q // col c₁ = col c₂} := by
        rw [Fintype.card_subtype]
      have hcard_ne : Fintype.card {c : C // c ≠ c₂} = Fintype.card C - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hcard_ne]
    rw [hmatch, hScard, hconst, Nat.cast_pow]
    have hpow : (q : ℝ) ^ Fintype.card C = (q : ℝ) ^ (Fintype.card C - 1) * (q : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hcard_pos]
    rw [hpow]
    field_simp [hqpos.ne']
    ring

/-- **Exact Conditional Second Moment Identity (`transfer.tex` line 53)**:
    For any finite window `W : Finset V` (`|W| = k ≥ 1`) and cluster assignment `comp : V → C`,
    under independent uniform cluster colouring `unifColorDist C q`:
    `E[‖k⁻¹ ∑_{z ∈ W} X_{col (comp z)}‖_2^2] = (1 - 1 / q) * (k⁻² ∑_{z, z' ∈ W} 1_{comp z = comp z'})`. -/
theorem edwards_sokal_cond_mean_sq_eq
    {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {q : ℕ} (hq : 0 < q) (W : Finset V) (comp : V → C) :
    let k : ℝ := (W.card : ℝ)
    let Y : (C → Fin q) → Fin q → ℝ := fun col i =>
      k⁻¹ * ∑ z ∈ W, centeredInd q (col (comp z)) i
    let B : ℝ := (k ^ 2)⁻¹ * ∑ z ∈ W, ∑ z' ∈ W, if comp z = comp z' then (1 : ℝ) else 0
    (unifColorDist C q hq).expect (fun col => ∑ i : Fin q, (Y col i) ^ 2) =
      (1 - (1 : ℝ) / (q : ℝ)) * B := by
  intro k Y B
  -- Expand ∑ i, (Y col i)^2 = (k^2)⁻¹ * ∑ z ∈ W, ∑ z' ∈ W, ⟨X_{col(comp z)}, X_{col(comp z')}⟩
  have hexp : ∀ col : C → Fin q,
      ∑ i : Fin q, (Y col i) ^ 2 =
      (k ^ 2)⁻¹ * ∑ z ∈ W, ∑ z' ∈ W,
        ∑ i : Fin q, centeredInd q (col (comp z)) i * centeredInd q (col (comp z')) i := by
    intro col
    dsimp only [Y]
    have h1 : ∀ i : Fin q,
        (k⁻¹ * ∑ z ∈ W, centeredInd q (col (comp z)) i) ^ 2 =
        (k ^ 2)⁻¹ * ∑ z ∈ W, ∑ z' ∈ W,
          centeredInd q (col (comp z)) i * centeredInd q (col (comp z')) i := by
      intro i
      rw [mul_pow, inv_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  simp_rw [hexp]
  -- Linearity of expectation over double sum
  have hlin :
      (unifColorDist C q hq).expect
        (fun col => (k ^ 2)⁻¹ * ∑ z ∈ W, ∑ z' ∈ W,
          ∑ i : Fin q, centeredInd q (col (comp z)) i * centeredInd q (col (comp z')) i) =
      (k ^ 2)⁻¹ * ∑ z ∈ W, ∑ z' ∈ W,
        (unifColorDist C q hq).expect
          (fun col => ∑ i : Fin q, centeredInd q (col (comp z)) i * centeredInd q (col (comp z')) i) := by
    unfold FinDist.expect
    simp_rw [← mul_assoc, mul_comm ((unifColorDist C q hq).p _) (k ^ 2)⁻¹, mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  rw [hlin]
  simp_rw [unifColor_centeredInd_inner_expect hq]
  dsimp only [B]
  have hpull : ∀ z z' : V,
      (if comp z = comp z' then 1 - (1 : ℝ) / (q : ℝ) else 0) =
      (1 - (1 : ℝ) / (q : ℝ)) * (if comp z = comp z' then (1 : ℝ) else 0) := by
    intro z z'
    by_cases h : comp z = comp z' <;> simp [h]
  simp_rw [hpull, ← Finset.mul_sum]
  ring

/-- **Concrete Lemma 7.1 (`transfer.tex` lines 54–59) Conditional Jensen Step**:
    Summing `edwards_sokal_cond_mean_sq_eq` over horizontal sites `x ∈ X` and applying
    `jensen_exp_finDist` yields:
    `exp (-u * (1 - 1/q) * ∑ x ∈ X, B_x(W)) ≤ E_unif[exp (-u * ∑ x ∈ X, ‖Y_x(W)‖_2^2)]`. -/
theorem lemma_7_1_cond_jensen_bond_bound
    {X V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
    {q : ℕ} (hq : 0 < q) (cols : Finset X) (W : X → Finset V) (comp : V → C) (u : ℝ) :
    let Y : X → (C → Fin q) → Fin q → ℝ := fun x col i =>
      ((W x).card : ℝ)⁻¹ * ∑ z ∈ W x, centeredInd q (col (comp z)) i
    let B : X → ℝ := fun x =>
      (((W x).card : ℝ) ^ 2)⁻¹ * ∑ z ∈ W x, ∑ z' ∈ W x, if comp z = comp z' then (1 : ℝ) else 0
    Real.exp (-u * (1 - (1 : ℝ) / (q : ℝ)) * ∑ x ∈ cols, B x) ≤
      (unifColorDist C q hq).expect
        (fun col => Real.exp (-u * ∑ x ∈ cols, ∑ i : Fin q, (Y x col i) ^ 2)) := by
  intro Y B
  have hmean :
      (unifColorDist C q hq).expect (fun col => -u * ∑ x ∈ cols, ∑ i : Fin q, (Y x col i) ^ 2) =
      -u * (1 - (1 : ℝ) / (q : ℝ)) * ∑ x ∈ cols, B x := by
    have hlin :
        (unifColorDist C q hq).expect (fun col => -u * ∑ x ∈ cols, ∑ i : Fin q, (Y x col i) ^ 2) =
        -u * ∑ x ∈ cols, (unifColorDist C q hq).expect (fun col => ∑ i : Fin q, (Y x col i) ^ 2) := by
      unfold FinDist.expect
      simp_rw [← mul_assoc, mul_comm ((unifColorDist C q hq).p _) (-u), mul_assoc,
        ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hlin]
    have hterm : ∀ x ∈ cols,
        (unifColorDist C q hq).expect (fun col => ∑ i : Fin q, (Y x col i) ^ 2) =
        (1 - (1 : ℝ) / (q : ℝ)) * B x := fun x _ =>
      edwards_sokal_cond_mean_sq_eq hq (W x) comp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [← hmean]
  exact jensen_exp_finDist (unifColorDist C q hq)
    (fun col => -u * ∑ x ∈ cols, ∑ i : Fin q, (Y x col i) ^ 2)

/-- **Concrete Lemma 7.2 (`transfer.tex` lines 103–110) Entropy Transfer of Bond Second Moment**:
    Combining `gibbs_variational_entropy_ineq` on `F = -u * c_q * ∑_x B_x` with
    `klDiv Q_b P ≤ 6 * h * A`, horizontal invariance `Q_b.expect (∑_x B_x) = A * m_B`,
    and the transferred penalty bound `log E_P[exp F] ≤ -u * A * (ρ - ε)` gives:
    `c_q * m_B ≥ ρ - ε - 6 * h / u`. -/
theorem lemma_7_2_transferred_bond_lb {Ω : Type*} [Fintype Ω]
    (Qb P : FinDist Ω) (hac : AbsCont Qb P)
    (Bsum : Ω → ℝ) {u c_q A h ρ ε m_B : ℝ}
    (hu : 0 < u) (hA : 0 < A)
    (havg : Qb.expect Bsum = A * m_B)
    (hent : klDiv Qb.p P.p ≤ 6 * h * A)
    (hpen : Real.log (P.expect (fun ω => Real.exp (-u * c_q * Bsum ω))) ≤ -u * A * (ρ - ε)) :
    ρ - ε - 6 * h / u ≤ c_q * m_B := by
  have hgibbs := gibbs_variational_entropy_ineq Qb P hac (fun ω => -u * c_q * Bsum ω)
  have hF_exp : Qb.expect (fun ω => -u * c_q * Bsum ω) = -u * c_q * (A * m_B) := by
    rw [← havg]
    unfold FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hF_exp] at hgibbs
  have hcomb : -u * c_q * (A * m_B) ≤ 6 * h * A - u * A * (ρ - ε) := by linarith
  have huA : 0 < u * A := mul_pos hu hA
  have hmul : u * A * (ρ - ε - 6 * h / u) ≤ u * A * (c_q * m_B) := by
    have h1 : u * A * (6 * h / u) = 6 * h * A := by field_simp [hu.ne']
    nlinarith
  exact le_of_mul_le_mul_left hmul huA

/-- **Concrete Proposition 7.3 (`transfer.tex` lines 189–195, `\eqref{eq:logcost}`)**:
    If the torus disconnection cost per unit area is at least `h * θ / 2` and cutting
    boundary seams costs at most `3 * b * (6 * m + 1) / s`, then for
    `s ≥ 12 * b * (6 * m + 1) / (h * θ)`, the free-box cost per unit area is at least
    `h * θ / 4`, yielding `φ ≤ exp (-(h * θ / 4) * L^2)`. -/
theorem prop_7_3_free_cost_per_area_lb {h θ b m s : ℝ}
    (hh : 0 < h) (hθ : 0 < θ) (_hb : 0 ≤ b) (_hm : 0 ≤ m) (hs : 0 < s)
    (hs_large : 12 * b * (6 * m + 1) / (h * θ) ≤ s) :
    h * θ / 4 ≤ h * θ / 2 - 3 * b * (6 * m + 1) / s := by
  have hhθ : 0 < h * θ := mul_pos hh hθ
  have hcut : 3 * b * (6 * m + 1) / s ≤ h * θ / 4 := by
    rw [div_le_iff₀ hs]
    have h1 : 12 * b * (6 * m + 1) ≤ s * (h * θ) := (div_le_iff₀ hhθ).mp hs_large
    linarith
  linarith

theorem prop_7_3_disconnection_exp_bound {φ h θ L : ℝ}
    (hφ : 0 < φ) (hcost : h * θ / 4 * L ^ 2 ≤ -Real.log φ) :
    φ ≤ Real.exp (-(h * θ / 4) * L ^ 2) := by
  have hlog : Real.log φ ≤ -(h * θ / 4) * L ^ 2 := by linarith
  calc
    φ = Real.exp (Real.log φ) := (Real.exp_log hφ).symm
    _ ≤ Real.exp (-(h * θ / 4) * L ^ 2) := Real.exp_le_exp.mpr hlog

end Section7PenaltyAndTransfer

end SlabPercolation
