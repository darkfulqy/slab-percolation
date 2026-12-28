/-
  SlabPercolation/Section2_4_5_FactorAndSlopes.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of:

  Part 1 (`main.tex` §2 — Lemma 2.1 `lem:factor`):
    1. `esClusterReward` & `esClusterReward_supermult`:
       Exact identity `g_h(k + l) - g_h(k) * g_h(l) = ((q - 1) / q^2) * (e^{hk} - 1) * (e^{hl} - 1) ≥ 0`.
    2. `esClusterReward_prod_le_of_sum`:
       For any finite family of cluster weights `w : S → ℝ` (`w c ≥ 0`),
       `∏ c ∈ S, g_h(w c) ≤ g_h(∑ c ∈ S, w c)`.
    3. `esClusterReward_prod_mono_refine`:
       Merging clusters along any surjection/map `merge : C₁ → C₂` only increases
       `∏ c, g_h(w c)`.
    4. `edwards_sokal_marked_reward_eq`:
       **First-Principles Edwards–Sokal Conditional Moment (`main.tex` line 242)**:
       Under `unifColorDist C q`, for any cluster weights `w : C → ℝ` and favoured colour `a`,
       `E_unif[exp (h * ∑ c, w c * 1_{col c = a})] = ∏ c, g_h(w c)`.
    5. `lemma_2_1_factor_log_ineq`:
       From `exp (A * ΔF_I) ≥ φ_D * exp (2 * A * ΔF_J)`, deduces `-A⁻¹ log φ_D ≥ 2 ΔF_J - ΔF_I`.

  Part 2 (`main.tex` §4 — Proposition 4.2 `eq:colour`):
    6. `eq_4_2_unique_ray_color`:
       For `q ≥ 2` and distinct colours `c₁ ≠ c₂`, the nonnegative rays
       `s₁ (e_{c₁} - q⁻¹ 1)` and `s₂ (e_{c₂} - q⁻¹ 1)` intersect ONLY at `0` (`s₁ = s₂ = 0`).

  Part 3 (`main.tex` §5 — Lemma 5.1 `lem:slopes` & Proposition 5.2):
    7. `supporting_hyperplane_upper_bound`:
       `F(hW) - F(0) ≤ h * gW + 2 * h^2` from `1`-Lipschitz + supporting hyperplane at `H`
       within `h^2` of `hW`.
    8. `supporting_hyperplane_slope_lb` & `supporting_hyperplane_lower_bound`:
       From `F(h^2 U) ≥ F(0) + h^2 / q` and `H` within `h^4` of `h^2 U`, deduces
       `gU ≥ 1 / q - 2 * h^2` and `F(hU) - F(0) ≥ h * gU - 2 * normH`.
    9. `lemma_5_1_slope_gap_theta`:
       `2 * α - (α + γ) = θ` and `γ < 1 / q` for `θ > 0`, `q ≥ 2`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import SlabPercolation.Section7_PenaltyAndTransfer

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Section 2 (`main.tex` Lemma 2.1 `lem:factor`) -/

section Section2Factorization

/-- Single-cluster conditional reward factor `g_h(k) = (exp(h * k) + q - 1) / q`
    (`main.tex` line 242). -/
noncomputable def esClusterReward (q : ℕ) (h k : ℝ) : ℝ :=
  (Real.exp (h * k) + (q : ℝ) - 1) / (q : ℝ)

lemma esClusterReward_zero {q : ℕ} (hq : 0 < q) (h : ℝ) :
    esClusterReward q h 0 = 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold esClusterReward
  simp only [mul_zero, Real.exp_zero]
  field_simp [hqpos.ne']
  ring

lemma esClusterReward_pos {q : ℕ} (hq : 1 ≤ q) (h k : ℝ) :
    0 < esClusterReward q h k := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  unfold esClusterReward
  have hnum : 0 < Real.exp (h * k) + (q : ℝ) - 1 := by linarith [Real.exp_pos (h * k)]
  exact div_pos hnum hqpos

/-- **Exact Supermultiplicativity Identity (`main.tex` lines 245–246)**:
    `g_h(k + l) - g_h(k) * g_h(l) = ((q - 1) / q^2) * (e^{hk} - 1) * (e^{hl} - 1) ≥ 0`. -/
theorem esClusterReward_supermult_eq {q : ℕ} (hq : 0 < q) (h k l : ℝ) :
    esClusterReward q h (k + l) - esClusterReward q h k * esClusterReward q h l =
      (((q : ℝ) - 1) / (q : ℝ) ^ 2) * (Real.exp (h * k) - 1) * (Real.exp (h * l) - 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold esClusterReward
  rw [mul_add, Real.exp_add]
  field_simp [hqpos.ne']
  ring

theorem esClusterReward_supermult {q : ℕ} (hq : 1 ≤ q) {h k l : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    esClusterReward q h k * esClusterReward q h l ≤ esClusterReward q h (k + l) := by
  have hqpos : 0 < q := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hek : 1 ≤ Real.exp (h * k) := Real.one_le_exp (mul_nonneg hh hk)
  have hel : 1 ≤ Real.exp (h * l) := Real.one_le_exp (mul_nonneg hh hl)
  have hdiff := esClusterReward_supermult_eq hqpos h k l
  have hnn : 0 ≤ (((q : ℝ) - 1) / (q : ℝ) ^ 2) * (Real.exp (h * k) - 1) * (Real.exp (h * l) - 1) := by
    have h1 : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg h1 (by linarith)) (by linarith)
  linarith

/-- Merging any finite set of clusters into one cluster only increases the product of `g_h`. -/
theorem esClusterReward_prod_le_of_sum {ι : Type*} [DecidableEq ι]
    {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 ≤ h)
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∏ i ∈ S, esClusterReward q h (w i) ≤ esClusterReward q h (∑ i ∈ S, w i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [esClusterReward_zero (by omega) h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws
    have hih := ih hws
    calc
      esClusterReward q h (w a) * ∏ i ∈ s, esClusterReward q h (w i)
        ≤ esClusterReward q h (w a) * esClusterReward q h (∑ i ∈ s, w i) :=
          mul_le_mul_of_nonneg_left hih (esClusterReward_pos hq h (w a)).le
      _ ≤ esClusterReward q h (w a + ∑ i ∈ s, w i) :=
          esClusterReward_supermult hq hh hwa hsum_nn

/-- **Cluster-Merging Monotonicity (`main.tex` lines 243–250)**:
    If `merge : C₁ → C₂` merges clusters of `C₁` into clusters of `C₂` with additive
    marked-site weights `w₂ c₂ = ∑_{c₁ : merge c₁ = c₂} w₁ c₁`, then
    `∏ c₁, g_h(w₁ c₁) ≤ ∏ c₂, g_h(w₂ c₂)`. -/
theorem esClusterReward_prod_mono_refine {C₁ C₂ : Type*}
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 ≤ h)
    (merge : C₁ → C₂) (w₁ : C₁ → ℝ) (hw₁ : ∀ c₁, 0 ≤ w₁ c₁) :
    ∏ c₁ : C₁, esClusterReward q h (w₁ c₁) ≤
      ∏ c₂ : C₂, esClusterReward q h (∑ c₁ ∈ Finset.univ.filter (fun c => merge c = c₂), w₁ c₁) := by
  have hpart : ∏ c₁ : C₁, esClusterReward q h (w₁ c₁) =
      ∏ c₂ : C₂, ∏ c₁ ∈ Finset.univ.filter (fun c => merge c = c₂), esClusterReward q h (w₁ c₁) := by
    symm
    exact Finset.prod_fiberwise_of_maps_to (fun c _ => Finset.mem_univ (merge c)) _
  rw [hpart]
  have hprod_mono : ∀ (S : Finset C₂),
      ∏ c₂ ∈ S, ∏ c₁ ∈ Finset.univ.filter (fun c => merge c = c₂), esClusterReward q h (w₁ c₁) ≤
      ∏ c₂ ∈ S, esClusterReward q h (∑ c₁ ∈ Finset.univ.filter (fun c => merge c = c₂), w₁ c₁) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul
        (esClusterReward_prod_le_of_sum hq hh _ w₁ (fun c₁ _ => hw₁ c₁))
        ih
        (Finset.prod_nonneg fun c₂ _ => Finset.prod_nonneg fun c₁ _ => (esClusterReward_pos hq h (w₁ c₁)).le)
        (esClusterReward_pos hq h _).le
  exact hprod_mono Finset.univ

/-- **First-Principles Edwards–Sokal Conditional Moment Identity (`main.tex` line 242)**:
    Under independent uniform cluster colouring `unifColorDist C q`, for any cluster
    marked-site weights `w : C → ℝ`, field strength `h : ℝ`, and favoured colour `a : Fin q`:
    `E_unif[exp (h * ∑ c, w c * 1_{col c = a})] = ∏ c, g_h(w c)`. -/
theorem edwards_sokal_marked_reward_eq {C : Type*} [Fintype C] [DecidableEq C]
    {q : ℕ} (hq : 0 < q) (w : C → ℝ) (h : ℝ) (a : Fin q) :
    (unifColorDist C q hq).expect
      (fun col => Real.exp (h * ∑ c : C, w c * (if col c = a then (1 : ℝ) else 0))) =
    ∏ c : C, esClusterReward q h (w c) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold FinDist.expect unifColorDist
  dsimp only
  -- Rewrite each summand as ∏ c, ((1 / q) * exp(h * w c * 1_{col c = a}))
  have hfactor : ∀ col : C → Fin q,
      ((1 : ℝ) / (q : ℝ)) ^ Fintype.card C *
        Real.exp (h * ∑ c : C, w c * (if col c = a then (1 : ℝ) else 0)) =
      ∏ c : C, ((1 : ℝ) / (q : ℝ)) * Real.exp (h * w c * (if col c = a then (1 : ℝ) else 0)) := by
    intro col
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    congr 1; ring
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (c : C) (j : Fin q) =>
    ((1 : ℝ) / (q : ℝ)) * Real.exp (h * w c * (if j = a then (1 : ℝ) else 0)))]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  -- Evaluate ∑ j : Fin q, exp (h * w c * 1_{j = a}) = exp (h * w c) + q - 1
  have hsum_j : ∑ j : Fin q, Real.exp (h * w c * (if j = a then (1 : ℝ) else 0)) =
      Real.exp (h * w c) + (q : ℝ) - 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin q => Real.exp (h * w c * (if j = a then (1 : ℝ) else 0))) (Finset.mem_univ a)
    have herase : ∑ j ∈ Finset.univ.erase a,
        Real.exp (h * w c * (if j = a then (1 : ℝ) else 0)) = (q : ℝ) - 1 := by
      have hterm : ∀ j ∈ Finset.univ.erase a,
          Real.exp (h * w c * (if j = a then (1 : ℝ) else 0)) = 1 := by
        intro j hj
        have hne : j ≠ a := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    simp only [↓reduceIte, mul_one] at hsplit
    linarith
  rw [hsum_j]
  unfold esClusterReward
  ring

/-- **Section 2 (`main.tex` `\eqref{eq:factor}`) Logarithm Step**:
    From `exp (A * ΔF_I) ≥ φ_D * exp (2 * A * ΔF_J)` (`A > 0`, `φ_D > 0`),
    deduces `2 * ΔF_J - ΔF_I ≤ -A⁻¹ * Real.log φ_D`. -/
theorem lemma_2_1_factor_log_ineq {A φ_D ΔF_I ΔF_J : ℝ}
    (hA : 0 < A) (hφ : 0 < φ_D)
    (hineq : φ_D * Real.exp (2 * A * ΔF_J) ≤ Real.exp (A * ΔF_I)) :
    2 * ΔF_J - ΔF_I ≤ -A⁻¹ * Real.log φ_D := by
  have hlog := Real.log_le_log (mul_pos hφ (Real.exp_pos _)) hineq
  rw [Real.log_mul hφ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have h1 : A * (2 * ΔF_J - ΔF_I) ≤ -Real.log φ_D := by linarith
  have h2 : 2 * ΔF_J - ΔF_I ≤ (-Real.log φ_D) / A := (le_div_iff₀' hA).mpr h1
  calc
    2 * ΔF_J - ΔF_I ≤ (-Real.log φ_D) / A := h2
    _ = -A⁻¹ * Real.log φ_D := by ring

end Section2Factorization

/-! ### Part 2: Section 4 (`main.tex` Proposition 4.2 `\eqref{eq:colour}`) -/

section Section4ColourRay

/-- **Section 4 (`main.tex` lines 434–440 `\eqref{eq:colour}`) Nonnegative Ray Disjointness**:
    For `q ≥ 2` and distinct colours `c₁ ≠ c₂ : Fin q`, if a vector `v : Fin q → ℝ` lies on
    both nonnegative rays `s₁ (e_{c₁} - q⁻¹ 1)` and `s₂ (e_{c₂} - q⁻¹ 1)` (`s₁, s₂ ≥ 0`),
    then `s₁ = 0 ∧ s₂ = 0`. -/
theorem eq_4_2_unique_ray_color {q : ℕ} (hq : 2 ≤ q) {c₁ c₂ : Fin q} (hne : c₁ ≠ c₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (heq : ∀ i : Fin q,
      s₁ * ((if i = c₁ then (1 : ℝ) else 0) - 1 / (q : ℝ)) =
      s₂ * ((if i = c₂ then (1 : ℝ) else 0) - 1 / (q : ℝ))) :
    s₁ = 0 ∧ s₂ = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 := heq c₁
  simp only [↓reduceIte, hne, zero_sub] at h1
  have hpos1 : 0 < 1 - (1 : ℝ) / (q : ℝ) := by
    rw [sub_pos, div_lt_one hqpos]; linarith
  have hpos2 : 0 < (1 : ℝ) / (q : ℝ) := by positivity
  have hlhs : 0 ≤ s₁ * (1 - (1 : ℝ) / (q : ℝ)) := mul_nonneg hs₁ hpos1.le
  have hrhs : s₂ * -(1 / (q : ℝ)) ≤ 0 := by nlinarith
  have hs1_0 : s₁ * (1 - (1 : ℝ) / (q : ℝ)) = 0 := by linarith
  have hs2_0 : s₂ * (1 / (q : ℝ)) = 0 := by linarith
  constructor
  · rcases mul_eq_zero.mp hs1_0 with h | h
    · exact h
    · linarith
  · rcases mul_eq_zero.mp hs2_0 with h | h
    · exact h
    · linarith

end Section4ColourRay

/-! ### Part 3: Section 5 (`main.tex` Lemma 5.1 `lem:slopes` & Proposition 5.2) -/

section Section5Slopes

/-- **Section 5 (`main.tex` line 476) Supporting-Hyperplane Upper Bound**:
    If `|F_hW - F_H| ≤ d` (`1`-Lipschitz), `F_0 ≥ F_H - g_H` (supporting hyperplane at `H`
    evaluated at `0`), and `|h * g_W - g_H| ≤ d` (gradient bound `‖g‖_∞ ≤ 1`), with `d ≤ h^2`,
    then `F_hW - F_0 ≤ h * g_W + 2 * h^2`. -/
theorem supporting_hyperplane_upper_bound {F_hW F_H F_0 g_H g_W h d : ℝ}
    (hlip : F_hW - F_H ≤ d)
    (hsupp : F_H - g_H ≤ F_0)
    (hgrad : g_H - h * g_W ≤ d)
    (hd : d ≤ h ^ 2) :
    F_hW - F_0 ≤ h * g_W + 2 * h ^ 2 := by
  linarith

/-- **Section 5 (`main.tex` lines 485–496) Supporting-Hyperplane Slope & Lower Bound**:
    At a differentiability point `H` within `h^4` of `h^2 U`:
    1. From `F(h^2 U) ≥ F(0) + h^2 / q` and `supporting_hyperplane_upper_bound` with `d ≤ h^4`,
       we obtain `g_U ≥ 1 / q - 2 * h^2` (for `h > 0`).
    2. From supporting hyperplane at `H` evaluated at `hU` (`F(hU) ≥ F(H) + h * g_U - g_H`)
       and `|F(H) - F(0)| ≤ normH`, `|g_H| ≤ normH`:
       `F(hU) - F(0) ≥ h * g_U - 2 * normH`. -/
theorem supporting_hyperplane_slope_lb {F_h2U F_H F_0 g_H g_U h q d : ℝ}
    (hh : 0 < h)
    (hjensen : F_0 + h ^ 2 / q ≤ F_h2U)
    (hlip : F_h2U - F_H ≤ d)
    (hsupp : F_H - g_H ≤ F_0)
    (hgrad : g_H - h ^ 2 * g_U ≤ d)
    (hd : d ≤ h ^ 4) :
    1 / q - 2 * h ^ 2 ≤ g_U := by
  have h1 : h ^ 2 / q ≤ h ^ 2 * g_U + 2 * h ^ 4 := by linarith
  have hh2 : 0 < h ^ 2 := by positivity
  have hmul : h ^ 2 * (1 / q - 2 * h ^ 2) ≤ h ^ 2 * g_U := by
    have : h ^ 2 * (1 / q) = h ^ 2 / q := by ring
    nlinarith
  exact le_of_mul_le_mul_left hmul hh2

theorem supporting_hyperplane_lower_bound {F_hU F_H F_0 g_H g_U h normH : ℝ}
    (hsupp : F_H + (h * g_U - g_H) ≤ F_hU)
    (hlip0 : F_0 - normH ≤ F_H)
    (hgH : g_H ≤ normH) :
    h * g_U - 2 * normH ≤ F_hU - F_0 := by
  linarith

/-- **Section 5 (`main.tex` lines 490, 505–507) Exact Slope Gap**:
    With `γ = (1 - θ) / q` and `α = γ + θ` (`q ≥ 2`, `0 < θ`):
    1. `γ < 1 / q`, and
    2. `2 * α - (α + γ) = θ`. -/
theorem lemma_5_1_slope_gap_theta {q θ : ℝ} (hq : 2 ≤ q) (hθ : 0 < θ) :
    let γ := (1 - θ) / q
    let α := γ + θ
    γ < 1 / q ∧ 2 * α - (α + γ) = θ := by
  intro γ α
  have hqpos : 0 < q := by linarith
  constructor
  · dsimp only [γ]
    rw [div_lt_div_iff_of_pos_right hqpos]
    linarith
  · dsimp only [α, γ]
    ring

end Section5Slopes

end SlabPercolation
