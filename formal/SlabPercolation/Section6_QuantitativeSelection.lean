/-
  SlabPercolation/Section6_QuantitativeSelection.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of Section 6.2
  (`three.tex` Proposition 6.2 `prop:local-column` — Quantitative Colour Selection
  & Zero-Mode Variance Averaging on the 3D Finite Torus):

  1. `centeredInd_inner`:
     For `X c i = (if i = c then 1 else 0) - 1 / q`,
     `∑ i, X c i * X c' i = (if c = c' then 1 else 0) - 1 / q`.
  2. `nearly_uniform_colour_bounds` & `nearly_uniform_inner_bound`:
     (`three.tex` lines 162–170) If a conditional colour law `μ : FinDist (Fin q)`
     has pairwise ratios `μ.p c ≤ M * μ.p c'` (`M ≥ 1`), then
     `1 / (q * M) ≤ μ.p c ≤ M / q`, and `|∑ c', μ.p c' * ⟨X c, X c'⟩| ≤ (M - 1) / q`.
  3. `zero_mode_box_averaging_exists` & `zero_mode_3d_torus_scaling`:
     (`three.tex` lines 175–187, `\eqref{eq:zeromode}`)
     From average variance bound `≤ N / (2 * δ * A)` over a finite perturbation grid,
     extracts a perturbation `h₀` achieving `∑_i V_i(h₀) ≤ N / (2 * δ * A)`; for
     `N ≤ 7 * m * q`, `δ = m⁻³`, `A ≥ m⁶`, gives `(7 * q / 2) * m⁻²` and potential
     sup-norm `≤ 7 * m⁻²`.
  4. `simplex_norm_sq_identity` & `simplex_vertex_stability_l1`:
     (`three.tex` lines 204–212) Exact algebraic identity on the simplex with vertices
     `v_c = θ (e_c - q⁻¹ 1)`:
     `(1 - 1 / q) * θ^2 - ‖∑ c, t_c v_c‖_2^2 = θ^2 * (1 - ∑ c, t_c^2)`,
     and quantitative stability: if `t_c ≥ 0`, `∑ t_c = 1`, and `1 - ∑ t_c^2 ≤ η`,
     there exists a vertex `c*` with `1 - t_{c*} ≤ η` and `∑_{c ≠ c*} t_c ≤ η`.
  5. `single_level_inner_stability`:
     (`three.tex` lines 216–222) Exact identity
     `⟨∑ c, s_c v_c, v_{c*}⟩ = (1 - 1 / q) * θ^2 - θ^2 * (1 - s_{c*})`,
     so `⟨w, v_{c*}⟩ ≥ (1 - 1 / q) * θ^2 - δ` forces `1 - s_{c*} ≤ δ / θ^2`.
  6. `consecutive_window_mean_diff`:
     (`three.tex` line 213) Consecutive `k`-window averages of a `[-1, 1]`-bounded
     sequence differ by at most `2 / k`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy

open scoped BigOperators
open Finset Real

namespace SlabPercolation

section Section6QuantitativeSelection

/-- Centered Potts colour indicator `X_c = e_c - q⁻¹ 1` (`three.tex` line 124). -/
noncomputable def centeredInd (q : ℕ) (c : Fin q) : Fin q → ℝ :=
  fun i => (if i = c then (1 : ℝ) else 0) - (1 : ℝ) / (q : ℝ)

/-- Exact inner product `⟨X_c, X_{c'}⟩ = 1_{c = c'} - 1 / q`. -/
theorem centeredInd_inner {q : ℕ} (hq : 0 < q) (c c' : Fin q) :
    ∑ i : Fin q, centeredInd q c i * centeredInd q c' i =
      (if c = c' then (1 : ℝ) else 0) - (1 : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold centeredInd
  have hexp : ∀ i : Fin q,
      ((if i = c then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
      ((if i = c' then (1 : ℝ) else 0) - 1 / (q : ℝ)) =
      (if i = c then (1 : ℝ) else 0) * (if i = c' then (1 : ℝ) else 0) -
      (1 / (q : ℝ)) * (if i = c then (1 : ℝ) else 0) -
      (1 / (q : ℝ)) * (if i = c' then (1 : ℝ) else 0) +
      (1 / (q : ℝ)) ^ 2 := fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : Fin q, (if i = c then (1 : ℝ) else 0) = 1 := by simp
  have h2 : ∑ i : Fin q, (if i = c' then (1 : ℝ) else 0) = 1 := by simp
  have h3 : ∑ i : Fin q, (if i = c then (1 : ℝ) else 0) * (if i = c' then (1 : ℝ) else 0) =
      if c = c' then (1 : ℝ) else 0 := by
    have hprod : ∀ i : Fin q,
        (if i = c then (1 : ℝ) else 0) * (if i = c' then (1 : ℝ) else 0) =
        if i = c then (if c = c' then (1 : ℝ) else 0) else 0 := by
      intro i
      by_cases hi : i = c
      · subst hi; by_cases hcc : i = c' <;> simp [hcc]
      · simp [hi]
    simp_rw [hprod]
    simp
  have h4 : ∑ _i : Fin q, ((1 : ℝ) / (q : ℝ)) ^ 2 = 1 / (q : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hqpos.ne']
  rw [h1, h2, h3, h4]
  ring

/-- **Nearly Uniform Conditional Colour Law Bounds (`three.tex` lines 166–167)**:
    If `μ : FinDist (Fin q)` (`q ≥ 1`) satisfies `μ.p c ≤ M * μ.p c'` for all `c, c'` (`M ≥ 1`),
    then `1 / (q * M) ≤ μ.p c ≤ M / q` for every `c : Fin q`. -/
theorem nearly_uniform_colour_bounds {q : ℕ} (hq : 0 < q) (μ : FinDist (Fin q))
    {M : ℝ} (hM : 1 ≤ M) (hratio : ∀ c c' : Fin q, μ.p c ≤ M * μ.p c') (c : Fin q) :
    1 / ((q : ℝ) * M) ≤ μ.p c ∧ μ.p c ≤ M / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMpos : 0 < M := by linarith
  have hqM : 0 < (q : ℝ) * M := mul_pos hqpos hMpos
  constructor
  · rw [div_le_iff₀ hqM]
    have hsum : ∑ c' : Fin q, μ.p c' ≤ ∑ _c' : Fin q, M * μ.p c :=
      Finset.sum_le_sum fun c' _ => hratio c' c
    rw [μ.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  · rw [le_div_iff₀ hqpos]
    have hsum : ∑ _c' : Fin q, μ.p c ≤ ∑ c' : Fin q, M * μ.p c' :=
      Finset.sum_le_sum fun c' _ => hratio c c'
    rw [← Finset.mul_sum, μ.sum_eq_one, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith

/-- **Nearly Uniform Inner-Product Error Bound (`three.tex` lines 168–170)**:
    Under the ratio hypothesis `μ.p c' ≤ M * μ.p c''` (`M ≥ 1`), for every fixed `c : Fin q`,
    `|∑ c', μ.p c' * ⟨X_c, X_{c'}⟩| ≤ (M - 1) / q`. -/
theorem nearly_uniform_inner_bound {q : ℕ} (hq : 0 < q) (μ : FinDist (Fin q))
    {M : ℝ} (hM : 1 ≤ M) (hratio : ∀ c₁ c₂ : Fin q, μ.p c₁ ≤ M * μ.p c₂) (c : Fin q) :
    |∑ c' : Fin q, μ.p c' * (∑ i : Fin q, centeredInd q c i * centeredInd q c' i)| ≤
      (M - 1) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMpos : 0 < M := by linarith
  have heq : ∑ c' : Fin q, μ.p c' * (∑ i : Fin q, centeredInd q c i * centeredInd q c' i) =
      μ.p c - 1 / (q : ℝ) := by
    simp_rw [centeredInd_inner hq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_eq_one,
      one_mul]
    congr 1
    have h1 : ∀ c' : Fin q, μ.p c' * (if c = c' then (1 : ℝ) else 0) =
        if c' = c then μ.p c else 0 := by
      intro c'
      by_cases h : c' = c
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [h1]
    simp
  rw [heq, abs_le]
  have ⟨hlo, hhi⟩ := nearly_uniform_colour_bounds hq μ hM hratio c
  constructor
  · have hstep : -(M - 1) / (q : ℝ) ≤ 1 / ((q : ℝ) * M) - 1 / (q : ℝ) := by
      have hdiff : 1 / ((q : ℝ) * M) - 1 / (q : ℝ) - (-(M - 1) / (q : ℝ)) =
          (M - 1) ^ 2 / ((q : ℝ) * M) := by
        field_simp [hqpos.ne', hMpos.ne']
        ring
      have hnn : 0 ≤ (M - 1) ^ 2 / ((q : ℝ) * M) := by positivity
      linarith
    have hneg : -((M - 1) / (q : ℝ)) = -(M - 1) / (q : ℝ) := by ring
    linarith
  · have hdiff : M / (q : ℝ) - 1 / (q : ℝ) = (M - 1) / (q : ℝ) := by ring
    linarith

/-- **Zero-Mode Perturbation Averaging Existence (`three.tex` lines 175–187, `\eqref{eq:zeromode}`)**:
    If the average over a finite distribution `ν : FinDist H` of a nonnegative total variance
    `V : H → ℝ` is at most `B`, then there exists `h₀ : H` (in the support of `ν`) with
    `V h₀ ≤ B`. -/
theorem zero_mode_averaging_exists {H : Type*} [Fintype H] (ν : FinDist H)
    (V : H → ℝ) {B : ℝ} (havg : ν.expect V ≤ B) :
    ∃ h₀ : H, ν.p h₀ ≠ 0 ∧ V h₀ ≤ B := by
  by_contra hall
  push Not at hall
  have hgt : B < ν.expect V := by
    have hpos_ex : ∃ h : H, ν.p h ≠ 0 := by
      by_contra h0
      push Not at h0
      have := ν.sum_eq_one
      simp [h0] at this
    rcases hpos_ex with ⟨h₁, hh₁⟩
    have hB : B = ∑ h : H, ν.p h * B := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
    rw [hB]
    unfold FinDist.expect
    refine Finset.sum_lt_sum (fun h _ => ?_) ⟨h₁, Finset.mem_univ h₁, ?_⟩
    · by_cases hh : ν.p h = 0
      · simp [hh]
      · exact mul_le_mul_of_nonneg_left (hall h hh).le (ν.nonneg h)
    · exact mul_lt_mul_of_pos_left (hall h₁ hh₁) (lt_of_le_of_ne (ν.nonneg h₁) (Ne.symm hh₁))
  linarith

/-- **3D Torus Zero-Mode Variance Scaling (`three.tex` lines 178–186)**:
    With `N ≤ 7 * m * q` coordinates, box half-width `δ = m⁻³`, and torus area `A ≥ m⁶`
    (`m ≥ 1`, `q ≥ 1`):
    1. `N / (2 * δ * A) ≤ (7 * q / 2) * m⁻²`, and
    2. `7 * m * δ = 7 * m⁻²` (sup-norm of added linear column potential). -/
theorem zero_mode_3d_torus_scaling {m q N A : ℝ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (hN : N ≤ 7 * m * q) (hA : m ^ 6 ≤ A) :
    let δ : ℝ := m⁻¹ ^ 3
    N / (2 * δ * A) ≤ (7 * q / 2) * (m⁻¹ ^ 2) ∧
    7 * m * δ = 7 * (m⁻¹ ^ 2) := by
  intro δ
  have hmpos : 0 < m := by linarith
  have hδpos : 0 < δ := by positivity
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA
  constructor
  · have hden_lb : 2 * m ^ 3 ≤ 2 * δ * A := by
      have h1 : δ * m ^ 6 = m ^ 3 := by
        dsimp only [δ]
        field_simp [hmpos.ne']
      nlinarith
    have hden_pos : 0 < 2 * δ * A := by positivity
    calc
      N / (2 * δ * A) ≤ (7 * m * q) / (2 * m ^ 3) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have h1 : N * (2 * m ^ 3) ≤ (7 * m * q) * (2 * m ^ 3) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : (7 * m * q) * (2 * m ^ 3) ≤ (7 * m * q) * (2 * δ * A) :=
          mul_le_mul_of_nonneg_left hden_lb (by positivity)
        linarith
      _ = (7 * q / 2) * (m⁻¹ ^ 2) := by
        field_simp [hmpos.ne']
  · dsimp only [δ]
    field_simp [hmpos.ne']

/-- Simplex vertex `v_c = θ (e_c - q⁻¹ 1)` (`three.tex` line 201). -/
noncomputable def simplexVertex (q : ℕ) (θ : ℝ) (c : Fin q) : Fin q → ℝ :=
  fun i => θ * centeredInd q c i

/-- **Exact Simplex Norm-Squared Identity (`three.tex` lines 206–208)**:
    For any `q ≥ 1`, `θ : ℝ`, and `t : Fin q → ℝ` with `∑ c, t c = 1`:
    `(1 - 1 / q) * θ^2 - ∑ i, (∑ c, t c * v_c i)^2 = θ^2 * (1 - ∑ c, (t c)^2)`. -/
theorem simplex_norm_sq_identity {q : ℕ} (hq : 0 < q) (θ : ℝ)
    (t : Fin q → ℝ) (ht : ∑ c : Fin q, t c = 1) :
    (1 - (1 : ℝ) / (q : ℝ)) * θ ^ 2 -
      ∑ i : Fin q, (∑ c : Fin q, t c * simplexVertex q θ c i) ^ 2 =
      θ ^ 2 * (1 - ∑ c : Fin q, (t c) ^ 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- First simplify the i-th coordinate ∑ c, t c * v_c i = θ * (t i - 1 / q)
  have hcoord : ∀ i : Fin q,
      ∑ c : Fin q, t c * simplexVertex q θ c i = θ * (t i - 1 / (q : ℝ)) := by
    intro i
    unfold simplexVertex centeredInd
    have hterm : ∀ c : Fin q,
        t c * (θ * ((if i = c then (1 : ℝ) else 0) - 1 / (q : ℝ))) =
        θ * ((if c = i then t i else 0) - (1 / (q : ℝ)) * t c) := by
      intro c
      by_cases h : c = i
      · subst h; simp; ring
      · simp [h, Ne.symm h]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  simp_rw [hcoord]
  have hsq : ∑ i : Fin q, (θ * (t i - 1 / (q : ℝ))) ^ 2 =
      θ ^ 2 * ((∑ i : Fin q, (t i) ^ 2) - 1 / (q : ℝ)) := by
    have h1 : ∀ i : Fin q, (θ * (t i - 1 / (q : ℝ))) ^ 2 =
        θ ^ 2 * ((t i) ^ 2 - (2 / (q : ℝ)) * t i + (1 / (q : ℝ)) ^ 2) := fun i => by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ht]
    have hconst : ∑ _i : Fin q, ((1 : ℝ) / (q : ℝ)) ^ 2 = 1 / (q : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hqpos.ne']
    rw [hconst]
    ring
  rw [hsq]
  ring

/-- **Quantitative Simplex Vertex Stability (`three.tex` lines 206–212)**:
    If `t : Fin q → ℝ` (`q ≥ 1`) satisfies `t c ≥ 0`, `∑ c, t c = 1`, and
    `1 - ∑ c, (t c)^2 ≤ η`, then there exists a colour `c* : Fin q` such that
    `1 - t c* ≤ η` and `∑ c ∈ Finset.univ.erase c*, t c ≤ η`. -/
theorem simplex_vertex_stability_l1 {q : ℕ} (hq : 0 < q)
    (t : Fin q → ℝ) (ht0 : ∀ c : Fin q, 0 ≤ t c) (ht1 : ∑ c : Fin q, t c = 1)
    {η : ℝ} (hη : 1 - ∑ c : Fin q, (t c) ^ 2 ≤ η) :
    ∃ c_star : Fin q,
      1 - t c_star ≤ η ∧
      ∑ c ∈ Finset.univ.erase c_star, t c ≤ η := by
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  rcases Finset.exists_max_image Finset.univ t hne with ⟨c_star, _, hmax⟩
  have hsq_le : ∑ c : Fin q, (t c) ^ 2 ≤ t c_star := by
    calc
      ∑ c : Fin q, (t c) ^ 2 ≤ ∑ c : Fin q, t c * t c_star := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hle := hmax c (Finset.mem_univ c)
        have hnn := ht0 c
        nlinarith
      _ = t c_star := by rw [← Finset.sum_mul, ht1, one_mul]
  have h1 : 1 - t c_star ≤ η := by linarith
  have h2 : ∑ c ∈ Finset.univ.erase c_star, t c = 1 - t c_star := by
    have := Finset.add_sum_erase Finset.univ t (Finset.mem_univ c_star)
    linarith
  exact ⟨c_star, h1, by linarith⟩

/-- **Single-Level Inner-Product Stability (`three.tex` lines 216–222)**:
    For any simplex point `w = ∑ c, s_c v_c` (`∑ s_c = 1`) and vertex `v_{c*}`:
    `∑ i, w i * v_{c*} i = (1 - 1 / q) * θ^2 - θ^2 * (1 - s_{c*})`.
    Consequently, if `θ > 0` and `∑ i, w i * v_{c*} i ≥ (1 - 1 / q) * θ^2 - δ`,
    then `1 - s_{c*} ≤ δ / θ^2`. -/
theorem single_level_inner_identity {q : ℕ} (hq : 0 < q) (θ : ℝ)
    (s : Fin q → ℝ) (hs : ∑ c : Fin q, s c = 1) (c_star : Fin q) :
    ∑ i : Fin q, (∑ c : Fin q, s c * simplexVertex q θ c i) * simplexVertex q θ c_star i =
      (1 - (1 : ℝ) / (q : ℝ)) * θ ^ 2 - θ ^ 2 * (1 - s c_star) := by
  have hswap :
      ∑ i : Fin q, (∑ c : Fin q, s c * simplexVertex q θ c i) * simplexVertex q θ c_star i =
      ∑ c : Fin q, s c * (θ ^ 2 * ∑ i : Fin q, centeredInd q c i * centeredInd q c_star i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold simplexVertex
    ring
  rw [hswap]
  simp_rw [centeredInd_inner hq]
  have hterm : ∀ c : Fin q,
      s c * (θ ^ 2 * ((if c = c_star then (1 : ℝ) else 0) - 1 / (q : ℝ))) =
      θ ^ 2 * (if c = c_star then s c_star else 0) - (θ ^ 2 / (q : ℝ)) * s c := by
    intro c
    by_cases h : c = c_star
    · subst h; simp; ring
    · simp [h]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  ring

theorem single_level_inner_stability {q : ℕ} (hq : 0 < q) {θ δ : ℝ} (hθ : 0 < θ)
    (s : Fin q → ℝ) (hs : ∑ c : Fin q, s c = 1) (c_star : Fin q)
    (hinner : (1 - (1 : ℝ) / (q : ℝ)) * θ ^ 2 - δ ≤
      ∑ i : Fin q, (∑ c : Fin q, s c * simplexVertex q θ c i) * simplexVertex q θ c_star i) :
    1 - s c_star ≤ δ / θ ^ 2 := by
  rw [single_level_inner_identity hq θ s hs c_star] at hinner
  rw [le_div_iff₀ (by positivity : 0 < θ ^ 2)]
  linarith

/-- **Consecutive Window Mean Shift Bound (`three.tex` line 213)**:
    For any sequence `a : ℕ → ℝ` with `|a n| ≤ 1` for all `n` and any window length `k ≥ 1`,
    consecutive `k`-window averages differ by at most `2 / k`. -/
theorem consecutive_window_mean_diff (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    |(∑ j ∈ Finset.range k, a (m + 1 + j)) / (k : ℝ) -
     (∑ j ∈ Finset.range k, a (m + j)) / (k : ℝ)| ≤ 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have htele :
      (∑ j ∈ Finset.range k, a (m + 1 + j)) - (∑ j ∈ Finset.range k, a (m + j)) =
      a (m + k) - a m := by
    have h1 : ∑ j ∈ Finset.range (k + 1), a (m + j) =
        (∑ j ∈ Finset.range k, a (m + j)) + a (m + k) := Finset.sum_range_succ _ k
    have h2 : ∑ j ∈ Finset.range (k + 1), a (m + j) =
        a m + ∑ j ∈ Finset.range k, a (m + 1 + j) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      have hshift : ∀ j : ℕ, a (m + (j + 1)) = a (m + 1 + j) := fun j => by congr 1; omega
      simp_rw [hshift]
      ring
    linarith
  rw [← sub_div, htele, abs_div, abs_of_pos hkpos]
  rw [div_le_div_iff_of_pos_right hkpos]
  have htri := abs_sub (a (m + k)) (a m)
  linarith [ha (m + k), ha m]

end Section6QuantitativeSelection

end SlabPercolation
