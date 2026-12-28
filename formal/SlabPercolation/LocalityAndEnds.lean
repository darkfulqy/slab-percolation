/-
  SlabPercolation/LocalityAndEnds.lean
  =============================================================================
  Zero-axiom formalization of Section 9 (Locality: patched Corollary 9.3
  induced-subgraph embedding on `ℤ^d / Γ` and Corollary 9.1 threshold locality)
  and Sections 10–11 (patched Lemma 10.1 `ℓ²`-summability ⇒ `a_z → 0`,
  Corollary 10.2 Chebyshev odds-ratio bounds `[1/q, 1]`, and test-function
  oscillation bound `≤ 1`).

  Contents:
    1. Concrete `ℓ¹` and `ℓ^∞` norms on `LatVertex d`:
       - `l1Norm_le_d_mul_linfNorm`: `‖v‖₁ ≤ d · ‖v‖_∞`
       - `cor_9_3_patched_injective`: `‖γ‖₁ > d(2kL + 1)` implies injectivity on `[-kL, kL]^d`
       - `cor_9_3_patched_induced_subgraph`: `‖γ‖₁ > d(2kL + 1)` rules out all spurious
         quotient edges between vertices in `[-kL, kL]^d` (induced-subgraph embedding!)
    2. `cor_9_1_threshold_locality`:
       two-sided local threshold bracketing implies `p_c(G_n) → p_c(𝕃^d)`
    3. Patched Lemma 10.1 (`ℓ²` summability ⇒ vanishing edge influence):
       - `lemma_10_1_l2_summable_tendsto_zero_pos` & `lemma_10_1_l2_summable_tendsto_zero_neg`
    4. Corollary 10.2 Chebyshev odds-ratio & test-function range:
       - `chebyshev_sum_ineq`: `∀ a b, 0 ≤ (u a - u b)(v a - v b) ⇒ (∑ u)(∑ v) ≤ q ∑ u v`
       - `cor_10_2_odds_ratio_bounds`: `1/q ≤ ((q⁻¹ ∑ u)(q⁻¹ ∑ v)) / (q⁻¹ ∑ u v) ≤ 1`
       - `cor_10_2_test_function_oscillation`: `X = 1_F (ω_e - r_p)` has `|X₁ - X₂| ≤ 1`
-/

import SlabPercolation.Basic
import SlabPercolation.InfiniteVolume
import Mathlib.Topology.Order.Basic

open scoped BigOperators
open Finset Real Filter Topology

namespace SlabPercolation

/-! ### Part 1: Section 9 — Patched Corollary 9.3 Induced-Subgraph Embedding -/

section LocalityGeometry

/-- `ℓ¹` norm on `LatVertex d = Fin d → ℤ`. -/
def l1Norm {d : ℕ} (v : LatVertex d) : ℕ :=
  ∑ i : Fin d, (v i).natAbs

/-- `ℓ^∞` norm on `LatVertex d = Fin d → ℤ`. -/
def linfNorm {d : ℕ} (v : LatVertex d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (v i).natAbs)

lemma natAbs_le_linfNorm {d : ℕ} (v : LatVertex d) (i : Fin d) :
    (v i).natAbs ≤ linfNorm v :=
  Finset.le_sup (f := fun j : Fin d => (v j).natAbs) (Finset.mem_univ i)

/-- **Norm Comparison**: `‖v‖₁ ≤ d · ‖v‖_∞` on `ℤ^d`. -/
theorem l1Norm_le_d_mul_linfNorm {d : ℕ} (v : LatVertex d) :
    l1Norm v ≤ d * linfNorm v := by
  unfold l1Norm
  calc
    ∑ i : Fin d, (v i).natAbs
      ≤ ∑ _i : Fin d, linfNorm v :=
          Finset.sum_le_sum (fun i _ => natAbs_le_linfNorm v i)
    _ = d * linfNorm v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Pointwise coordinate bound `∀ i, (v i).natAbs ≤ M` implies `l1Norm v ≤ d * M`. -/
lemma l1Norm_le_of_coord_le {d : ℕ} (v : LatVertex d) (M : ℕ)
    (h : ∀ i : Fin d, (v i).natAbs ≤ M) :
    l1Norm v ≤ d * M := by
  calc
    l1Norm v ≤ d * linfNorm v := l1Norm_le_d_mul_linfNorm v
    _ ≤ d * M := Nat.mul_le_mul_left d (Finset.sup_le (fun i _ => h i))

/-- **Patched Corollary 9.3 — Injectivity on `[-kL, kL]^d`**:
    If every nonzero period vector `γ ∈ Γ` satisfies `‖γ‖₁ > d (2kL + 1)`, then no two
    distinct vertices `u, w` with `‖u‖_∞ ≤ kL` and `‖w‖_∞ ≤ kL` differ by a vector in `Γ`. -/
theorem cor_9_3_patched_injective {d k L : ℕ} (Γ : Set (LatVertex d))
    (hmin : ∀ γ ∈ Γ, γ ≠ 0 → d * (2 * k * L + 1) < l1Norm γ)
    {u w : LatVertex d}
    (hu : ∀ i : Fin d, (u i).natAbs ≤ k * L)
    (hw : ∀ i : Fin d, (w i).natAbs ≤ k * L)
    (hdiff : (fun i => u i - w i) ∈ Γ) :
    u = w := by
  by_contra hne
  have hγ_ne : (fun i => u i - w i) ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hi : u i - w i = 0 := congrFun h0 i
    omega
  have hgt : d * (2 * k * L + 1) < l1Norm (fun i => u i - w i) := hmin _ hdiff hγ_ne
  have hle : l1Norm (fun i => u i - w i) ≤ d * (2 * k * L + 1) := by
    apply l1Norm_le_of_coord_le
    intro i
    have h1 := hu i
    have h2 := hw i
    have h2kl : 2 * k * L = 2 * (k * L) := by ring
    omega
  omega

/-- **Patched Corollary 9.3 — Induced-Subgraph Embedding (No Spurious Edges)**:
    Under the patched minimum-period threshold `∀ γ ∈ Γ \ {0}, ‖γ‖₁ > d (2kL + 1)`,
    if `u, w ∈ [-kL, kL]^d` and `u` is adjacent in `𝕃^d` to `w + γ` for some `γ ∈ Γ`,
    then `γ = 0` (so `u` and `w` are already adjacent in `𝕃^d`, with no extra quotient edges). -/
theorem cor_9_3_patched_induced_subgraph {d k L : ℕ} (Γ : Set (LatVertex d))
    (hmin : ∀ γ ∈ Γ, γ ≠ 0 → d * (2 * k * L + 1) < l1Norm γ)
    {u w γ : LatVertex d} (hγ : γ ∈ Γ)
    (hu : ∀ i : Fin d, (u i).natAbs ≤ k * L)
    (hw : ∀ i : Fin d, (w i).natAbs ≤ k * L)
    (hadj : latAdj u (fun i => w i + γ i)) :
    γ = 0 ∧ latAdj u w := by
  have hγ0 : γ = 0 := by
    by_contra hne
    have hgt : d * (2 * k * L + 1) < l1Norm γ := hmin γ hγ hne
    have hle : l1Norm γ ≤ d * (2 * k * L + 1) := by
      apply l1Norm_le_of_coord_le
      intro i
      rcases hadj with ⟨j, hrest, hdiff⟩
      have hu_i := hu i
      have hw_i := hw i
      have h2kl : 2 * k * L = 2 * (k * L) := by ring
      by_cases hij : i = j
      · subst hij
        dsimp only at hdiff
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hdiff
        rcases hdiff with hdiff | hdiff <;> omega
      · have heq := hrest i hij
        dsimp only at heq
        omega
    omega
  refine ⟨hγ0, ?_⟩
  subst hγ0
  simpa using hadj

/-- **Corollary 9.1 / 9.2 — Threshold Locality Limit**:
    If `p_n` is a sequence of percolation thresholds whose upper and lower local bounds match
    `p_c` (i.e., `∀ p > p_c, ∀ᶠ n, p_n ≤ p` and `∀ p < p_c, ∀ᶠ n, p ≤ p_n`), then `p_n → p_c`. -/
theorem cor_9_1_threshold_locality (p_seq : ℕ → ℝ) (p_c : ℝ)
    (hupper : ∀ p : ℝ, p_c < p → ∀ᶠ n in atTop, p_seq n ≤ p)
    (hlower : ∀ p : ℝ, p < p_c → ∀ᶠ n in atTop, p ≤ p_seq n) :
    Tendsto p_seq atTop (nhds p_c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu := hupper (p_c + ε / 2) (by linarith)
  have hl := hlower (p_c - ε / 2) (by linarith)
  rcases Filter.eventually_atTop.mp (hu.and hl) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LocalityGeometry

/-! ### Part 2: Patched Lemma 10.1 (`ℓ²` Summability ⇒ `a_z → 0`) -/

section Lemma10_1

/-- **Patched Lemma 10.1 — Positive Direction (`z → +∞`)**:
    Uniform `ℓ²` summability `∀ N, ∑_{n=0}^{N-1} a(n)² ≤ C` implies `a(n) → 0` as `n → ∞`,
    confirming that the patched `ℓ²` statement of Lemma 10.1 suffices for all downstream limits. -/
theorem lemma_10_1_l2_tendsto_zero_nat (a : ℕ → ℝ) (C : ℝ)
    (hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, (a n) ^ 2 ≤ C) :
    Tendsto a atTop (nhds 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (a n) ^ 2 := fun n => sq_nonneg (a n)
  have hsum_le : ∀ s : Finset ℕ, ∑ n ∈ s, (a n) ^ 2 ≤ C := by
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.range N :=
      ⟨s.sup id + 1, fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN (fun n _ _ => hnonneg n)) (hbound N)
  have hsummable : Summable (fun n : ℕ => (a n) ^ 2) := summable_of_sum_le hnonneg hsum_le
  have hsq_zero : Tendsto (fun n : ℕ => (a n) ^ 2) atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq_zero ⊢
  intro ε hε
  rcases hsq_zero (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (a n))] at hlt
  rw [Real.dist_eq, sub_zero]
  have habs_sq : |a n| ^ 2 < ε ^ 2 := by simpa [sq_abs] using hlt
  nlinarith [abs_nonneg (a n)]

/-- **Patched Lemma 10.1 — Two-Sided Integer Sequence (`|z| → ∞`)**:
    If `∀ N, ∑_{z ∈ [-N, N]} a(z)² ≤ C`, then both `a(n) → 0` and `a(-n) → 0` as `n → ∞`. -/
theorem lemma_10_1_l2_tendsto_zero_int (a : ℤ → ℝ) (C : ℝ)
    (hbound : ∀ N : ℕ, ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a z) ^ 2 ≤ C) :
    Tendsto (fun n : ℕ => a (n : ℤ)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => a (-(n : ℤ))) atTop (nhds 0) := by
  constructor
  · apply lemma_10_1_l2_tendsto_zero_nat (fun n : ℕ => a (n : ℤ)) C
    intro N
    have hsub : (Finset.range N).image (fun n : ℕ => (n : ℤ)) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      omega
    calc
      ∑ n ∈ Finset.range N, (a (n : ℤ)) ^ 2
        = ∑ z ∈ (Finset.range N).image (fun n : ℕ => (n : ℤ)), (a z) ^ 2 := by
            rw [Finset.sum_image]
            intro x _ y _ hxy; exact Int.ofNat.inj hxy
      _ ≤ ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a z) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ C := hbound N
  · apply lemma_10_1_l2_tendsto_zero_nat (fun n : ℕ => a (-(n : ℤ))) C
    intro N
    have hsub : (Finset.range N).image (fun n : ℕ => -(n : ℤ)) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      omega
    calc
      ∑ n ∈ Finset.range N, (a (-(n : ℤ))) ^ 2
        = ∑ z ∈ (Finset.range N).image (fun n : ℕ => -(n : ℤ)), (a z) ^ 2 := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            have : (x : ℤ) = (y : ℤ) := neg_inj.mp hxy
            exact Int.ofNat.inj this
      _ ≤ ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (a z) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ C := hbound N

end Lemma10_1

/-! ### Part 3: Corollary 10.2 Chebyshev Odds-Ratio & Test-Function Range -/

section Corollary10_2

/-- **Chebyshev's Sum Inequality** on `Fin q`:
    if `u, v : Fin q → ℝ` are similarly ordered (`∀ a b, 0 ≤ (u a - u b) * (v a - v b)`),
    then `(∑ a, u a) * (∑ b, v b) ≤ q * ∑ a, u a * v a`. -/
theorem chebyshev_sum_ineq {q : ℕ} (u v : Fin q → ℝ)
    (hord : ∀ a b : Fin q, 0 ≤ (u a - u b) * (v a - v b)) :
    (∑ a : Fin q, u a) * (∑ b : Fin q, v b) ≤ (q : ℝ) * ∑ a : Fin q, u a * v a := by
  have hnonneg : 0 ≤ ∑ a : Fin q, ∑ b : Fin q, (u a - u b) * (v a - v b) :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hord a b))
  have hexpand :
      (∑ a : Fin q, ∑ b : Fin q, (u a - u b) * (v a - v b)) =
      2 * ((q : ℝ) * (∑ a : Fin q, u a * v a) - (∑ a : Fin q, u a) * (∑ b : Fin q, v b)) := by
    have hpt : ∀ a b : Fin q,
        (u a - u b) * (v a - v b) = u a * v a - u a * v b - u b * v a + u b * v b := by
      intro a b; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
             ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- **Corollary 10.2 Odds-Ratio Bounds `[1/q, 1]`**:
    For `q ≥ 1` and similarly ordered positive weights `u, v : Fin q → ℝ`,
    `1/q ≤ ((q⁻¹ ∑ u) * (q⁻¹ ∑ v)) / (q⁻¹ ∑ u v) ≤ 1`. -/
theorem cor_10_2_odds_ratio_bounds {q : ℕ} (hq : 0 < q) (u v : Fin q → ℝ)
    (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a)
    (hord : ∀ a b : Fin q, 0 ≤ (u a - u b) * (v a - v b)) :
    let w_u := (q : ℝ)⁻¹ * ∑ a : Fin q, u a
    let w_v := (q : ℝ)⁻¹ * ∑ a : Fin q, v a
    let w_uv := (q : ℝ)⁻¹ * ∑ a : Fin q, u a * v a
    1 / (q : ℝ) ≤ (w_u * w_v) / w_uv ∧ (w_u * w_v) / w_uv ≤ 1 := by
  intro w_u w_v w_uv
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hfin0 : Fin q := ⟨0, hq⟩
  have hsum_uv_pos : 0 < ∑ a : Fin q, u a * v a :=
    lt_of_lt_of_le (mul_pos (hu hfin0) (hv hfin0))
      (Finset.single_le_sum (f := fun a => u a * v a)
        (fun a _ => mul_nonneg (hu a).le (hv a).le) (Finset.mem_univ hfin0))
  have hw_uv_pos : 0 < w_uv := mul_pos (inv_pos.mpr hqpos) hsum_uv_pos
  -- Upper bound ≤ 1 follows from Chebyshev's sum inequality
  have hub : (w_u * w_v) / w_uv ≤ 1 := by
    rw [div_le_one hw_uv_pos]
    have hcheb := chebyshev_sum_ineq u v hord
    dsimp [w_u, w_v, w_uv]
    have hsimp : (q : ℝ)⁻¹ * (∑ a : Fin q, u a) * ((q : ℝ)⁻¹ * ∑ a : Fin q, v a) ≤
        (q : ℝ)⁻¹ * ∑ a : Fin q, u a * v a := by
      have hmul := mul_le_mul_of_nonneg_left hcheb (sq_nonneg ((q : ℝ)⁻¹))
      have hL : (q : ℝ)⁻¹ ^ 2 * ((∑ a : Fin q, u a) * ∑ b : Fin q, v b) =
          (q : ℝ)⁻¹ * (∑ a : Fin q, u a) * ((q : ℝ)⁻¹ * ∑ a : Fin q, v a) := by ring
      have hR : (q : ℝ)⁻¹ ^ 2 * ((q : ℝ) * ∑ a : Fin q, u a * v a) =
          (q : ℝ)⁻¹ * ∑ a : Fin q, u a * v a := by field_simp [hqpos.ne']
      linarith
    exact hsimp
  -- Lower bound 1/q ≤ (w_u * w_v) / w_uv follows from ∑ u_a v_a ≤ (∑ u_a)(∑ v_b)
  have hlb : 1 / (q : ℝ) ≤ (w_u * w_v) / w_uv := by
    rw [div_le_div_iff₀ hqpos hw_uv_pos]
    dsimp [w_u, w_v, w_uv]
    have hprod : ∑ a : Fin q, u a * v a ≤ (∑ a : Fin q, u a) * (∑ b : Fin q, v b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (f := fun b => u a * v b)
        (fun b _ => mul_nonneg (hu a).le (hv b).le) (Finset.mem_univ a)
    have hmul := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hqpos.le)
    have hR : (q : ℝ)⁻¹ * ((∑ a : Fin q, u a) * ∑ b : Fin q, v b) =
        (q : ℝ)⁻¹ * (∑ a : Fin q, u a) * ((q : ℝ)⁻¹ * ∑ a : Fin q, v a) * (q : ℝ) := by
      field_simp [hqpos.ne']
    linarith
  exact ⟨hlb, hub⟩

/-- **Corollary 10.2 Test-Function Oscillation Bound**:
    For `r_p ∈ [0, 1]` and `X(F, ω) = 1_F · (ω - r_p)` taking values in `{-r_p, 0, 1 - r_p}`,
    every value lies in `[-r_p, 1 - r_p]`, so any two values differ by at most `1`. -/
theorem cor_10_2_test_function_oscillation (r_p : ℝ) (hr0 : 0 ≤ r_p) (hr1 : r_p ≤ 1)
    (F₁ F₂ ω₁ ω₂ : Bool) :
    let X := fun (F ω : Bool) => (if F then (1 : ℝ) else 0) * ((if ω then (1 : ℝ) else 0) - r_p)
    |X F₁ ω₁ - X F₂ ω₂| ≤ 1 := by
  intro X
  have hrange : ∀ F ω : Bool, -r_p ≤ X F ω ∧ X F ω ≤ 1 - r_p := by
    intro F ω
    cases F <;> cases ω <;> dsimp [X] <;> constructor <;> linarith
  have ⟨h1l, h1u⟩ := hrange F₁ ω₁
  have ⟨h2l, h2u⟩ := hrange F₂ ω₂
  rw [abs_le]
  constructor <;> linarith

end Corollary10_2

end SlabPercolation
