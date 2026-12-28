import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Proposition 6.2 simplex squared-norm identity:
    `ρ - ∑_c (θ (t_c - q⁻¹))² = θ² (1 - ∑_c t_c²)` for `∑ t_c = 1`. -/
theorem prop_6_2_simplex_norm_identity {q : ℕ} (hq : 0 < q) (θ : ℝ)
    (t : Fin q → ℝ) (ht : ∑ c : Fin q, t c = 1) :
    (1 - (q : ℝ)⁻¹) * θ ^ 2 - ∑ c : Fin q, (θ * (t c - (q : ℝ)⁻¹)) ^ 2 =
      θ ^ 2 * (1 - ∑ c : Fin q, (t c) ^ 2) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsum :
      ∑ c : Fin q, (θ * (t c - (q : ℝ)⁻¹)) ^ 2 =
        θ ^ 2 * (∑ c : Fin q, (t c) ^ 2 - 2 * (q : ℝ)⁻¹ * (∑ c : Fin q, t c) +
          ∑ _c : Fin q, ((q : ℝ)⁻¹) ^ 2) := by
    have hterm : ∀ c : Fin q,
        (θ * (t c - (q : ℝ)⁻¹)) ^ 2 =
          θ ^ 2 * ((t c) ^ 2 - 2 * (q : ℝ)⁻¹ * t c + ((q : ℝ)⁻¹) ^ 2) := by
      intro c; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
             ← Finset.mul_sum]
  rw [hsum, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqne]
  ring

/-- Lemma 7.1 convex + sup-norm Lipschitz upper bound on `P(V_0) - P(0)`. -/
theorem lemma_7_1_convex_lip_step (PV0 PV P0 EV0 normDiff u ρ ε : ℝ)
    (hconv : PV - P0 ≤ EV0 + normDiff)
    (hlip : PV0 - PV ≤ normDiff)
    (hEV0 : EV0 ≤ -(u * (ρ - ε))) :
    PV0 - P0 ≤ -(u * (ρ - ε)) + 2 * normDiff := by
  linarith

/-- Lemma 7.2 entropy-inequality division step:
    from `-u c_q A · B ≤ 6 h A - u A (c_q θ² - ε)` deduce
    `B ≥ θ² - ε / c_q - 6 h / (u c_q)`. -/
theorem lemma_7_2_transfer_algebra (u cq A B h θ ε : ℝ)
    (hu : 0 < u) (hcq : 0 < cq) (hA : 0 < A)
    (hEnt : -(u * cq * A * B) ≤ 6 * h * A - u * A * (cq * θ ^ 2 - ε)) :
    θ ^ 2 - ε / cq - 6 * h / (u * cq) ≤ B := by
  have hucqA : 0 < u * cq * A := mul_pos (mul_pos hu hcq) hA
  have hrearr : u * A * (cq * θ ^ 2 - ε) - 6 * h * A ≤ u * cq * A * B := by linarith
  have hdiv : (u * A * (cq * θ ^ 2 - ε) - 6 * h * A) / (u * cq * A) ≤ B := by
    rw [div_le_iff₀ hucqA]
    linarith
  have hsimp : (u * A * (cq * θ ^ 2 - ε) - 6 * h * A) / (u * cq * A) =
      θ ^ 2 - ε / cq - 6 * h / (u * cq) := by
    field_simp [hu.ne', hcq.ne', hA.ne']
  linarith

/-- Proposition 7.3 even-multiplier existence:
    for any integers `1 ≤ s ≤ M`, `k_t = 2 * ⌈M / (2s)⌉` satisfies
    `M ≤ k_t * s ≤ 3 * M` (expressed cleanly in `ℕ` with `k_t = 2 * ((M + 2*s - 1) / (2*s))`). -/
theorem prop_7_3_even_multiplier (s M : ℕ) (hs : 1 ≤ s) (hsM : s ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ M ≤ (2 * k) * s ∧ (2 * k) * s ≤ 3 * M := by
  let q := (M + 2 * s - 1) / (2 * s)
  refine ⟨q, ?_, ?_, ?_⟩
  · have h1 : 2 * s ≤ M + 2 * s - 1 := by omega
    exact Nat.div_pos h1 (by omega)
  · have hdiv : 2 * s * q + (M + 2 * s - 1) % (2 * s) = M + 2 * s - 1 :=
      Nat.div_add_mod (M + 2 * s - 1) (2 * s)
    have hmod : (M + 2 * s - 1) % (2 * s) < 2 * s := Nat.mod_lt _ (by omega)
    have hcomm : 2 * q * s = 2 * s * q := by ring
    omega
  · have hmul : 2 * s * q ≤ M + 2 * s - 1 := Nat.mul_div_le (M + 2 * s - 1) (2 * s)
    have hcomm : 2 * q * s = 2 * s * q := by ring
    omega

/-- Proposition 7.3 area-quartering bound for `s > m³`:
    for any `s ≥ s' > 0` and integer `n ≥ 1` with `s ≤ (n + 1) s'`,
    `(n s' / s)² ≥ 1/4`. -/
theorem prop_7_3_area_quarter (s s' : ℝ) (n : ℕ)
    (hs : 0 < s) (_hs' : 0 < s') (hn : 1 ≤ n)
    (hcov : s ≤ ((n : ℝ) + 1) * s') :
    (1 : ℝ) / 4 ≤ ((n : ℝ) * s' / s) ^ 2 := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : (1 : ℝ) / 2 ≤ (n : ℝ) * s' / s := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs]
    have : s ≤ 2 * (n : ℝ) * s' := by nlinarith
    linarith
  nlinarith

end SlabPercolation
