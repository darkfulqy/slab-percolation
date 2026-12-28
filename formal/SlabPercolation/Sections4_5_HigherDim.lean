import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Proposition 4.2, Eq. (4.3): ordered rays `s (e_c - q⁻¹ 1)` for distinct
    colours intersect only at zero. -/
theorem ordered_rays_disjoint {q : ℕ} (hq : 2 ≤ q) {c₁ c₂ : Fin q} (hne : c₁ ≠ c₂)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (heq : ∀ c : Fin q,
      s₁ * ((if c = c₁ then (1 : ℝ) else 0) - (q : ℝ)⁻¹) =
      s₂ * ((if c = c₂ then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) :
    s₁ = 0 ∧ s₂ = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqinv_lt : (q : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast (by omega : 1 < q)
  have hc1 := heq c₁
  have hc2 := heq c₂
  simp only [↓reduceIte, hne, hne.symm] at hc1 hc2
  have h1_nonneg : 0 ≤ s₁ * (1 - (q : ℝ)⁻¹) := mul_nonneg hs₁ (by linarith)
  have hqinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
  have h2_nonpos : s₂ * (0 - (q : ℝ)⁻¹) ≤ 0 := by
    have : 0 - (q : ℝ)⁻¹ ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hs₂ this
  have hs1_zero : s₁ = 0 := by
    have hzero : s₁ * (1 - (q : ℝ)⁻¹) = 0 := le_antisymm (hc1 ▸ h2_nonpos) h1_nonneg
    rcases mul_eq_zero.mp hzero with h | h
    · exact h
    · linarith
  have hs2_zero : s₂ = 0 := by
    rw [hs1_zero, zero_mul] at hc2
    rcases mul_eq_zero.mp hc2.symm with h | h
    · exact h
    · linarith
  exact ⟨hs1_zero, hs2_zero⟩

/-- Lemma 5.1 & Proposition 7.3 supporting-plane upper bound. -/
theorem supporting_plane_upper (FhW FH F0 gH gW δ : ℝ)
    (hlip : FhW - FH ≤ δ)
    (hconv : FH - F0 ≤ gH)
    (hgrad : gH - gW ≤ δ) :
    FhW - F0 ≤ gW + 2 * δ := by
  linarith

/-- Lemma 5.1 & Proposition 7.3 supporting-plane lower bound. -/
theorem supporting_plane_lower (FhU FH F0 ghU gH normH : ℝ)
    (hconv : FH + ghU - gH ≤ FhU)
    (hlipF : -normH ≤ FH - F0)
    (hlipG : gH ≤ normH) :
    ghU - 2 * normH ≤ FhU - F0 := by
  linarith

/-- Lemma 5.1 pressure gap: `2 α - (α + γ) = θ` where `α = γ + θ`. -/
theorem lemma_5_1_pressure_gap (γ θ : ℝ) :
    2 * (γ + θ) - ((γ + θ) + γ) = θ := by
  ring

/-- Proposition 5.2 (and Proposition 7.3) cutting-step bound:
    `-s^{-D} log d ≥ λ - b D (6m + 1) / s` with `s ≥ 2 b D (6m + 1) / λ`
    gives `-s^{-D} log d ≥ λ / 2`. -/
theorem prop_5_2_cutting_step (cost lam b D m s : ℝ)
    (hlam : 0 < lam) (hs : 0 < s)
    (hcut : lam - b * D * (6 * m + 1) / s ≤ cost)
    (hscale : 2 * b * D * (6 * m + 1) / lam ≤ s) :
    lam / 2 ≤ cost := by
  have h1 : 2 * b * D * (6 * m + 1) ≤ lam * s := by
    rw [div_le_iff₀ hlam] at hscale
    linarith
  have h2 : b * D * (6 * m + 1) / s ≤ lam / 2 := by
    rw [div_le_iff₀ hs]
    linarith
  linarith

end SlabPercolation
