import SlabPercolation.Basic
import SlabPercolation.Section2_Comparison
import SlabPercolation.Section3_Entropy
import SlabPercolation.Sections4_5_HigherDim
import SlabPercolation.Sections6_7_DimThree
import SlabPercolation.InfiniteVolume
import SlabPercolation.RenormalizationPeierls

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Single-edge lower bound `r_p = p / (p + q(1 - p))`. -/
noncomputable def singleEdgeLB (p q : ℝ) : ℝ :=
  p / (p + q * (1 - p))

/-- Section 8 sprinkling derivative lower bound:
    `r_p (1 - r_p) / (p (1 - p)) ≥ 1 / q` for all `p ∈ (0, 1)` and `q ≥ 1`. -/
theorem sec_8_sprinkling_derivative_lb (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    1 / q ≤ singleEdgeLB p q * (1 - singleEdgeLB p q) / (p * (1 - p)) := by
  unfold singleEdgeLB
  have hden_pos : 0 < p + q * (1 - p) := by nlinarith
  have hden_le_q : p + q * (1 - p) ≤ q := by nlinarith
  have hqpos : 0 < q := by linarith
  have hident :
      (p / (p + q * (1 - p))) * (1 - p / (p + q * (1 - p))) / (p * (1 - p)) =
        q / (p + q * (1 - p)) ^ 2 := by
    field_simp [hden_pos.ne', hp0.ne', (sub_pos.mpr hp1).ne']
    ring
  rw [hident, div_le_div_iff₀ hqpos (sq_pos_of_pos hden_pos)]
  nlinarith

/-- Section 8 monotone Bernoulli sprinkling coupling inequality. -/
theorem sec_8_sprinkling_coupling (a b p p' q ε : ℝ)
    (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ (p' - p) / q) (hb : a + (p' - p) / q ≤ b) :
    a + (1 - a) * ε ≤ b := by
  have h1 : (1 - a) * ε ≤ ε := by nlinarith
  linarith

/-- Lemma 8.1 multi-round sprinkling domination:
    `1 - (1 - ε / J)^J ≤ ε`. -/
theorem sec_8_multi_round_domination (ε : ℝ) (J : ℕ)
    (hJ : 1 ≤ J) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε / (J : ℝ)) ^ J ≤ ε := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hstep : (-2 : ℝ) ≤ -(ε / (J : ℝ)) := by
    have : ε / (J : ℝ) ≤ 1 := by
      rw [div_le_one hJpos]
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      linarith
    linarith
  have hbern : 1 + (J : ℝ) * (-(ε / (J : ℝ))) ≤ (1 + -(ε / (J : ℝ))) ^ J := one_add_mul_le_pow hstep J
  have hmul : (J : ℝ) * (-(ε / (J : ℝ))) = -ε := by
    field_simp [hJpos.ne']
  rw [hmul] at hbern
  have hpow : 1 - ε ≤ (1 - ε / (J : ℝ)) ^ J := by
    simpa [sub_eq_add_neg] using hbern
  linarith

/-! ### Top-level Theorem 1.1 assembly from external statistical-mechanics axioms -/

/-- **Theorem 1.1 (`thm:main`)** — Zero global axioms:
    Equality of slab and bulk percolation thresholds `p_hat_c = p_c` for every
    `PercolationModel M` (`q ≥ 2`, `d ≥ 3`) satisfying the Sections 2–8 coarse-block
    renormalization interface `SlabRenormalizationHypothesis M`. -/
theorem thm_main_slab_threshold (M : PercolationModel)
    (hR : SlabRenormalizationHypothesis M) : M.p_hat_c = M.p_c :=
  thm_1_1_from_renormalization M hR

end SlabPercolation
