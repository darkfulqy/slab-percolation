import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Patched Corollary 9.3 induced-subgraph radius bound:
    if `∑_{j ∈ J} |v_j| ≤ 2 k L + 1` and Cramer's rule gives
    `|v_i| ≤ ∑_{j ∈ J} |v_j|` for all `i : Fin d`, then
    `∑_{i : Fin d} |v_i| ≤ d * (2 k L + 1)`. -/
theorem cor_9_3_patched_radius_bound {d : ℕ} (v : Fin d → ℝ) (J : Finset (Fin d))
    (k L : ℝ)
    (hJ : ∑ j ∈ J, |v j| ≤ 2 * k * L + 1)
    (hCramer : ∀ i : Fin d, |v i| ≤ ∑ j ∈ J, |v j|) :
    ∑ i : Fin d, |v i| ≤ (d : ℝ) * (2 * k * L + 1) := by
  calc
    ∑ i : Fin d, |v i|
      ≤ ∑ _i : Fin d, (2 * k * L + 1) := by
          apply Finset.sum_le_sum
          intro i _
          exact le_trans (hCramer i) hJ
    _ = (d : ℝ) * (2 * k * L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end SlabPercolation
