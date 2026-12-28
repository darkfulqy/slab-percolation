import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Distance from `x` to a closed interval `[a, b]` (with `a ≤ b`). -/
def distToIcc (a b x : ℝ) : ℝ :=
  max 0 (max (a - x) (x - b))

theorem distToIcc_nonneg (a b x : ℝ) : 0 ≤ distToIcc a b x :=
  le_max_left _ _

/-- Any `y ∈ [a, b]` satisfies `distToIcc a b x ≤ |x - y|`. -/
theorem distToIcc_le_abs (a b x y : ℝ) (hy1 : a ≤ y) (hy2 : y ≤ b) :
    distToIcc a b x ≤ |x - y| := by
  unfold distToIcc
  apply max_le (abs_nonneg _)
  apply max_le
  · have h1 : -(x - y) ≤ |x - y| := neg_le_abs (x - y)
    linarith
  · have : x - b ≤ x - y := by linarith
    exact le_trans this (le_abs_self (x - y))

/-- Lemma 3.1 finite-volume bound (3.1):
    from `2 k d² ≤ H` with `k > 0, d ≥ 0`, deduce `d ≤ √(H / (2 k))`. -/
theorem lemma_3_1_finite_bound (H k d : ℝ) (hk : 0 < k) (_hd : 0 ≤ d)
    (hEnt : 2 * k * d ^ 2 ≤ H) :
    d ≤ Real.sqrt (H / (2 * k)) := by
  have h2k : 0 < 2 * k := by linarith
  have hsq : d ^ 2 ≤ H / (2 * k) := by
    rw [le_div_iff₀ h2k]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Field relative-entropy upper bound at the end of Section 3:
    if pointwise `Q(x) / P(x) ≤ exp(2 A M)` for all `x` with `Q(x) > 0`
    and `∑_x Q(x) = 1`, then `klDiv Q P ≤ 2 A M`. -/
theorem field_entropy_bound {α : Type*} [Fintype α] (Q P : α → ℝ) (A M : ℝ)
    (hQnonneg : ∀ x, 0 ≤ Q x)
    (hQsum : ∑ x : α, Q x = 1)
    (hratio : ∀ x, Q x ≠ 0 → 0 < P x ∧ Q x / P x ≤ Real.exp (2 * A * M)) :
    klDiv Q P ≤ 2 * A * M := by
  unfold klDiv
  calc
    ∑ x : α, (if Q x = 0 then 0 else Q x * Real.log (Q x / P x))
      ≤ ∑ x : α, Q x * (2 * A * M) := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : Q x = 0
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            have hQpos : 0 < Q x := lt_of_le_of_ne (hQnonneg x) (Ne.symm hx)
            have ⟨hPpos, hle⟩ := hratio x hx
            have hlog : Real.log (Q x / P x) ≤ 2 * A * M := by
              calc
                Real.log (Q x / P x) ≤ Real.log (Real.exp (2 * A * M)) :=
                  Real.log_le_log (div_pos hQpos hPpos) hle
                _ = 2 * A * M := Real.log_exp _
            exact mul_le_mul_of_nonneg_left hlog hQpos.le
    _ = (∑ x : α, Q x) * (2 * A * M) := by rw [← Finset.sum_mul]
    _ = 2 * A * M := by rw [hQsum, one_mul]

end SlabPercolation
