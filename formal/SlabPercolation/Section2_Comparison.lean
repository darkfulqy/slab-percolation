import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Single-cluster conditional reward factor `g_h(x) = (e^{h x} + q - 1) / q`. -/
noncomputable def clusterFactor (q : ℝ) (h x : ℝ) : ℝ :=
  (Real.exp (h * x) + q - 1) / q

/-- Exact algebraic identity behind Lemma 2.1 (and its distributed-window
    extension in Proposition 7.3). -/
theorem clusterFactor_supermultiplicative_eq (q h x y : ℝ) (hq : q ≠ 0) :
    clusterFactor q h (x + y) - clusterFactor q h x * clusterFactor q h y =
      ((q - 1) / q ^ 2) * (Real.exp (h * x) - 1) * (Real.exp (h * y) - 1) := by
  unfold clusterFactor
  have hexp : Real.exp (h * (x + y)) = Real.exp (h * x) * Real.exp (h * y) := by
    rw [mul_add, Real.exp_add]
  rw [hexp]
  field_simp [hq]
  ring

/-- Nonnegativity of the gluing excess for `q ≥ 1`, `h ≥ 0`, `x, y ≥ 0`. -/
theorem clusterFactor_supermultiplicative (q h x y : ℝ)
    (hq : 1 ≤ q) (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clusterFactor q h x * clusterFactor q h y ≤ clusterFactor q h (x + y) := by
  have hq0 : q ≠ 0 := by linarith
  have hsub := clusterFactor_supermultiplicative_eq q h x y hq0
  have h1 : 0 ≤ (q - 1) / q ^ 2 := div_nonneg (by linarith) (sq_nonneg q)
  have h2 : 0 ≤ Real.exp (h * x) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (h * x) := Real.one_le_exp (mul_nonneg hh hx)
    linarith
  have h3 : 0 ≤ Real.exp (h * y) - 1 := by
    have : (1 : ℝ) ≤ Real.exp (h * y) := Real.one_le_exp (mul_nonneg hh hy)
    linarith
  have hprod : 0 ≤ ((q - 1) / q ^ 2) * (Real.exp (h * x) - 1) * (Real.exp (h * y) - 1) :=
    mul_nonneg (mul_nonneg h1 h2) h3
  linarith

/-- Lemma 2.1 logarithmic comparison step:
    from `φ(D) · e^{2 A ΔF_J} ≤ e^{A ΔF_I}` deduce `-A⁻¹ log φ(D) ≥ 2 ΔF_J - ΔF_I`. -/
theorem lemma_2_1_fv_comparison (A phiD dFJ dFI : ℝ)
    (hA : 0 < A) (hphi : 0 < phiD)
    (hbound : phiD * Real.exp (2 * A * dFJ) ≤ Real.exp (A * dFI)) :
    2 * dFJ - dFI ≤ -(A⁻¹ * Real.log phiD) := by
  have hpos : 0 < phiD * Real.exp (2 * A * dFJ) := mul_pos hphi (Real.exp_pos _)
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_mul hphi.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have hmul : A * (2 * dFJ - dFI) ≤ -Real.log phiD := by linarith
  have hinv : 0 < A⁻¹ := inv_pos.mpr hA
  have := mul_le_mul_of_nonneg_left hmul hinv.le
  rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul] at this
  linarith

end SlabPercolation
