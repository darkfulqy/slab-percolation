import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- Lemma 10.1 insertion-tolerance algebra: `1 - x ≥ (1 - x) / q`. -/
theorem lemma_10_1_insertion_algebra (q x : ℝ) (hq : 1 ≤ q) (hx1 : x ≤ 1) :
    (1 - x) / q ≤ 1 - x := by
  have hqpos : 0 < q := by linarith
  rw [div_le_iff₀ hqpos]
  nlinarith

/-- Corollary 10.2 opening-odds ratio bounds via Chebyshev's sum inequality:
    `1 / q ≤ w(s + t) / (w(s) w(t)) ≤ 1`. -/
theorem cor_10_2_opening_odds_bounds {q : ℕ} (hq : 0 < q) (h : Fin q → ℝ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (1 : ℝ) / (q : ℝ) ≤
      (∑ i : Fin q, Real.exp ((s + t) * h i)) /
        ((∑ i : Fin q, Real.exp (s * h i)) * (∑ i : Fin q, Real.exp (t * h i))) ∧
    (∑ i : Fin q, Real.exp ((s + t) * h i)) /
        ((∑ i : Fin q, Real.exp (s * h i)) * (∑ i : Fin q, Real.exp (t * h i))) ≤ 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hS_pos : 0 < ∑ i : Fin q, Real.exp (s * h i) := by
    apply Finset.sum_pos
    · intro i _; exact Real.exp_pos _
    · exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  have hT_pos : 0 < ∑ i : Fin q, Real.exp (t * h i) := by
    apply Finset.sum_pos
    · intro i _; exact Real.exp_pos _
    · exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  have hST_pos : 0 < (∑ i : Fin q, Real.exp (s * h i)) * (∑ i : Fin q, Real.exp (t * h i)) :=
    mul_pos hS_pos hT_pos
  have hsum_add : ∑ i : Fin q, Real.exp ((s + t) * h i) =
      ∑ i : Fin q, Real.exp (s * h i) * Real.exp (t * h i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [add_mul, Real.exp_add]
  constructor
  · rw [div_le_div_iff₀ hqpos hST_pos, one_mul, hsum_add]
    have hnonneg :
        0 ≤ ∑ i : Fin q, ∑ j : Fin q,
          (Real.exp (s * h i) - Real.exp (s * h j)) *
          (Real.exp (t * h i) - Real.exp (t * h j)) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      rcases le_total (h i) (h j) with hij | hji
      · have h1 : Real.exp (s * h i) - Real.exp (s * h j) ≤ 0 := by
          have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij hs.le); linarith
        have h2 : Real.exp (t * h i) - Real.exp (t * h j) ≤ 0 := by
          have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij ht.le); linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 : 0 ≤ Real.exp (s * h i) - Real.exp (s * h j) := by
          have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hji hs.le); linarith
        have h2 : 0 ≤ Real.exp (t * h i) - Real.exp (t * h j) := by
          have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hji ht.le); linarith
        exact mul_nonneg h1 h2
    have hexpand :
        ∑ i : Fin q, ∑ j : Fin q,
          (Real.exp (s * h i) - Real.exp (s * h j)) *
          (Real.exp (t * h i) - Real.exp (t * h j)) =
        2 * (q : ℝ) * (∑ i : Fin q, Real.exp (s * h i) * Real.exp (t * h i)) -
        2 * ((∑ i : Fin q, Real.exp (s * h i)) * (∑ j : Fin q, Real.exp (t * h j))) := by
      have hinner : ∀ i j : Fin q,
          (Real.exp (s * h i) - Real.exp (s * h j)) *
          (Real.exp (t * h i) - Real.exp (t * h j)) =
          Real.exp (s * h i) * Real.exp (t * h i) +
          Real.exp (s * h j) * Real.exp (t * h j) -
          Real.exp (s * h i) * Real.exp (t * h j) -
          Real.exp (s * h j) * Real.exp (t * h i) := by
        intro i j; ring
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
               Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (∑ i : Fin q, ∑ j : Fin q, Real.exp (s * h i) * Real.exp (t * h j)) =
          (∑ i : Fin q, Real.exp (s * h i)) * (∑ j : Fin q, Real.exp (t * h j)) := by
        rw [Finset.sum_mul_sum]
      have h2 : (∑ i : Fin q, ∑ j : Fin q, Real.exp (s * h j) * Real.exp (t * h i)) =
          (∑ i : Fin q, Real.exp (s * h i)) * (∑ j : Fin q, Real.exp (t * h j)) := by
        rw [Finset.sum_comm, Finset.sum_mul_sum]
      rw [h1, h2, ← Finset.mul_sum]
      ring
    linarith
  · rw [div_le_one hST_pos, hsum_add, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum
      (f := fun j : Fin q => Real.exp (s * h i) * Real.exp (t * h j))
      (fun j _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Finset.mem_univ i)

/-- Theorem 11.1 contrast vector `w_j = -j` and cyclic shift `P w`. -/
def twistW {q : ℕ} (j : Fin q) : ℝ := -(j.val : ℝ)

def twistPW {q : ℕ} [NeZero q] (j : Fin q) : ℝ :=
  if j.val = 0 then -((q - 1 : ℕ) : ℝ) else -((j.val - 1 : ℕ) : ℝ)

/-- Theorem 11.1 exact identity `w - P w = q e_0 - 1`. -/
theorem thm_11_1_contrast_identity {q : ℕ} (hq : 1 ≤ q) [NeZero q] (j : Fin q) :
    twistW j - twistPW j = (if j.val = 0 then (q : ℝ) else 0) - 1 := by
  unfold twistW twistPW
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte, Nat.cast_zero, neg_zero, zero_sub, neg_neg]
    have h1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    linarith
  · simp only [hj, ↓reduceIte]
    have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj
    have h1 : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
    linarith

/-- Theorem 11.1 contrast sign separation on `ℐ_0` vs `ℐ_c` (`c ≠ 0`). -/
theorem thm_11_1_contrast_sign (q θf s : ℝ) (hq : 2 ≤ q) (hs : θf ≤ s) :
    (q - 1) * θf ≤ q * ((1 - s) / q + s) - 1 ∧
    q * ((1 - s) / q) - 1 ≤ -θf := by
  have hqpos : 0 < q := by linarith
  have h1 : q * ((1 - s) / q + s) - 1 = (q - 1) * s := by
    field_simp [hqpos.ne']; ring
  have h2 : q * ((1 - s) / q) - 1 = -s := by
    field_simp [hqpos.ne']; ring
  constructor
  · rw [h1]; nlinarith
  · rw [h2]; linarith

/-- Theorem 11.1 coexisting infinite-cluster contradiction. -/
theorem thm_11_1_coexistence_contradiction (q θf m : ℝ)
    (hq : 2 ≤ q) (hθ : 0 < θf)
    (hupper : m ≤ 1 / q) (hlower : (1 - θf) / q + θf ≤ m) : False := by
  have hqpos : 0 < q := by linarith
  have hcomb : (1 - θf) / q + θf ≤ 1 / q := le_trans hlower hupper
  have hmul := mul_le_mul_of_nonneg_left hcomb hqpos.le
  have hlhs : q * ((1 - θf) / q + θf) = 1 + (q - 1) * θf := by
    field_simp [hqpos.ne']; ring
  have hrhs : q * (1 / q) = 1 := by field_simp [hqpos.ne']
  rw [hlhs, hrhs] at hmul
  nlinarith

end SlabPercolation
