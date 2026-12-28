import SlabPercolation.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- **Appendix A Handshaking Leaf-Count Theorem (for the corrected quotient graph `H`)**:
    In any finite tree on `V` (`|V| ≥ 2`) with degree function `deg : V → ℕ`
    satisfying `∀ v, 1 ≤ deg v` and the tree handshaking identity
    `∑ v, deg v = 2 * (|V| - 1)`, the number of leaves (`deg v = 1`) is at least
    `2 + #{v : deg v ≥ 3}`.

    Applied to the pruned spanning subtree of each component of the quotient
    graph `H` (retaining direct open edges between distinct branch boxes), every
    branch box has `deg ≥ 3` and every leaf is a marked infinite component,
    yielding `#(marked infinite components) ≥ #(branch boxes)`. -/
theorem appendix_a_tree_leaves_ge_branch_plus_two {V : Type*} [Fintype V] [DecidableEq V]
    (deg : V → ℕ)
    (hcard : 2 ≤ Fintype.card V)
    (hpos : ∀ v : V, 1 ≤ deg v)
    (hhand : ∑ v : V, deg v = 2 * (Fintype.card V - 1)) :
    2 + (Finset.univ.filter (fun v : V => 3 ≤ deg v)).card ≤
      (Finset.univ.filter (fun v : V => deg v = 1)).card := by
  -- Work in ℤ to subtract cleanly: ∑_v (deg v - 2) = -2
  have hsumZ : ∑ v : V, ((deg v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcast : (∑ v : V, (deg v : ℤ)) = (2 * (Fintype.card V - 1) : ℕ) := by
      exact_mod_cast hhand
    rw [hcast]
    have hsub : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 :=
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V)
    push_cast
    linarith
  -- Pointwise lower bound: (deg v - 2) ≥ (if 3 ≤ deg v then 1 else 0) - (if deg v = 1 then 1 else 0)
  have hpt : ∀ v : V,
      ((if 3 ≤ deg v then (1 : ℤ) else 0) - (if deg v = 1 then (1 : ℤ) else 0)) ≤
      (deg v : ℤ) - 2 := by
    intro v
    have hv := hpos v
    by_cases h1 : deg v = 1
    · simp [h1]
    · by_cases h3 : 3 ≤ deg v
      · simp only [h1, h3, ↓reduceIte, sub_zero]
        have : (3 : ℤ) ≤ (deg v : ℤ) := by exact_mod_cast h3
        linarith
      · have h2 : deg v = 2 := by omega
        simp [h2]
  have hsum_le := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hpt v)
  rw [hsumZ, Finset.sum_sub_distrib] at hsum_le
  simp only [Finset.sum_boole] at hsum_le
  -- hsum_le : (filter (3 ≤ deg)).card - (filter (deg = 1)).card ≤ -2
  have hgoalZ :
      (2 : ℤ) + ((Finset.univ.filter (fun v : V => 3 ≤ deg v)).card : ℤ) ≤
      ((Finset.univ.filter (fun v : V => deg v = 1)).card : ℤ) := by
    linarith
  exact_mod_cast hgoalZ

/-- Appendix A face-tiling incidence lower bound:
    from `M ≤ 2 N_blk + k^D N_{≥3}`, `N_blk = 2 A / k^D`, `M ≥ c A`, and
    `4 / k^D ≤ c / 2`, deduce `N_{≥3} ≥ c A / (2 k^D)`. -/
theorem appendix_a_block_incidence (M Nblk Nge3 kD A c : ℝ)
    (hkD : 0 < kD) (hA : 0 ≤ A)
    (hinc : M ≤ 2 * Nblk + kD * Nge3)
    (hblk : Nblk = 2 * A / kD)
    (hM : c * A ≤ M)
    (hkchoice : 4 / kD ≤ c / 2) :
    c * A / (2 * kD) ≤ Nge3 := by
  have h1 : c * A - 4 * A / kD ≤ kD * Nge3 := by
    rw [hblk] at hinc
    have h4 : 2 * (2 * A / kD) = 4 * A / kD := by ring
    linarith
  have h2 : (c / 2) * A ≤ c * A - 4 * A / kD := by
    have : 4 * A / kD = (4 / kD) * A := by ring
    rw [this]
    nlinarith
  have h3 : (c / 2) * A ≤ kD * Nge3 := le_trans h2 h1
  rw [div_le_iff₀ (by positivity : 0 < 2 * kD)]
  linarith

end SlabPercolation
