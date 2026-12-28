import SlabPercolation.Basic
import SlabPercolation.TorusGaussianDomination
import SlabPercolation.WeakLimitCompactness
import SlabPercolation.ConcreteSectionBindings
import SlabPercolation.BlockRenormalization
import SlabPercolation.PressureAndTransfer
import SlabPercolation.InfiniteMeasure
import SlabPercolation.Section8_Sprinkling
import SlabPercolation.Section9_Locality
import SlabPercolation.Sections10_11_OrderedEnds
import SlabPercolation.AppendixA_Uniqueness

open scoped BigOperators
open Finset Filter Topology MeasureTheory

namespace SlabPercolation

/-!
# Round 15: Final Capstone Bindings (Sections 4–8, Multi-Round Sprinkling, Torus Potts IR Bound & Infinite-Volume Assembly)

This module closes the remaining end-to-end bridges of the Standard A formalization:
1. **Concrete Multi-Round Sprinkling (`iterSprinkleDist`, Section 8 / Lemma 8.1)**:
   - Exact Bernoulli-OR convolution identity for `bernoulliOnWeight` on any finite graph.
   - Exact composition `sprinkleDist (sprinkleDist μ ε₁) ε₂` = `sprinkleDist μ (1 - (1 - ε₁)(1 - ε₂))`
     and `J`-round iteration `iterSprinkleDist μ ε J` = `sprinkleDist μ (1 - (1 - ε)^J)`.
   - Unconditional finite-graph `J`-round FK sprinkling stochastic dominance
     `fk_multi_round_sprinkling_stochDom` combining `sec_8_multi_round_domination`
     and `fk_sprinkling_stochDom`.
   - Infinite-volume weak-limit lift `fk_weak_limit_multi_round_sprinkling_dom` to
     `MeasureTheory.Measure (InfBondConfig d)`.
2. **Concrete `q`-State Potts Torus Infrared Variance Bound (Sections 4–7)**:
   - Direct instantiation of `fss76_infrared_var_bound_torus` to the centred `q`-state
     Potts spin vector on `(ℤ / 2mℤ)^D` (`potts_torus_infrared_var_bound`) and its
     single-colour scalar Dirichlet-form corollary (`potts_torus_scalar_dirichlet_bound`).
3. **Infinite-Volume FK Family Asymptotic Renormalization Capstone**:
   - `InfiniteVolumeFKFamily.thm_1_1_from_asymptotics`: connects concrete infinite-volume
     FK probability measures directly to `thm_1_1_from_asymptotic_block_estimates`.
-/

/-! ### Part 1: Concrete Multi-Round Sprinkling Dominance (Section 8) -/

section MultiRoundSprinkling

/-- Exact Bernoulli-OR convolution identity for `bernoulliOnWeight`:
    taking the coordinatewise OR `η₁ ⊔ η₂` of two independent Bernoulli(`ε₁`) and
    Bernoulli(`ε₂`) configurations outside `A` yields a Bernoulli(`1 - (1 - ε₁)(1 - ε₂)`)
    configuration outside `A`. -/
lemma bernoulliOnWeight_or_sum {E : Type*} [Fintype E] [DecidableEq E]
    (A : Finset E) (ε₁ ε₂ : ℝ) (g : (E → Bool) → ℝ) :
    ∑ η₁ : E → Bool, ∑ η₂ : E → Bool,
      bernoulliOnWeight A ε₁ η₁ * bernoulliOnWeight A ε₂ η₂ * g (η₁ ⊔ η₂) =
    ∑ η : E → Bool,
      bernoulliOnWeight A (1 - (1 - ε₁) * (1 - ε₂)) η * g η := by
  suffices ∀ n : ℕ, ∀ B : Finset E, (Finset.univ \ B).card = n →
      ∀ f : (E → Bool) → ℝ,
      ∑ η₁ : E → Bool, ∑ η₂ : E → Bool,
        bernoulliOnWeight B ε₁ η₁ * bernoulliOnWeight B ε₂ η₂ * f (η₁ ⊔ η₂) =
      ∑ η : E → Bool,
        bernoulliOnWeight B (1 - (1 - ε₁) * (1 - ε₂)) η * f η from
    this _ A rfl g
  intro n
  induction n with
  | zero =>
    intro B hcard f
    have hB : B = Finset.univ := by
      ext e; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hmem : e ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩
      have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    subst hB
    have hsingle : ∀ (ε : ℝ) (F : (E → Bool) → ℝ),
        ∑ η : E → Bool, bernoulliOnWeight Finset.univ ε η * F η = F (fun _ => false) := by
      intro ε F
      rw [Finset.sum_eq_single (fun _ => false)]
      · simp [bernoulliOnWeight]
      · intro η _ hne
        unfold bernoulliOnWeight
        have hnot : ¬ ∀ e ∈ (Finset.univ : Finset E), η e = false := by
          intro h; apply hne; funext e; exact h e (Finset.mem_univ e)
        rw [if_neg hnot, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hlhs :
        ∑ η₁ : E → Bool, ∑ η₂ : E → Bool,
          bernoulliOnWeight Finset.univ ε₁ η₁ * bernoulliOnWeight Finset.univ ε₂ η₂ * f (η₁ ⊔ η₂) =
        ∑ η₁ : E → Bool, bernoulliOnWeight Finset.univ ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight Finset.univ ε₂ η₂ * f (η₁ ⊔ η₂)) := by
      refine Finset.sum_congr rfl fun η₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η₂ _ => by ring
    rw [hlhs, hsingle, hsingle, hsingle]
    have hbot : (fun _ : E => false) ⊔ (fun _ : E => false) = (fun _ : E => false) := by
      funext e; rfl
    rw [hbot]
  | succ k ih =>
    intro B hcard f
    have hnonempty : (Finset.univ \ B).Nonempty := Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨e, he_sdiff⟩
    have heB : e ∉ B := (Finset.mem_sdiff.mp he_sdiff).2
    let B' := insert e B
    have hsub : Finset.univ \ B' = (Finset.univ \ B).erase e := by
      ext x; simp [B', Finset.mem_sdiff, Finset.mem_erase, and_comm, not_or]
    have hcard' : (Finset.univ \ B').card = k := by
      rw [hsub, Finset.card_erase_of_mem he_sdiff, hcard]; omega
    -- Helper: split a sum weighted by `bernoulliOnWeight B ε` at edge `e`
    have hsplit_one : ∀ (ε : ℝ) (F : (E → Bool) → ℝ),
        ∑ η : E → Bool, bernoulliOnWeight B ε η * F η =
        (1 - ε) * (∑ η : E → Bool, bernoulliOnWeight B' ε η * F η) +
        ε * (∑ η : E → Bool, bernoulliOnWeight B' ε η * F (openEdge η e)) := by
      intro ε F
      have hpart : (Finset.univ : Finset (E → Bool)) =
          Finset.univ.filter (fun η => η e = false) ∪ Finset.univ.filter (fun η => η e = true) := by
        ext η; simp [Bool.eq_false_or_eq_true]
      have hdisj : Disjoint (Finset.univ.filter (fun η : E → Bool => η e = false))
          (Finset.univ.filter (fun η : E → Bool => η e = true)) := by
        rw [Finset.disjoint_left]
        intro η h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; exact Bool.false_ne_true h2'
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
      have hbij :
          ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = true),
            bernoulliOnWeight B ε η * F η =
          ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = false),
            bernoulliOnWeight B ε (openEdge η e) * F (openEdge η e) := by
        symm
        refine Finset.sum_bij (fun η _ => openEdge η e) ?_ ?_ ?_ ?_
        · intro η _; simp [openEdge]
        · intro η₁ h₁ η₂ h₂ heq
          funext e'
          by_cases he' : e' = e
          · rw [he', (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
          · have := congrFun heq e'; simpa [openEdge, he'] using this
        · intro η hη
          refine ⟨closeEdge η e, by simp [closeEdge], ?_⟩
          funext e'
          by_cases he' : e' = e
          · rw [he', (Finset.mem_filter.mp hη).2]; simp [openEdge]
          · simp [openEdge, closeEdge, he']
        · intro η _; rfl
      rw [hbij, Finset.mul_sum, Finset.mul_sum]
      -- Identify each of the two filtered sums with the corresponding `B'` sum
      have hfalse_eq :
          ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = false),
            bernoulliOnWeight B ε η * F η =
          ∑ η : E → Bool, (1 - ε) * (bernoulliOnWeight B' ε η * F η) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hηe : η e = false
        · simp only [hηe, ↓reduceIte]
          have hB'_iff : (∀ x ∈ B', η x = false) ↔ (∀ x ∈ B, η x = false) := by
            simp [B', hηe]
          unfold bernoulliOnWeight
          by_cases hB0 : ∀ x ∈ B, η x = false
          · have hB'0 : ∀ x ∈ B', η x = false := hB'_iff.mpr hB0
            rw [if_pos hB0, if_pos hB'0,
                ← Finset.mul_prod_erase (Finset.univ \ B) _ he_sdiff, hsub, hηe]
            simp only [Bool.false_eq_true, ↓reduceIte]
            ring
          · have hB'0 : ¬ ∀ x ∈ B', η x = false := fun h => hB0 (hB'_iff.mp h)
            simp [hB0, hB'0]
        · simp only [hηe, ↓reduceIte]
          unfold bernoulliOnWeight
          have hnot : ¬ ∀ x ∈ B', η x = false := fun h => hηe (h e (Finset.mem_insert_self e B))
          simp [hnot]
      have htrue_eq :
          ∑ η ∈ Finset.univ.filter (fun η : E → Bool => η e = false),
            bernoulliOnWeight B ε (openEdge η e) * F (openEdge η e) =
          ∑ η : E → Bool, ε * (bernoulliOnWeight B' ε η * F (openEdge η e)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hηe : η e = false
        · simp only [hηe, ↓reduceIte]
          have hB'_iff : (∀ x ∈ B', η x = false) ↔ (∀ x ∈ B, η x = false) := by
            simp [B', hηe]
          have hopenB : (∀ x ∈ B, openEdge η e x = false) ↔ (∀ x ∈ B, η x = false) := by
            refine forall₂_congr fun x hx => ?_
            have hne : x ≠ e := fun h => heB (h ▸ hx)
            simp [openEdge, hne]
          unfold bernoulliOnWeight
          by_cases hB0 : ∀ x ∈ B, η x = false
          · have hB'0 : ∀ x ∈ B', η x = false := hB'_iff.mpr hB0
            have hopen0 : ∀ x ∈ B, openEdge η e x = false := hopenB.mpr hB0
            rw [if_pos hopen0, if_pos hB'0,
                ← Finset.mul_prod_erase (Finset.univ \ B) _ he_sdiff, hsub]
            have hprod_eq : ∏ x ∈ (Finset.univ \ B).erase e, (if openEdge η e x then ε else 1 - ε) =
                ∏ x ∈ (Finset.univ \ B).erase e, (if η x then ε else 1 - ε) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hne : x ≠ e := (Finset.mem_erase.mp hx).1
              simp [openEdge, hne]
            have hopen_e : openEdge η e e = true := by simp [openEdge]
            rw [hprod_eq, hopen_e]
            simp only [↓reduceIte]
            ring
          · have hB'0 : ¬ ∀ x ∈ B', η x = false := fun h => hB0 (hB'_iff.mp h)
            have hopen0 : ¬ ∀ x ∈ B, openEdge η e x = false := fun h => hB0 (hopenB.mp h)
            simp [hB'0, hopen0]
        · simp only [hηe, ↓reduceIte]
          unfold bernoulliOnWeight
          have hnot : ¬ ∀ x ∈ B', η x = false := fun h => hηe (h e (Finset.mem_insert_self e B))
          simp [hnot]
      rw [hfalse_eq, htrue_eq]
    -- Apply `hsplit_one` to the RHS
    rw [hsplit_one (1 - (1 - ε₁) * (1 - ε₂)) f]
    -- Apply `hsplit_one` to the outer and inner sums on the LHS
    have hlhs_outer :
        ∑ η₁ : E → Bool, ∑ η₂ : E → Bool,
          bernoulliOnWeight B ε₁ η₁ * bernoulliOnWeight B ε₂ η₂ * f (η₁ ⊔ η₂) =
        ∑ η₁ : E → Bool, bernoulliOnWeight B ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight B ε₂ η₂ * f (η₁ ⊔ η₂)) := by
      refine Finset.sum_congr rfl fun η₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η₂ _ => by ring
    rw [hlhs_outer, hsplit_one ε₁]
    have hinner1 : ∀ η₁ : E → Bool,
        ∑ η₂ : E → Bool, bernoulliOnWeight B ε₂ η₂ * f (η₁ ⊔ η₂) =
        (1 - ε₂) * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (η₁ ⊔ η₂)) +
        ε₂ * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) := by
      intro η₁
      rw [hsplit_one ε₂ (fun η₂ => f (η₁ ⊔ η₂))]
      congr 2
      refine Finset.sum_congr rfl fun η₂ _ => ?_
      have hor : η₁ ⊔ openEdge η₂ e = openEdge (η₁ ⊔ η₂) e := by
        funext x
        by_cases hx : x = e
        · subst hx; simp [openEdge]
        · simp [openEdge, hx]
      rw [hor]
    have hinner2 : ∀ η₁ : E → Bool,
        ∑ η₂ : E → Bool, bernoulliOnWeight B ε₂ η₂ * f (openEdge η₁ e ⊔ η₂) =
        (1 - ε₂) * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) +
        ε₂ * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) := by
      intro η₁
      rw [hsplit_one ε₂ (fun η₂ => f (openEdge η₁ e ⊔ η₂))]
      have hor1 : ∀ η₂ : E → Bool, openEdge η₁ e ⊔ η₂ = openEdge (η₁ ⊔ η₂) e := by
        intro η₂; funext x
        by_cases hx : x = e
        · subst hx; simp [openEdge]
        · simp only [Pi.sup_apply, openEdge, Function.update_of_ne hx]
      have hor2 : ∀ η₂ : E → Bool, openEdge η₁ e ⊔ openEdge η₂ e = openEdge (η₁ ⊔ η₂) e := by
        intro η₂; funext x
        by_cases hx : x = e
        · subst hx; simp [openEdge]
        · simp only [Pi.sup_apply, openEdge, Function.update_of_ne hx]
      simp_rw [hor2, hor1]
    simp_rw [hinner2, hinner1]
    -- Expand and apply IH to `f` and `fun η => f (openEdge η e)`
    have hS0 :
        ∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (η₁ ⊔ η₂)) =
        ∑ η : E → Bool, bernoulliOnWeight B' (1 - (1 - ε₁) * (1 - ε₂)) η * f η := by
      rw [← ih B' hcard' f]
      refine Finset.sum_congr rfl fun η₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η₂ _ => by ring
    have hS1 :
        ∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) =
        ∑ η : E → Bool, bernoulliOnWeight B' (1 - (1 - ε₁) * (1 - ε₂)) η * f (openEdge η e) := by
      rw [← ih B' hcard' (fun η => f (openEdge η e))]
      refine Finset.sum_congr rfl fun η₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η₂ _ => by ring
    -- Distribute sums over the linear combinations
    have hd1 :
        ∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          ((1 - ε₂) * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (η₁ ⊔ η₂)) +
           ε₂ * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e))) =
        (1 - ε₂) * (∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (η₁ ⊔ η₂))) +
        ε₂ * (∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
      have hcomm1 : ∀ η₁ : E → Bool,
          bernoulliOnWeight B' ε₁ η₁ * (1 - ε₂) *
            (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (η₁ ⊔ η₂)) =
          (1 - ε₂) * (bernoulliOnWeight B' ε₁ η₁ *
            (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (η₁ ⊔ η₂))) := fun _ => by ring
      have hcomm2 : ∀ η₁ : E → Bool,
          bernoulliOnWeight B' ε₁ η₁ * ε₂ *
            (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) =
          ε₂ * (bernoulliOnWeight B' ε₁ η₁ *
            (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e))) := fun _ => by ring
      simp_rw [hcomm1, hcomm2, ← Finset.mul_sum]
    have hd2 :
        ∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          ((1 - ε₂) * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) +
           ε₂ * (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e))) =
        ∑ η₁ : E → Bool, bernoulliOnWeight B' ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight B' ε₂ η₂ * f (openEdge (η₁ ⊔ η₂) e)) := by
      refine Finset.sum_congr rfl fun η₁ _ => by ring
    rw [hd1, hd2, hS0, hS1]
    ring

/-- Expectation composition law for `sprinkleDist`:
    applying Bernoulli(`ε₁`) sprinkling followed by independent Bernoulli(`ε₂`) sprinkling
    gives the exact same expectation as a single Bernoulli(`1 - (1 - ε₁)(1 - ε₂)`) sprinkling. -/
theorem sprinkleDist_comp_expect {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) {ε₁ ε₂ : ℝ}
    (hε10 : 0 ≤ ε₁) (hε11 : ε₁ ≤ 1) (hε20 : 0 ≤ ε₂) (hε21 : ε₂ ≤ 1)
    (f : (E → Bool) → ℝ) :
    have h12_0 : 0 ≤ 1 - (1 - ε₁) * (1 - ε₂) := by nlinarith
    have h12_1 : 1 - (1 - ε₁) * (1 - ε₂) ≤ 1 := by nlinarith
    (sprinkleDist (sprinkleDist μ ε₁ hε10 hε11) ε₂ hε20 hε21).expect f =
      (sprinkleDist μ (1 - (1 - ε₁) * (1 - ε₂)) h12_0 h12_1).expect f := by
  intro h12_0 h12_1
  unfold sprinkleDist
  rw [sprinkleOn_expect]
  have h1 :
      ∑ ω : E → Bool, ∑ η₂ : E → Bool,
        (sprinkleOn ∅ μ ε₁ hε10 hε11).p ω * bernoulliOnWeight ∅ ε₂ η₂ * f (ω ⊔ η₂) =
      (sprinkleOn ∅ μ ε₁ hε10 hε11).expect
        (fun ω => ∑ η₂ : E → Bool, bernoulliOnWeight ∅ ε₂ η₂ * f (ω ⊔ η₂)) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η₂ _ => by ring
  rw [h1, sprinkleOn_expect, sprinkleOn_expect]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hpull :
      ∑ η₁ : E → Bool,
        μ.p ω * bernoulliOnWeight ∅ ε₁ η₁ *
          (∑ η₂ : E → Bool, bernoulliOnWeight ∅ ε₂ η₂ * f ((ω ⊔ η₁) ⊔ η₂)) =
      μ.p ω * (∑ η₁ : E → Bool, ∑ η₂ : E → Bool,
        bernoulliOnWeight ∅ ε₁ η₁ * bernoulliOnWeight ∅ ε₂ η₂ * f (ω ⊔ (η₁ ⊔ η₂))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η₂ _ => ?_
    rw [sup_assoc]
    ring
  rw [hpull, bernoulliOnWeight_or_sum ∅ ε₁ ε₂ (fun η => f (ω ⊔ η)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => by ring

/-- `J`-round iterated independent Bernoulli(`ε`) sprinkling of a finite distribution `μ`. -/
noncomputable def iterSprinkleDist {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : ℕ → FinDist (E → Bool)
  | 0 => μ
  | J + 1 => sprinkleDist (iterSprinkleDist μ ε hε0 hε1 J) ε hε0 hε1

/-- Exact expectation identity for `J`-round iterated sprinkling:
    `J` independent rounds of Bernoulli(`ε`) sprinkling equal a single round of
    Bernoulli(`1 - (1 - ε)^J`) sprinkling. -/
theorem iterSprinkleDist_expect {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (J : ℕ)
    (f : (E → Bool) → ℝ) :
    have hpow0 : 0 ≤ 1 - (1 - ε) ^ J := by
      have : (1 - ε) ^ J ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hpow1 : 1 - (1 - ε) ^ J ≤ 1 := by
      have : 0 ≤ (1 - ε) ^ J := pow_nonneg (by linarith) J
      linarith
    (iterSprinkleDist μ ε hε0 hε1 J).expect f =
      (sprinkleDist μ (1 - (1 - ε) ^ J) hpow0 hpow1).expect f := by
  intro hpow0 hpow1
  induction J generalizing f with
  | zero =>
    simp only [iterSprinkleDist, pow_zero, sub_self]
    unfold sprinkleDist
    rw [sprinkleOn_expect]
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hzero : ∀ η : E → Bool,
        μ.p ω * bernoulliOnWeight ∅ (0 : ℝ) η * f (ω ⊔ η) =
        if η = (fun _ => false) then μ.p ω * f ω else 0 := by
      intro η
      by_cases hη : η = (fun _ => false)
      · subst hη
        simp only [↓reduceIte]
        have hbot : ω ⊔ (fun _ => false) = ω := by funext e; simp
        have hbw : bernoulliOnWeight (∅ : Finset E) (0 : ℝ) (fun _ => false) = 1 := by
          unfold bernoulliOnWeight
          simp
        rw [hbot, hbw, mul_one]
      · simp only [hη, ↓reduceIte]
        have hex : ∃ e : E, η e = true := by
          by_contra hall
          push_neg at hall
          apply hη; funext e
          cases h : η e
          · rfl
          · exact False.elim (hall e h)
        rcases hex with ⟨e, he⟩
        have hbw : bernoulliOnWeight (∅ : Finset E) (0 : ℝ) η = 0 := by
          unfold bernoulliOnWeight
          simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte,
            Finset.sdiff_empty]
          refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
          simp [he]
        rw [hbw, mul_zero, zero_mul]
    simp_rw [hzero]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ => false)]
    simp
  | succ k ih =>
    have hk0 : 0 ≤ 1 - (1 - ε) ^ k := by
      have : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hk1 : 1 - (1 - ε) ^ k ≤ 1 := by
      have : 0 ≤ (1 - ε) ^ k := pow_nonneg (by linarith) k
      linarith
    dsimp only [iterSprinkleDist]
    -- Rewrite via `sprinkleOn_expect` using `ih` on the outer expectation
    unfold sprinkleDist
    rw [sprinkleOn_expect]
    have hstep :
        ∑ ω : E → Bool, ∑ η : E → Bool,
          (iterSprinkleDist μ ε hε0 hε1 k).p ω * bernoulliOnWeight ∅ ε η * f (ω ⊔ η) =
        (iterSprinkleDist μ ε hε0 hε1 k).expect
          (fun ω => ∑ η : E → Bool, bernoulliOnWeight ∅ ε η * f (ω ⊔ η)) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hstep, ih]
    have hback :
        (sprinkleDist μ (1 - (1 - ε) ^ k) hk0 hk1).expect
          (fun ω => ∑ η : E → Bool, bernoulliOnWeight ∅ ε η * f (ω ⊔ η)) =
        (sprinkleDist (sprinkleDist μ (1 - (1 - ε) ^ k) hk0 hk1) ε hε0 hε1).expect f := by
      symm
      dsimp only [sprinkleDist]
      rw [sprinkleOn_expect]
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hback, sprinkleDist_comp_expect μ hk0 hk1 hε0 hε1 f]
    have hparam : 1 - (1 - (1 - (1 - ε) ^ k)) * (1 - ε) = 1 - (1 - ε) ^ (k + 1) := by
      rw [pow_succ]; ring
    unfold sprinkleDist
    rw [sprinkleOn_expect, sprinkleOn_expect]
    simp_rw [hparam]

/-- **Unconditional Finite-Graph Multi-Round FK Sprinkling Dominance (Section 8, Lemma 8.1)**:
    For ANY finite graph `(V, E, ends)`, ANY `0 < p₁ ≤ p₂ < 1`, ANY `q ≥ 1`, ANY `J ≥ 1`,
    and ANY `0 ≤ ε ≤ (p₂ - p₁) / q`, `J` independent rounds of Bernoulli(`ε / J`) sprinkling
    applied to `fkDist ends p₁ q` are stochastically dominated by `fkDist ends p₂ q`. -/
theorem fk_multi_round_sprinkling_stochDom {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) {p₁ p₂ q ε : ℝ} {J : ℕ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (hJ : 1 ≤ J) (hε0 : 0 ≤ ε) (hε : ε ≤ (p₂ - p₁) / q) :
    have hεJ0 : 0 ≤ ε / (J : ℝ) := div_nonneg hε0 (Nat.cast_nonneg J)
    have hεJ1 : ε / (J : ℝ) ≤ 1 := by
      have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
      have hε1 : ε ≤ 1 := by
        have : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
        linarith
      rw [div_le_one hJpos]
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      linarith
    StochDom
      (fkDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
      (iterSprinkleDist
        (fkDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith))
        (ε / (J : ℝ)) hεJ0 hεJ1 J) := by
  intro hεJ0 hεJ1 f hf
  have hε1 : ε ≤ 1 := by
    have : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
    linarith
  have heff_le : 1 - (1 - ε / (J : ℝ)) ^ J ≤ (p₂ - p₁) / q :=
    le_trans (sec_8_multi_round_domination ε J hJ hε0 hε1) hε
  have heff0 : 0 ≤ 1 - (1 - ε / (J : ℝ)) ^ J := by
    have : (1 - ε / (J : ℝ)) ^ J ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  rw [iterSprinkleDist_expect _ hεJ0 hεJ1 J f]
  exact fk_sprinkling_stochDom ends hp₁0 hp₁2 hp₂1 hq heff0 heff_le f hf

/-- **End-to-End Infinite-Volume Multi-Round FK Sprinkling Dominance**:
    lifts `fk_multi_round_sprinkling_stochDom` directly to weak-limit probability measures
    in `MeasureTheory.Measure (InfBondConfig d)`, preserving both bulk and slab percolation
    probabilities across `J` independent sprinkling rounds. -/
theorem fk_weak_limit_multi_round_sprinkling_dom {d : ℕ}
    (V E : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    (ends : ∀ n, E n → V n × V n)
    (edgeMap : ∀ n, E n → LatVertex d × LatVertex d)
    (ξ : ℕ → InfBondConfig d)
    {p₁ p₂ q ε : ℝ} {J : ℕ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (hJ : 1 ≤ J) (hε0 : 0 ≤ ε) (hε : ε ≤ (p₂ - p₁) / q) :
    have hεJ0 : 0 ≤ ε / (J : ℝ) := div_nonneg hε0 (Nat.cast_nonneg J)
    have hεJ1 : ε / (J : ℝ) ≤ 1 := by
      have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
      have hε1 : ε ≤ 1 := by
        have : (p₂ - p₁) / q ≤ p₂ - p₁ := div_le_self (sub_nonneg.mpr hp₁2) hq
        linarith
      rw [div_le_one hJpos]
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      linarith
    let μ_iter_seq : ℕ → Measure (InfBondConfig d) := fun n =>
      embedFinDist (edgeMap n) (ξ n)
        (iterSprinkleDist
          (fkDist (ends n) p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith))
          (ε / (J : ℝ)) hεJ0 hεJ1 J)
    let μ₂_seq : ℕ → Measure (InfBondConfig d) := fun n =>
      embedFinDist (edgeMap n) (ξ n)
        (fkDist (ends n) p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
    ∃ (φ : ℕ → ℕ) (μ_iter μ₂ : Measure (InfBondConfig d)),
      StrictMono φ ∧
      IsProbabilityMeasure μ_iter ∧
      IsProbabilityMeasure μ₂ ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ_iter_seq (φ n) s) atTop (nhds (μ_iter s))) ∧
      (∀ s, IsCylinder s → Tendsto (fun n => μ₂_seq (φ n) s) atTop (nhds (μ₂ s))) ∧
      CylinderStochDom μ_iter μ₂ ∧
      μ_iter (bulkPercolationEvent d) ≤ μ₂ (bulkPercolationEvent d) ∧
      ∀ k : ℕ, μ_iter (slabPercolationEvent d k) ≤ μ₂ (slabPercolationEvent d k) := by
  intro hεJ0 hεJ1 μ_iter_seq μ₂_seq
  obtain ⟨φ, μ_iter, μ₂, hφ_mono, hμi_prob, hμ₂_prob, hμi_tend, hμ₂_tend⟩ :=
    exists_joint_weak_subseq_limit μ_iter_seq μ₂_seq
  have hdom_seq : ∀ n, CylinderStochDom (μ_iter_seq (φ n)) (μ₂_seq (φ n)) := fun n =>
    embedFinDist_stochDom_of_fin_stochDom (edgeMap (φ n)) (ξ (φ n))
      (fk_multi_round_sprinkling_stochDom (ends (φ n)) hp₁0 hp₁2 hp₂1 hq hJ hε0 hε)
  have hdom : CylinderStochDom μ_iter μ₂ :=
    weak_limit_preserves_cylinder_dom hdom_seq hμi_tend hμ₂_tend
  exact ⟨φ, μ_iter, μ₂, hφ_mono, hμi_prob, hμ₂_prob, hμi_tend, hμ₂_tend, hdom,
    cylinder_dom_implies_bulk_percolation_le hdom,
    fun k => cylinder_dom_implies_slab_percolation_le hdom⟩

end MultiRoundSprinkling

/-! ### Part 2: Concrete `q`-State Potts Torus Infrared Variance Bound (Sections 4–7) -/

section PottsTorusInfrared

/-- Centred `q`-state Potts spin embedding `φ_c(σ) = 1_{σ = c} - 1/q` into `ℝ^q`. -/
noncomputable def pottsCentred (q : ℕ) (σ c : Fin q) : ℝ :=
  (if σ = c then (1 : ℝ) else 0) - 1 / (q : ℝ)

/-- Uniform counting weight `ρ ≡ 1` on `Fin q` has strictly positive sum when `q > 0`. -/
lemma potts_uniform_sum_pos {q : ℕ} (hq : 0 < q) :
    0 < ∑ _s : Fin q, (1 : ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast hq

/-- Concrete `q`-state Potts Gibbs distribution on the `D`-dimensional even torus `(ℤ / 2mℤ)^D`
    at inverse temperature `β`. -/
noncomputable def pottsTorusGibbs (D m q : ℕ) (hq : 0 < q) (β : ℝ) :
    FinDist (TorusVertex D m → Fin q) :=
  torusGibbsDist D m q β (fun _ => 1) (pottsCentred q) (fun _ => by norm_num)
    (potts_uniform_sum_pos hq)

/-- **Concrete `q`-State Potts Vector Infrared Variance Bound on `(ℤ / 2mℤ)^D` (Lemma 4.1)**:
    directly instantiates `fss76_infrared_var_bound_torus` for the centred `q`-state Potts spin
    field with zero custom axioms. -/
theorem potts_torus_infrared_var_bound (D m q : ℕ) (hm : 1 ≤ m) (hq : 0 < q)
    {β : ℝ} (hβ : 0 < β) (h : TorusVertex D m → Fin q → ℝ) :
    (pottsTorusGibbs D m q hq β).expect
      (fun σ => (∑ x : TorusVertex D m, ∑ a : Fin q,
        pottsCentred q (σ x) a * torusNegLaplacian D m q h x a) ^ 2) ≤
    (∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin q,
      (h x a - h (torusNext j x) a) ^ 2) / β :=
  fss76_infrared_var_bound_torus D m q hm hβ (fun _ => 1) (pottsCentred q)
    (fun _ => by norm_num) (potts_uniform_sum_pos hq) h

/-- Discrete scalar negative Laplacian `(-Δ g)(x) = ∑_j (2 g(x) - g(x + e_j) - g(x - e_j))`
    on the `D`-dimensional even torus `(ℤ / 2mℤ)^D`. -/
def torusScalarNegLaplacian (D m : ℕ) (g : TorusVertex D m → ℝ) (x : TorusVertex D m) : ℝ :=
  ∑ j : Fin D, (2 * g x - g (torusNext j x) - g (torusPrev j x))

/-- **Single-Colour Potts Scalar Dirichlet-Form Variance Bound (Sections 4–7)**:
    for any colour `c : Fin q` and any scalar test function `g : (ℤ / 2mℤ)^D → ℝ`,
      `E_Potts[(∑_x (1_{σ_x = c} - 1/q) (-Δ g)(x))²] ≤ (1 / β) ∑_{j, x} (g(x) - g(x + e_j))²`. -/
theorem potts_torus_scalar_dirichlet_bound (D m q : ℕ) (hm : 1 ≤ m) (hq : 0 < q)
    {β : ℝ} (hβ : 0 < β) (c : Fin q) (g : TorusVertex D m → ℝ) :
    (pottsTorusGibbs D m q hq β).expect
      (fun σ => (∑ x : TorusVertex D m,
        pottsCentred q (σ x) c * torusScalarNegLaplacian D m g x) ^ 2) ≤
    (∑ j : Fin D, ∑ x : TorusVertex D m, (g x - g (torusNext j x)) ^ 2) / β := by
  let h : TorusVertex D m → Fin q → ℝ := fun x a => if a = c then g x else 0
  have hmain := potts_torus_infrared_var_bound D m q hm hq hβ h
  have hlhs :
      (pottsTorusGibbs D m q hq β).expect
        (fun σ => (∑ x : TorusVertex D m, ∑ a : Fin q,
          pottsCentred q (σ x) a * torusNegLaplacian D m q h x a) ^ 2) =
      (pottsTorusGibbs D m q hq β).expect
        (fun σ => (∑ x : TorusVertex D m,
          pottsCentred q (σ x) c * torusScalarNegLaplacian D m g x) ^ 2) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine congrArg ((pottsTorusGibbs D m q hq β).p σ * ·) (congrArg (· ^ 2) ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single c]
    · refine congrArg (pottsCentred q (σ x) c * ·) ?_
      unfold torusNegLaplacian torusScalarNegLaplacian
      refine Finset.sum_congr rfl fun j _ => by simp [h]
    · intro a _ hac
      have hlap0 : torusNegLaplacian D m q h x a = 0 := by
        unfold torusNegLaplacian
        refine Finset.sum_eq_zero fun j _ => by simp [h, hac]
      rw [hlap0, mul_zero]
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  have hrhs :
      (∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin q, (h x a - h (torusNext j x) a) ^ 2) / β =
      (∑ j : Fin D, ∑ x : TorusVertex D m, (g x - g (torusNext j x)) ^ 2) / β := by
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single c]
    · simp [h]
    · intro a _ hac; simp [h, hac]
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  rw [hlhs, hrhs] at hmain
  exact hmain

end PottsTorusInfrared

/-! ### Part 3: Concrete Infinite-Volume FK Family Asymptotic Renormalization Capstone -/

section InfiniteVolumeCapstone

/-- **Infinite-Volume FK Theorem 1.1 from Asymptotic Block & Sprinkling Estimates**:
    for any concrete infinite-volume FK probability measure family `F : InfiniteVolumeFKFamily`
    satisfying the Sections 2–8 asymptotic bad-block and sprinkling-cut estimates,
    1. the slab and bulk percolation thresholds coincide (`p_hat_c = p_c`), and
    2. for every supercritical `p ∈ (p_c, 1)`, there exists a finite slab thickness `k ≥ 1`
       with strictly positive slab percolation probability `(F.μ p (slabPercolationEvent F.d k)).toReal > 0`. -/
theorem InfiniteVolumeFKFamily.thm_1_1_from_asymptotics (F : InfiniteVolumeFKFamily)
    (hasymp : ∀ p : ℝ, F.toPercolationModel.p_c < p → p < 1 →
      ∃ (k : ℕ → ℕ) (η : ℕ → ℝ) (C ρ : ℝ) (Mcut : ℕ → ℕ),
        (∀ L, 1 ≤ L → 1 ≤ k L) ∧
        (∀ L, 0 ≤ η L) ∧ Tendsto η atTop (nhds 0) ∧
        0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Tendsto Mcut atTop atTop ∧
        (∀ L, 1 ≤ L →
          let δ := η L + 4 * C * ρ ^ (Mcut L)
          δ ≤ 1 / 9 →
          1 - ∑' j : ℕ, ((j + 4 : ℕ) : ℝ) * (3 * δ) ^ (j + 4) ≤
            (F.μ_slab (k L) p (slabPercolationEvent F.d (k L))).toReal)) :
    F.toPercolationModel.p_hat_c = F.toPercolationModel.p_c ∧
    ∀ p : ℝ, F.toPercolationModel.p_c < p → p < 1 →
      ∃ k : ℕ, 1 ≤ k ∧ 0 < (F.μ_slab k p (slabPercolationEvent F.d k)).toReal := by
  have heq : F.toPercolationModel.p_hat_c = F.toPercolationModel.p_c :=
    thm_1_1_from_asymptotic_block_estimates F.toPercolationModel hasymp
  refine ⟨heq, fun p hp1 hp2 => ?_⟩
  rcases hasymp p hp1 hp2 with ⟨k, η, C, ρ, Mcut, hk, hη0, hηlim, hC, hρ0, hρ1, hMlim, hpeierls⟩
  rcases renormalization_scale_exists η C ρ Mcut hη0 hηlim hC hρ0 hρ1 hMlim with
    ⟨L, hL1, hδ0, hδ9⟩
  refine ⟨k L, hk L hL1, ?_⟩
  have hsurv : (8 / 9 : ℝ) ≤ 1 - ∑' j : ℕ, ((j + 4 : ℕ) : ℝ) * (3 * (η L + 4 * C * ρ ^ (Mcut L))) ^ (j + 4) :=
    peierls_2d_positive_survival (η L + 4 * C * ρ ^ (Mcut L)) hδ0 hδ9
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8 / 9) (le_trans hsurv (hpeierls L hL1 hδ9))

end InfiniteVolumeCapstone

end SlabPercolation
