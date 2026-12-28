/-
  SlabPercolation/TorusWatsonIntegral.lean
  =============================================================================
  Zero-axiom, zero-sorry uniform-in-`m` upper bound on the finite-volume
  `D`-dimensional lattice Green's function (Watson integral) `torusWatsonIntegral D m hm`
  for all `D ≥ 3` and `m ≥ 1`, and the resulting uniform FSS76 Long-Range Order
  (spontaneous connectivity ≥ 1/2) theorem for the concrete torus FK model.

  Main Results:
    1. `torusCoordDist`: folded torus coordinate distance `min r (2*m - r) ∈ [0, m]`.
    2. `torusLapEigenvalue_ge_max_sq`:
       `4 * (max_j torusCoordDist(k_j))² / m² ≤ torusLapEigenvalue D m k`.
    3. `card_torusLayer_le`:
       `|{k ∈ 𝕋_{2m}^D | max_j torusCoordDist(k_j) = R}| ≤ 2 * D * (3 * R)^(D - 1)` for `1 ≤ R ≤ m`.
    4. `torusWatsonIntegral_le`:
       For all `D ≥ 3` and `m ≥ 1`,
       `torusWatsonIntegral D m hm ≤ (D * 3^(D - 1) : ℝ) / (2^(D + 1) : ℝ)`.
    5. `torus_fk_uniform_lro_of_large_p`:
       For all `D ≥ 3`, `q ≥ 2`, `m ≥ 1`, and `p` satisfying
       `1 - Real.exp (-(2 * q² * C_D / (q - 1))) ≤ p < 1`,
       `1 / 2 ≤ (1 / |𝕋_{2m}^D|²) * ∑ x, ∑ y, ϕ_TorusFK(x ↔ y)`.
-/

import SlabPercolation.TorusFourierInfrared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ## Section 1: Folded Torus Coordinate Distance & Eigenvalue Lower Bound -/

section EigenvalueLowerBound

/-- Folded coordinate distance on `Fin (2 * m)`: `min r (2 * m - r) ∈ {0, ..., m}`. -/
def torusCoordDist (m : ℕ) (r : Fin (2 * m)) : ℕ :=
  min r.val (2 * m - r.val)

lemma torusCoordDist_le_m {m : ℕ} (r : Fin (2 * m)) :
    torusCoordDist m r ≤ m := by
  unfold torusCoordDist
  have hr : r.val < 2 * m := r.isLt
  omega

lemma cos_pi_mul_torusCoordDist {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m)) :
    Real.cos (Real.pi * (r.val : ℝ) / (m : ℝ)) =
      Real.cos (Real.pi * ((torusCoordDist m r : ℕ) : ℝ) / (m : ℝ)) := by
  unfold torusCoordDist
  by_cases h : r.val ≤ 2 * m - r.val
  · simp [min_eq_left h]
  · simp only [min_eq_right (le_of_not_ge h)]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hsub : ((2 * m - r.val : ℕ) : ℝ) = 2 * (m : ℝ) - (r.val : ℝ) := by
      rw [Nat.cast_sub (le_of_lt r.isLt)]; push_cast; ring
    have harg :
        Real.pi * ((2 * m - r.val : ℕ) : ℝ) / (m : ℝ) =
        2 * Real.pi - Real.pi * (r.val : ℝ) / (m : ℝ) := by
      rw [hsub]; field_simp [hm_ne]
    rw [harg, Real.cos_two_pi_sub]

/-- Single-coordinate eigenvalue lower bound via Jordan's inequality `2t/π ≤ sin t`:
    `4 * (torusCoordDist m r)² / m² ≤ 2 * (1 - cos (π * r / m))`. -/
lemma coord_eigenvalue_ge_dist_sq {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m)) :
    4 * ((torusCoordDist m r : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
      2 * (1 - Real.cos (Real.pi * (r.val : ℝ) / (m : ℝ))) := by
  rw [cos_pi_mul_torusCoordDist hm r]
  set s : ℝ := ((torusCoordDist m r : ℕ) : ℝ)
  set θ : ℝ := Real.pi * s / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hs_le : s ≤ (m : ℝ) := by dsimp [s]; exact_mod_cast torusCoordDist_le_m r
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hhalf_nn : 0 ≤ θ / 2 := by dsimp [θ]; positivity
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) * 2) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hjordan : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin hhalf_nn hhalf_le
  have hsimp : (2 / Real.pi) * (θ / 2) = s / (m : ℝ) := by
    dsimp [θ]; field_simp [hpi_pos.ne', hm_pos.ne']
  rw [hsimp] at hjordan
  have hsq : (s / (m : ℝ)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjordan 2
  have htrig : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hcos2 := Real.cos_two_mul (θ / 2)
    have h2eq : 2 * (θ / 2) = θ := by ring
    rw [h2eq] at hcos2
    have hpyth := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith
  rw [htrig]
  rw [div_pow] at hsq
  rw [mul_div_assoc]
  linarith

/-- Sup-norm distance `max_j torusCoordDist m (k j)` on `𝕋_{2m}^D`. -/
def torusMaxDist {D m : ℕ} (k : TorusVertex D m) : ℕ :=
  Finset.univ.sup (fun j : Fin D => torusCoordDist m (k j))

lemma torusMaxDist_le_m {D m : ℕ} (k : TorusVertex D m) :
    torusMaxDist k ≤ m := by
  unfold torusMaxDist
  apply Finset.sup_le
  intro j _
  exact torusCoordDist_le_m (k j)

lemma torusMaxDist_pos_of_ne_zero {D m : ℕ} (hm : 1 ≤ m) {k : TorusVertex D m}
    (hk : k ≠ torusZeroMode D m hm) :
    1 ≤ torusMaxDist k := by
  have hex : ∃ j : Fin D, (k j).val ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk
    funext j
    exact Fin.ext (hall j)
  rcases hex with ⟨j₀, hj₀⟩
  have hd : 1 ≤ torusCoordDist m (k j₀) := by
    unfold torusCoordDist
    have hlt := (k j₀).isLt
    omega
  exact le_trans hd (Finset.le_sup (f := fun j : Fin D => torusCoordDist m (k j)) (Finset.mem_univ j₀))

/-- Discrete Laplacian eigenvalue lower bound by the sup-norm distance squared:
    `4 * (torusMaxDist k)² / m² ≤ torusLapEigenvalue D m k`. -/
theorem torusLapEigenvalue_ge_max_sq {D m : ℕ} (hm : 1 ≤ m) (k : TorusVertex D m) :
    4 * ((torusMaxDist k : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ torusLapEigenvalue D m k := by
  by_cases hD : D = 0
  · subst hD
    simp [torusMaxDist, torusLapEigenvalue]
  · have hne : (Finset.univ : Finset (Fin D)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hD⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_eq⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin D => torusCoordDist m (k j))
    have hcoord := coord_eigenvalue_ge_dist_sq hm (k j₀)
    have hle_sum :
        2 * (1 - Real.cos (Real.pi * ((k j₀).val : ℝ) / (m : ℝ))) ≤
        torusLapEigenvalue D m k := by
      unfold torusLapEigenvalue
      apply Finset.single_le_sum (f := fun j : Fin D =>
        2 * (1 - Real.cos (Real.pi * ((k j).val : ℝ) / (m : ℝ))))
      · intro j _; linarith [Real.cos_le_one (Real.pi * ((k j).val : ℝ) / (m : ℝ))]
      · exact Finset.mem_univ j₀
    have hmax_eq : torusMaxDist k = torusCoordDist m (k j₀) := hj₀_eq
    rw [hmax_eq]
    exact le_trans hcoord hle_sum

end EigenvalueLowerBound

/-! ## Section 2: Combinatorial Counting of Torus Shells & Uniform Watson Integral Bound -/

section WatsonIntegralBound

/-- 1D bound: `|{r : Fin (2*m) | torusCoordDist m r ≤ R}| ≤ 3 * R` for `R ≥ 1`. -/
lemma card_torusCoordDist_le {m R : ℕ} (hR : 1 ≤ R) :
    (Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r ≤ R)).card ≤ 3 * R := by
  let S1 : Finset (Fin (2 * m)) := Finset.univ.filter (fun r => r.val ≤ R)
  let S2 : Finset (Fin (2 * m)) := Finset.univ.filter (fun r => 2 * m - R ≤ r.val)
  have hsub : Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r ≤ R) ⊆ S1 ∪ S2 := by
    intro r hr
    rw [Finset.mem_filter] at hr; have hr' := hr.2; unfold torusCoordDist at hr'
    simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt := r.isLt
    by_cases h1 : r.val ≤ 2 * m - r.val
    · left; rw [min_eq_left h1] at hr'; exact hr'
    · right; rw [min_eq_right (le_of_not_ge h1)] at hr'; omega
  have hc1 : S1.card ≤ R + 1 := by
    calc S1.card
        = (S1.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (R + 1)).card := by
          apply Finset.card_le_card
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr (by omega)
      _ = R + 1 := Finset.card_range _
  have hc2 : S2.card ≤ R := by
    calc S2.card
        = (S2.image (fun r : Fin (2 * m) => 2 * m - 1 - r.val)).card := by
          apply (Finset.card_image_of_injective _ ?_).symm
          intro a b hab
          have ha := a.isLt; have hb := b.isLt
          dsimp only at hab; exact Fin.ext (by omega)
      _ ≤ (Finset.range R).card := by
          apply Finset.card_le_card
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hlt := r.isLt
          exact Finset.mem_range.mpr (by omega)
      _ = R := Finset.card_range _
  calc (Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r ≤ R)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ (R + 1) + R := add_le_add hc1 hc2
    _ ≤ 3 * R := by omega

/-- 1D bound: `|{r : Fin (2*m) | torusCoordDist m r = R}| ≤ 2` for every `R`. -/
lemma card_torusCoordDist_eq_le_two {m R : ℕ} :
    (Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r = R)).card ≤ 2 := by
  by_cases hR : R < 2 * m
  · let a : Fin (2 * m) := ⟨R, hR⟩
    let b : Fin (2 * m) := ⟨(2 * m - R) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hsub : Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r = R) ⊆ {a, b} := by
      intro r hr
      rw [Finset.mem_filter] at hr; have hr' := hr.2; unfold torusCoordDist at hr'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hlt := r.isLt
      by_cases h1 : r.val = R
      · left; exact Fin.ext h1
      · right
        have h2 : 2 * m - r.val = R := by
          rcases min_cases r.val (2 * m - r.val) with ⟨hm1, _⟩ | ⟨hm2, _⟩
          · exact absurd (hm1.symm.trans hr') h1
          · exact hm2.symm.trans hr'
        have h3 : r.val = 2 * m - R := by omega
        apply Fin.ext
        dsimp [b]
        rw [← h3, Nat.mod_eq_of_lt hlt]
    calc (Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r = R)).card
        ≤ ({a, b} : Finset (Fin (2 * m))).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · have hemp : Finset.univ.filter (fun r : Fin (2 * m) => torusCoordDist m r = R) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold torusCoordDist
      have hlt := r.isLt
      omega
    simp [hemp]

/-- Shell counting on `𝕋_{2m}^D`:
    `|{k | torusMaxDist k = R}| ≤ 2 * D * (3 * R)^(D - 1)` for `D ≥ 1`, `R ≥ 1`. -/
theorem card_torusLayer_le {D m R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    (Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R)).card ≤
      2 * D * (3 * R) ^ (D - 1) := by
  let A (j₀ : Fin D) : Finset (TorusVertex D m) :=
    Finset.univ.filter (fun k => torusCoordDist m (k j₀) = R ∧ ∀ j : Fin D, torusCoordDist m (k j) ≤ R)
  have hcover : Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R) ⊆
      Finset.univ.biUnion A := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hne : (Finset.univ : Finset (Fin D)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin D => torusCoordDist m (k j))
    refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [← hj₀]; exact hk, fun j => ?_⟩
    rw [← hk]
    exact Finset.le_sup (f := fun j : Fin D => torusCoordDist m (k j)) (Finset.mem_univ j)
  have hcard_A : ∀ j₀ : Fin D, (A j₀).card ≤ 2 * (3 * R) ^ (D - 1) := by
    intro j₀
    let T1 : Finset (Fin (2 * m)) := Finset.univ.filter (fun r => torusCoordDist m r = R)
    let T2 : Finset (Fin (2 * m)) := Finset.univ.filter (fun r => torusCoordDist m r ≤ R)
    let dom := T1 ×ˢ (Fintype.piFinset (fun (_ : {j : Fin D // j ≠ j₀}) => T2))
    let f : TorusVertex D m → Fin (2 * m) × ({j : Fin D // j ≠ j₀} → Fin (2 * m)) :=
      fun k => (k j₀, fun j => k j.val)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext j
      by_cases hj : j = j₀
      · subst hj; exact h1
      · exact congrFun h2 ⟨j, hj⟩
    have hmaps : (A j₀).image f ⊆ dom := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩
      · exact Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2 j.val⟩
    calc (A j₀).card
        = ((A j₀).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ dom.card := Finset.card_le_card hmaps
      _ = T1.card * (∏ _j : {j : Fin D // j ≠ j₀}, T2.card) := by
          simp [dom, Finset.card_product, Fintype.card_piFinset]
      _ = T1.card * T2.card ^ (Fintype.card {j : Fin D // j ≠ j₀}) := by
          simp [Finset.prod_const]
      _ = T1.card * T2.card ^ (D - 1) := by
          have hc : Fintype.card {j : Fin D // j ≠ j₀} = D - 1 := by
            simp [Fintype.card_subtype_compl]
          rw [hc]
      _ ≤ 2 * (3 * R) ^ (D - 1) := by
          exact Nat.mul_le_mul card_torusCoordDist_eq_le_two
            (Nat.pow_le_pow_left (card_torusCoordDist_le hR) _)
  calc (Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R)).card
      ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hcover
    _ ≤ ∑ j₀ : Fin D, (A j₀).card := Finset.card_biUnion_le
    _ ≤ ∑ _j₀ : Fin D, (2 * (3 * R) ^ (D - 1)) := Finset.sum_le_sum fun j₀ _ => hcard_A j₀
    _ = 2 * D * (3 * R) ^ (D - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- Explicit uniform-in-`m` constant for the `D`-dimensional finite-volume Watson integral. -/
noncomputable def watsonConst (D : ℕ) : ℝ :=
  ((D : ℝ) * (3 : ℝ) ^ (D - 1)) / ((2 : ℝ) ^ (D + 1))

lemma watsonConst_pos {D : ℕ} (hD : 3 ≤ D) : 0 < watsonConst D := by
  unfold watsonConst
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  positivity

/-- **Uniform-in-`m` Upper Bound on the Finite-Volume `D`-Dimensional Watson Integral (`D ≥ 3`)**:
    For every `D ≥ 3` and every torus half-length `m ≥ 1`:
    `torusWatsonIntegral D m hm ≤ (D * 3^(D - 1)) / 2^(D + 1)`. -/
theorem torusWatsonIntegral_le {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    torusWatsonIntegral D m hm ≤ watsonConst D := by
  unfold torusWatsonIntegral watsonConst
  have hcard_eq : (Fintype.card (TorusVertex D m) : ℝ) = ((2 : ℝ) ^ D) * ((m : ℝ) ^ D) := by
    rw [card_torusVertex_eq]
    push_cast
    rw [mul_pow]
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [hcard_eq]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  -- Partition `univ.erase 0` by shells `R = torusMaxDist k ∈ Icc 1 m`.
  have hsum_shells :
      ∑ k ∈ Finset.univ.erase (torusZeroMode D m hm), (1 / torusLapEigenvalue D m k) =
      ∑ R ∈ Finset.Icc 1 m,
        ∑ k ∈ Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R),
          (1 / torusLapEigenvalue D m k) := by
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_filter, true_and]
      constructor
      · intro hk
        exact ⟨torusMaxDist k, ⟨torusMaxDist_pos_of_ne_zero hm hk, torusMaxDist_le_m k⟩, rfl⟩
      · rintro ⟨R, ⟨hR1, _⟩, hkeq⟩ h0
        rw [h0] at hkeq
        have hz : torusMaxDist (torusZeroMode D m hm) = 0 := by
          simp [torusMaxDist, torusZeroMode, torusCoordDist]
        omega
    · intro R₁ _ R₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hne (hk1.symm.trans hk2)
  -- Bound each shell by `card_torusLayer_le * (m² / (4 R²))`.
  have hshell_ub : ∀ R ∈ Finset.Icc 1 m,
      ∑ k ∈ Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R),
        (1 / torusLapEigenvalue D m k) ≤
      ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ 2 * ((R : ℝ) ^ (D - 3)) := by
    intro R hRmem
    have hR1 : 1 ≤ R := (Finset.mem_Icc.mp hRmem).1
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpt : ∀ k ∈ Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R),
        1 / torusLapEigenvalue D m k ≤ (m : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hlam_ge := torusLapEigenvalue_ge_max_sq hm k
      rw [hk] at hlam_ge
      have hlb_pos : 0 < 4 * (R : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
      have hinv := one_div_le_one_div_of_le hlb_pos hlam_ge
      have hrew : 1 / (4 * (R : ℝ) ^ 2 / (m : ℝ) ^ 2) = (m : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2) := by
        field_simp [hR_pos.ne', hm_pos.ne']
      linarith
    have hsum_pt := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum_pt
    have hcard_R :
        ((Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R)).card : ℝ) ≤
        2 * (D : ℝ) * ((3 : ℝ) * (R : ℝ)) ^ (D - 1) := by
      exact_mod_cast card_torusLayer_le (by omega : 1 ≤ D) hR1
    have hmul := mul_le_mul_of_nonneg_right hcard_R
      (by positivity : 0 ≤ (m : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2))
    have hpow_R : ((R : ℝ) ^ (D - 1)) / ((R : ℝ) ^ 2) = (R : ℝ) ^ (D - 3) := by
      have hexp : D - 1 = (D - 3) + 2 := by omega
      rw [hexp, pow_add]
      field_simp [hR_pos.ne']
    have halg :
        2 * (D : ℝ) * ((3 : ℝ) * (R : ℝ)) ^ (D - 1) * ((m : ℝ) ^ 2 / (4 * (R : ℝ) ^ 2)) =
        ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ 2 * ((R : ℝ) ^ (D - 3)) := by
      rw [mul_pow, ← hpow_R]
      ring
    linarith [hsum_pt, hmul, halg]
  -- Sum over `R = 1..m`, using `R^(D - 3) ≤ m^(D - 3)` for `D ≥ 3`.
  have hsum_ub :
      ∑ k ∈ Finset.univ.erase (torusZeroMode D m hm), (1 / torusLapEigenvalue D m k) ≤
      ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ D := by
    rw [hsum_shells]
    calc ∑ R ∈ Finset.Icc 1 m,
          ∑ k ∈ Finset.univ.filter (fun k : TorusVertex D m => torusMaxDist k = R),
            (1 / torusLapEigenvalue D m k)
        ≤ ∑ R ∈ Finset.Icc 1 m,
            ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ 2 * ((R : ℝ) ^ (D - 3)) :=
          Finset.sum_le_sum hshell_ub
      _ ≤ ∑ _R ∈ Finset.Icc 1 m,
            ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ 2 * ((m : ℝ) ^ (D - 3)) := by
          apply Finset.sum_le_sum
          intro R hRmem
          have hRm : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hRmem).2
          have hpow : (R : ℝ) ^ (D - 3) ≤ (m : ℝ) ^ (D - 3) :=
            pow_le_pow_left₀ (Nat.cast_nonneg R) hRm _
          have hc_nn : 0 ≤ ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hpow hc_nn
      _ = ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ D := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard_icc : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
          rw [hcard_icc]
          have hpow_m : (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (D - 3)) = (m : ℝ) ^ D := by
            have hexp : 1 + (2 + (D - 3)) = D := by omega
            calc (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (D - 3))
                = (m : ℝ) ^ 1 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (D - 3)) := by rw [pow_one]
              _ = (m : ℝ) ^ (1 + (2 + (D - 3))) := by rw [← pow_add, ← pow_add]
              _ = (m : ℝ) ^ D := by rw [hexp]
          calc (m : ℝ) * ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2 * (m : ℝ) ^ 2 * (m : ℝ) ^ (D - 3))
              = ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * ((m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (D - 3))) := by ring
            _ = ((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ D := by rw [hpow_m]
  have hdiv := div_le_div_of_nonneg_right hsum_ub hcard_pos.le
  rw [hcard_eq] at hdiv
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrhs_simp :
      (((D : ℝ) * (3 : ℝ) ^ (D - 1) / 2) * (m : ℝ) ^ D) / ((2 : ℝ) ^ D * (m : ℝ) ^ D) =
      ((D : ℝ) * (3 : ℝ) ^ (D - 1)) / ((2 : ℝ) ^ (D + 1)) := by
    rw [pow_succ]
    field_simp [hm_pos.ne']
  rw [hrhs_simp] at hdiv
  rw [hcard_eq]
  exact hdiv

/-- **Uniform-in-`m` FSS76 Long-Range Order (Spontaneous Connectivity ≥ 1/2) on `𝕋_{2m}^D` (`D ≥ 3`)**:
    For every dimension `D ≥ 3`, integer cluster weight `q ≥ 2`, and bond probability `p ∈ (0, 1)`
    satisfying `2 * q² * watsonConst D / (q - 1) ≤ -Real.log (1 - p)`, the volume-averaged
    torus FK connectivity is at least `1 / 2` uniformly for all `m ≥ 1`. -/
theorem torus_fk_uniform_lro_of_large_p (D q : ℕ) (hD : 3 ≤ D) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 2 * (q : ℝ) ^ 2 * watsonConst D / ((q : ℝ) - 1) ≤ -Real.log (1 - p))
    (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / 2 ≤
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        torusFKConnProb D m q (by omega) hp0 hp1 x y) /
      ((Fintype.card (TorusVertex D m) : ℝ) ^ 2) := by
  have hlro := torus_fk_long_range_order_lb D m q hm hq hp0 hp1
  have hw := torusWatsonIntegral_le hD hm
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hβ_pos : 0 < -Real.log (1 - p) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))
  have hcoef_nn : 0 ≤ (q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p))) := by positivity
  have hstep1 :
      ((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p)))) * torusWatsonIntegral D m hm ≤
      ((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p)))) * watsonConst D :=
    mul_le_mul_of_nonneg_left hw hcoef_nn
  have hstep2 :
      ((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p)))) * watsonConst D ≤ 1 / 2 := by
    have hmul : 2 * (q : ℝ) ^ 2 * watsonConst D ≤ ((q : ℝ) - 1) * (-Real.log (1 - p)) := by
      rw [div_le_iff₀ hq_sub] at hβ
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

end WatsonIntegralBound

end SlabPercolation
