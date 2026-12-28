/-
  SlabPercolation/TorusLongRangeOrder.lean
  =============================================================================
  Zero-axiom, zero-sorry physical consequences of the FSS76 uniform long-range
  order theorem (`TorusWatsonIntegral.torus_fk_uniform_lro_of_large_p`) on the
  concrete `D`-dimensional torus `𝕋_{2m}^D`:

    1. `torusFKConnProb_nonneg` & `torusFKConnProb_le_one`: `0 ≤ ϕ(x ↔ y) ≤ 1`.
    2. `torusAddEquiv`: coordinatewise addition automorphism on `𝕋_{2m}^D`.
    3. `torusFKConnProb_add_right`: exact translation invariance
       `ϕ_TorusFK(x + v ↔ y + v) = ϕ_TorusFK(x ↔ y)`.
    4. `torus_fk_susceptibility_lb`: diverging finite-volume susceptibility
       `(2 * m) ^ D / 2 ≤ ∑ y, ϕ_TorusFK(0 ↔ y)` for all `m ≥ 1` (`D ≥ 3, q ≥ 2`, large `p`).
    5. `torus_fk_exists_far_conn`: uniform non-decaying connectivity at arbitrarily
       large distance: for every `R ≥ 1` and every `m ≥ 1` with `4 * (3 * R) ^ D ≤ (2 * m) ^ D`,
       `∃ y, R < torusMaxDist y ∧ 1 / 4 ≤ ϕ_TorusFK(0 ↔ y)`.
-/

import SlabPercolation.TorusWatsonIntegral

open scoped BigOperators
open Finset

namespace SlabPercolation

/-! ## Section 1: Basic Bounds & Exact Translation Invariance of `torusFKConnProb` -/

section TorusTranslationInvariance

lemma torusFKConnProb_nonneg (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : TorusVertex D m) :
    0 ≤ torusFKConnProb D m q hq hp0 hp1 x y := by
  classical
  unfold torusFKConnProb FinDist.expect
  apply Finset.sum_nonneg
  intro ω _
  apply mul_nonneg
  · exact (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).nonneg ω
  · dsimp only; split_ifs <;> norm_num

lemma torusFKConnProb_le_one (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : TorusVertex D m) :
    torusFKConnProb D m q hq hp0 hp1 x y ≤ 1 := by
  classical
  unfold torusFKConnProb FinDist.expect
  calc ∑ ω : TorusEdge D m → Bool,
        (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).p ω *
          (if (openGraph (torusEdgeEnds D m) ω).Reachable x y then (1 : ℝ) else 0)
      ≤ ∑ ω : TorusEdge D m → Bool,
        (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).p ω * 1 := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left
        · split_ifs <;> norm_num
        · exact (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).nonneg ω
    _ = 1 := by
        simp_rw [mul_one]
        exact (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).sum_eq_one

/-- Componentwise modular addition on `Fin (2 * m)` (`m ≥ 1`). -/
def ringAdd {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(a.val + b.val) % (2 * m), Nat.mod_lt _ (by omega)⟩

/-- Componentwise modular negation on `Fin (2 * m)` (`m ≥ 1`). -/
def ringNeg {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(2 * m - a.val) % (2 * m), Nat.mod_lt _ (by omega)⟩

lemma ringAdd_ringNeg {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m)) :
    ringAdd hm (ringAdd hm a b) (ringNeg hm b) = a := by
  apply Fin.ext
  dsimp [ringAdd, ringNeg]
  have hb : b.val < 2 * m := b.isLt
  have ha : a.val < 2 * m := a.isLt
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  have hsum : b.val + (2 * m - b.val) = 2 * m := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma ringAdd_ringNeg_left {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m)) :
    ringAdd hm (ringAdd hm a (ringNeg hm b)) b = a := by
  apply Fin.ext
  dsimp [ringAdd, ringNeg]
  have hb : b.val < 2 * m := b.isLt
  have ha : a.val < 2 * m := a.isLt
  rw [Nat.mod_add_mod, Nat.add_right_comm, Nat.add_mod_mod, Nat.add_assoc]
  have hsum : b.val + (2 * m - b.val) = 2 * m := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma ringAdd_ringNext {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m)) :
    ringAdd hm (ringNext m a) b = ringNext m (ringAdd hm a b) := by
  apply Fin.ext
  dsimp [ringAdd, ringNext]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((a.val + b.val) % (2 * m)),
      Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- Translation bijection `x ↦ x + v` on `TorusVertex D m`. -/
def torusAddEquiv {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m) :
    TorusVertex D m ≃ TorusVertex D m where
  toFun x j := ringAdd hm (x j) (v j)
  invFun x j := ringAdd hm (x j) (ringNeg hm (v j))
  left_inv x := funext fun j => ringAdd_ringNeg hm (x j) (v j)
  right_inv x := funext fun j => ringAdd_ringNeg_left hm (x j) (v j)

lemma torusAddEquiv_torusNext {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m)
    (j : Fin D) (x : TorusVertex D m) :
    torusAddEquiv hm v (torusNext j x) = torusNext j (torusAddEquiv hm v x) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [torusAddEquiv, torusNext, Equiv.coe_fn_mk, Function.update_self]
    exact ringAdd_ringNext hm (x i) (v i)
  · simp only [torusAddEquiv, torusNext, Equiv.coe_fn_mk, Function.update_of_ne hi]

/-- Edge translation bijection `(j, x) ↦ (j, x + v)` on `TorusEdge D m`. -/
def torusEdgeAddEquiv {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m) :
    TorusEdge D m ≃ TorusEdge D m :=
  Equiv.prodCongr (Equiv.refl (Fin D)) (torusAddEquiv hm v)

lemma torusEdgeEnds_shift {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m) (e : TorusEdge D m) :
    torusEdgeEnds D m (torusEdgeAddEquiv hm v e) =
      (torusAddEquiv hm v (torusEdgeEnds D m e).1, torusAddEquiv hm v (torusEdgeEnds D m e).2) := by
  rcases e with ⟨j, x⟩
  simp only [torusEdgeEnds, torusEdgeAddEquiv, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply]
  exact Prod.ext rfl (torusAddEquiv_torusNext hm v j x).symm

/-- `openGraph` respects torus translation as a graph isomorphism. -/
def openGraphShiftIso {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m)
    (ω : TorusEdge D m → Bool) :
    openGraph (torusEdgeEnds D m) ω ≃g
      openGraph (torusEdgeEnds D m) (fun e => ω ((torusEdgeAddEquiv hm v).symm e)) where
  toEquiv := torusAddEquiv hm v
  map_rel_iff' := by
    intro a b
    dsimp only [openGraph, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, e, he_open, he_ends⟩
      refine ⟨fun h => hne (congrArg _ h), (torusEdgeAddEquiv hm v).symm e, he_open, ?_⟩
      have hsh := torusEdgeEnds_shift hm v ((torusEdgeAddEquiv hm v).symm e)
      rw [Equiv.apply_symm_apply] at hsh
      rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [hsh] at h1 h2
        exact ⟨(torusAddEquiv hm v).injective h1, (torusAddEquiv hm v).injective h2⟩
      · right
        rw [hsh] at h1 h2
        exact ⟨(torusAddEquiv hm v).injective h1, (torusAddEquiv hm v).injective h2⟩
    · rintro ⟨hne, e, he_open, he_ends⟩
      refine ⟨fun h => hne ((torusAddEquiv hm v).injective h), torusEdgeAddEquiv hm v e, ?_, ?_⟩
      · simpa using he_open
      · have hsh := torusEdgeEnds_shift hm v e
        rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [hsh, h1, h2]; exact ⟨rfl, rfl⟩
        · right; rw [hsh, h1, h2]; exact ⟨rfl, rfl⟩

lemma compCount_shift {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m) (ω : TorusEdge D m → Bool) :
    compCount (torusEdgeEnds D m) (fun e => ω ((torusEdgeAddEquiv hm v).symm e)) =
      compCount (torusEdgeEnds D m) ω := by
  classical
  unfold compCount
  have heq : (openGraph (torusEdgeEnds D m) (fun e => ω ((torusEdgeAddEquiv hm v).symm e))).ConnectedComponent ≃
      (openGraph (torusEdgeEnds D m) ω).ConnectedComponent :=
    (openGraphShiftIso hm v ω).symm.connectedComponentEquiv
  convert Fintype.card_congr heq

lemma fkWeight_shift {D m : ℕ} (hm : 1 ≤ m) (v : TorusVertex D m) (p q : ℝ)
    (ω : TorusEdge D m → Bool) :
    fkWeight (torusEdgeEnds D m) p q (fun e => ω ((torusEdgeAddEquiv hm v).symm e)) =
      fkWeight (torusEdgeEnds D m) p q ω := by
  unfold fkWeight
  rw [compCount_shift hm v ω]
  congr 1
  refine Fintype.prod_equiv (torusEdgeAddEquiv hm v).symm _ _ fun e => ?_
  rfl

/-- **Exact Translation Invariance of Torus FK Two-Point Connectivity**:
    `ϕ_TorusFK(x + v ↔ y + v) = ϕ_TorusFK(x ↔ y)` for all `x, y, v ∈ 𝕋_{2m}^D`. -/
theorem torusFKConnProb_shift (D m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v x y : TorusVertex D m) :
    torusFKConnProb D m q hq hp0 hp1 (torusAddEquiv hm v x) (torusAddEquiv hm v y) =
      torusFKConnProb D m q hq hp0 hp1 x y := by
  classical
  unfold torusFKConnProb FinDist.expect fkDist
  let eConf : (TorusEdge D m → Bool) ≃ (TorusEdge D m → Bool) :=
    Equiv.arrowCongr (torusEdgeAddEquiv hm v) (Equiv.refl Bool)
  have hZ : (∑ ω : TorusEdge D m → Bool, fkWeight (torusEdgeEnds D m) p (q : ℝ) (eConf ω)) =
      ∑ ω : TorusEdge D m → Bool, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω :=
    Fintype.sum_equiv eConf _ _ fun _ => rfl
  refine (Fintype.sum_equiv eConf _ _ fun ω => ?_).symm
  have hw : fkWeight (torusEdgeEnds D m) p (q : ℝ) (eConf ω) =
      fkWeight (torusEdgeEnds D m) p (q : ℝ) ω :=
    fkWeight_shift hm v p (q : ℝ) ω
  have hreach : (openGraph (torusEdgeEnds D m) (eConf ω)).Reachable
        (torusAddEquiv hm v x) (torusAddEquiv hm v y) ↔
      (openGraph (torusEdgeEnds D m) ω).Reachable x y := by
    exact (openGraphShiftIso hm v ω).reachable_iff
  dsimp only
  rw [hw]
  congr 1
  by_cases hr : (openGraph (torusEdgeEnds D m) ω).Reachable x y
  · have hr' := hreach.mpr hr
    simp [hr, hr']
  · have hr' : ¬ (openGraph (torusEdgeEnds D m) (eConf ω)).Reachable
        (torusAddEquiv hm v x) (torusAddEquiv hm v y) := fun h => hr (hreach.mp h)
    simp [hr, hr']

end TorusTranslationInvariance

/-! ## Section 2: Diverging FK Susceptibility & Uniform Far Connectivity (`D ≥ 3`) -/

section TorusDivergingSusceptibility

/-- By translation invariance, the double average of `ϕ_TorusFK(x ↔ y)` equals the
    origin-anchored susceptibility divided by `|𝕋_{2m}^D|`. -/
lemma torus_fk_double_avg_eq_origin_avg (D m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
      torusFKConnProb D m q hq hp0 hp1 x y) /
      ((Fintype.card (TorusVertex D m) : ℝ) ^ 2) =
    (∑ y : TorusVertex D m, torusFKConnProb D m q hq hp0 hp1 (torusZeroMode D m hm) y) /
      (Fintype.card (TorusVertex D m) : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [card_torusVertex_eq]
    exact_mod_cast pow_pos (by omega : 0 < 2 * m) D
  have hrow : ∀ x : TorusVertex D m,
      ∑ y : TorusVertex D m, torusFKConnProb D m q hq hp0 hp1 x y =
      ∑ y : TorusVertex D m, torusFKConnProb D m q hq hp0 hp1 (torusZeroMode D m hm) y := by
    intro x
    refine (Fintype.sum_equiv (torusAddEquiv hm x) _ _ fun y => ?_).symm
    have hx0 : torusAddEquiv hm x (torusZeroMode D m hm) = x := by
      funext j
      apply Fin.ext
      change (0 + (x j).val) % (2 * m) = (x j).val
      rw [zero_add, Nat.mod_eq_of_lt (x j).isLt]
    rw [← torusFKConnProb_shift D m q hm hq hp0 hp1 x (torusZeroMode D m hm) y, hx0]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  field_simp [hcard_pos.ne']

/-- **Diverging Finite-Volume FK Susceptibility on `𝕋_{2m}^D` (`D ≥ 3, q ≥ 2`, large `p`)**:
    `((2 * m) ^ D : ℝ) / 2 ≤ ∑ y, ϕ_TorusFK(0 ↔ y)` for every `m ≥ 1`. -/
theorem torus_fk_susceptibility_lb (D q : ℕ) (hD : 3 ≤ D) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 2 * (q : ℝ) ^ 2 * watsonConst D / ((q : ℝ) - 1) ≤ -Real.log (1 - p))
    (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m) ^ D : ℝ) / 2 ≤
      ∑ y : TorusVertex D m, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y := by
  have hlro := torus_fk_uniform_lro_of_large_p D q hD hq hp0 hp1 hβ m hm
  rw [torus_fk_double_avg_eq_origin_avg D m q hm (by omega) hp0 hp1] at hlro
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [card_torusVertex_eq]
    exact_mod_cast pow_pos (by omega : 0 < 2 * m) D
  have hmul := mul_le_mul_of_nonneg_right hlro hcard_pos.le
  rw [div_mul_cancel₀ _ hcard_pos.ne'] at hmul
  have hcard_eq : (Fintype.card (TorusVertex D m) : ℝ) = ((2 * m) ^ D : ℝ) := by
    rw [card_torusVertex_eq]; push_cast; rfl
  rw [hcard_eq] at hmul
  linarith

/-- Volume of the closed sup-norm ball `{y ∈ 𝕋_{2m}^D | torusMaxDist y ≤ R}` is at most `(3 * R)^D`. -/
lemma card_torusBall_le {D m R : ℕ} (hR : 1 ≤ R) :
    (Finset.univ.filter (fun y : TorusVertex D m => torusMaxDist y ≤ R)).card ≤ (3 * R) ^ D := by
  let T : Finset (Fin (2 * m)) := Finset.univ.filter (fun r => torusCoordDist m r ≤ R)
  have hsub : Finset.univ.filter (fun y : TorusVertex D m => torusMaxDist y ≤ R) ⊆
      Fintype.piFinset (fun (_ : Fin D) => T) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine Fintype.mem_piFinset.mpr fun j => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Finset.le_sup (f := fun i : Fin D => torusCoordDist m (y i)) (Finset.mem_univ j)) hy⟩
  calc (Finset.univ.filter (fun y : TorusVertex D m => torusMaxDist y ≤ R)).card
      ≤ (Fintype.piFinset (fun (_ : Fin D) => T)).card := Finset.card_le_card hsub
    _ = ∏ _j : Fin D, T.card := by simp [Fintype.card_piFinset]
    _ = T.card ^ D := by simp [Finset.prod_const]
    _ ≤ (3 * R) ^ D := Nat.pow_le_pow_left (card_torusCoordDist_le hR) D

/-- **Uniform Non-Decaying Far Connectivity on `𝕋_{2m}^D` (`D ≥ 3, q ≥ 2`, large `p`)**:
    For every distance `R ≥ 1` and every torus half-length `m ≥ 1` with `4 * (3 * R) ^ D ≤ (2 * m) ^ D`,
    there exists a vertex `y` strictly outside the sup-norm ball of radius `R` such that
    `1 / 4 ≤ ϕ_TorusFK(0 ↔ y)`. -/
theorem torus_fk_exists_far_conn (D q : ℕ) (hD : 3 ≤ D) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 2 * (q : ℝ) ^ 2 * watsonConst D / ((q : ℝ) - 1) ≤ -Real.log (1 - p))
    {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) (hsize : 4 * (3 * R) ^ D ≤ (2 * m) ^ D) :
    ∃ y : TorusVertex D m, R < torusMaxDist y ∧
      (1 : ℝ) / 4 ≤ torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y := by
  let B : Finset (TorusVertex D m) := Finset.univ.filter (fun y => torusMaxDist y ≤ R)
  let Bcomp : Finset (TorusVertex D m) := Finset.univ.filter (fun y => R < torusMaxDist y)
  have hsusc := torus_fk_susceptibility_lb D q hD hq hp0 hp1 hβ m hm
  have hsplit :
      ∑ y : TorusVertex D m, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y =
      (∑ y ∈ B, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y) +
      (∑ y ∈ Bcomp, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y) := by
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_univ, Finset.mem_union, B, Bcomp, Finset.mem_filter, true_and, true_iff]
      omega
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [B, Bcomp, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      omega
  have hB_ub :
      ∑ y ∈ B, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y ≤
      ((3 * R) ^ D : ℝ) := by
    calc ∑ y ∈ B, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y
        ≤ ∑ _y ∈ B, (1 : ℝ) := Finset.sum_le_sum fun y _ =>
          torusFKConnProb_le_one D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y
      _ = (B.card : ℝ) := by simp
      _ ≤ ((3 * R) ^ D : ℝ) := by exact_mod_cast card_torusBall_le hR
  have hBcomp_lb :
      ((2 * m) ^ D : ℝ) / 4 ≤
      ∑ y ∈ Bcomp, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y := by
    have hsize_r : 4 * ((3 * R) ^ D : ℝ) ≤ ((2 * m) ^ D : ℝ) := by exact_mod_cast hsize
    linarith
  by_contra hnone
  push Not at hnone
  have hBcomp_ub :
      ∑ y ∈ Bcomp, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y <
      ((2 * m) ^ D : ℝ) / 4 := by
    have hcard_le : (Bcomp.card : ℝ) ≤ ((2 * m) ^ D : ℝ) := by
      have h1 : Bcomp.card ≤ Fintype.card (TorusVertex D m) := Finset.card_le_univ _
      rw [card_torusVertex_eq] at h1
      exact_mod_cast h1
    have hne : Bcomp.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hBcomp_lb
      have hpos : (0 : ℝ) < ((2 * m) ^ D : ℝ) := by
        exact_mod_cast pow_pos (by omega : 0 < 2 * m) D
      linarith
    calc ∑ y ∈ Bcomp, torusFKConnProb D m q (by omega) hp0 hp1 (torusZeroMode D m hm) y
        < ∑ _y ∈ Bcomp, ((1 : ℝ) / 4) := by
          apply Finset.sum_lt_sum_of_nonempty hne
          intro y hy
          exact hnone y (Finset.mem_filter.mp hy).2
      _ = (Bcomp.card : ℝ) * ((1 : ℝ) / 4) := by simp
      _ ≤ ((2 * m) ^ D : ℝ) / 4 := by linarith
  linarith

end TorusDivergingSusceptibility

end SlabPercolation
