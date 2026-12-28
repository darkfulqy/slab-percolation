/-
  SlabPercolation/TorusToWiredFK.lean
  =============================================================================
  Zero-axiom, zero-sorry bridge from the concrete FSS76 torus FK long-range
  order theorem (`TorusLongRangeOrder.torus_fk_exists_far_conn`) to the
  infinite-volume wired FK measure on `ℤ^D` (`LatticeFKExhaustion.wiredFKMeasure`):

    1. **Box-in-Torus Embedding** (`intToTorusCoord`, `latToTorus`,
       `boxEdgeToTorusEdge`): embeds `Λ_n = [-n, n]^D` and `boxEdgeFinset D n`
       injectively into `𝕋_{2m}^D` for any `n < m`, preserving nearest-neighbor
       incidence and exact sup-norm distance from `0`.
    2. **Torus-to-Wired-Box Stochastic Dominance** (`torus_expect_le_wiredBox_expect`):
       for `D ≥ 2`, `n < m`, `q ≥ 1`, `0 < p < 1`, the wired-boundary FK measure
       `fkDist (wiredBoxEdgeEnds D n)` stochastically dominates the marginal of
       the torus FK measure on `boxEdgeFinset D n`, via `compCount_wired_quotient`
       and the exact outer-edge connectivity of `𝕋_{2m}^D \ int(Λ_n)`.
    3. **Supercritical Bulk Percolation on `ℤ^D`** (`D ≥ 3, q ≥ 2`, large `p`):
       - `originToBdryEvent D R`: increasing cylinder event `{0 ↔ ∂Λ_R}` inside `Λ_R`.
       - `torus_conn_far_implies_originToBdry`: any open torus path from `0` to `y`
         with `R < torusMaxDist y` yields an open prefix inside `Λ_R` hitting `∂Λ_R`.
       - `wiredBoxFKMeasure_originToBdry_lb`: `1/4 ≤ ϕ¹_{Λ_n}(0 ↔ ∂Λ_R)` for all `R ≥ 1, n ≥ R`.
       - `wiredFKMeasure_originToBdry_lb`: `1/4 ≤ ϕ¹_{ℤ^D}(0 ↔ ∂Λ_R)` for all `R ≥ 1`.
       - `wiredFKMeasure_supercritical_bulk_percolation`:
         `1/4 ≤ ϕ¹_{ℤ^D}(⋂ R, {0 ↔ ∂Λ_{R+1}})`.
-/

import SlabPercolation.TorusLongRangeOrder
import SlabPercolation.LatticeFKExhaustion

open scoped BigOperators
open Finset MeasureTheory

namespace SlabPercolation

/-! ## Section 0: Small Graph & FK Weight Helpers -/

private lemma openGraph_le_of_config_le {V E : Type*} (ends : E → V × V)
    {ω₁ ω₂ : E → Bool} (hle : ω₁ ≤ ω₂) :
    openGraph ends ω₁ ≤ openGraph ends ω₂ := by
  intro u v ⟨hne, e, ho, he⟩
  refine ⟨hne, e, ?_, he⟩
  have h1 := hle e
  rw [ho] at h1
  cases h2 : ω₂ e
  · rw [h2] at h1; have htf : ¬ (true ≤ false) := by decide
    exact absurd h1 htf
  · rfl

private lemma fkWeight_relabel_equiv {V E₁ E₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (eSplit : E₁ ≃ E₂) (ends : E₂ → V × V) (p q : ℝ) (ω : E₁ → Bool) :
    fkWeight ends p q (fun e => ω (eSplit.symm e)) = fkWeight (ends ∘ eSplit) p q ω := by
  classical
  unfold fkWeight
  have hcomp : compCount ends (fun e => ω (eSplit.symm e)) = compCount (ends ∘ eSplit) ω := by
    unfold compCount
    have hiso : openGraph ends (fun e => ω (eSplit.symm e)) ≃g openGraph (ends ∘ eSplit) ω :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := fun {a b} => by
          simp only [openGraph, Equiv.refl_apply, Function.comp_apply]
          constructor
          · rintro ⟨hne, e, ho, he⟩
            exact ⟨hne, eSplit e, by simpa using ho, he⟩
          · rintro ⟨hne, e, ho, he⟩
            exact ⟨hne, eSplit.symm e, ho, by simpa using he⟩ }
    convert Fintype.card_congr hiso.connectedComponentEquiv
  rw [hcomp]
  congr 1
  exact Fintype.prod_equiv eSplit.symm _ _ fun _ => rfl

/-! ## Section 1: Injective Embedding of `Λ_n = [-n, n]^D` into `𝕋_{2m}^D` (`n < m`) -/

section BoxInTorus

/-- Embed an integer coordinate `z : ℤ` into `Fin (2 * m)` via `z mod 2m`. -/
def intToTorusCoord (m : ℕ) (hm : 1 ≤ m) (z : ℤ) : Fin (2 * m) :=
  ⟨(z % (2 * m : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (2 * m : ℤ) := by omega
    have h0 : 0 ≤ z % (2 * m : ℤ) := Int.emod_nonneg z hpos.ne'
    have hlt : z % (2 * m : ℤ) < (2 * m : ℤ) := Int.emod_lt_of_pos z hpos
    omega⟩

lemma intToTorusCoord_val_nonneg {m : ℕ} (hm : 1 ≤ m) {z : ℤ} (h0 : 0 ≤ z) (hlt : z < (2 * m : ℤ)) :
    (intToTorusCoord m hm z).val = z.toNat := by
  dsimp [intToTorusCoord]
  rw [Int.emod_eq_of_lt h0 hlt]

lemma intToTorusCoord_val_neg {m : ℕ} (hm : 1 ≤ m) {z : ℤ} (hneg : z < 0) (hge : -(2 * m : ℤ) ≤ z) :
    (intToTorusCoord m hm z).val = (z + (2 * m : ℤ)).toNat := by
  dsimp [intToTorusCoord]
  have hmod : z % (2 * m : ℤ) = z + (2 * m : ℤ) := by
    have := Int.emod_eq_of_lt (a := z + (2 * m : ℤ)) (b := (2 * m : ℤ)) (by omega) (by omega)
    simpa [Int.add_emod_right] using this
  rw [hmod]

lemma intToTorusCoord_add_one {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    ringNext m (intToTorusCoord m hm z) = intToTorusCoord m hm (z + 1) := by
  apply Fin.ext
  dsimp [ringNext, intToTorusCoord]
  have hpos : (0 : ℤ) < (2 * m : ℤ) := by omega
  have h0 : 0 ≤ z % (2 * m : ℤ) := Int.emod_nonneg z hpos.ne'
  have h0' : 0 ≤ (z + 1) % (2 * m : ℤ) := Int.emod_nonneg (z + 1) hpos.ne'
  have hmod : ((z % (2 * m : ℤ)) + 1) % (2 * m : ℤ) = (z + 1) % (2 * m : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hcast : ((((z % (2 * m : ℤ)).toNat + 1) % (2 * m) : ℕ) : ℤ) =
      ((z % (2 * m : ℤ)) + 1) % (2 * m : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg h0]
  have hcast' : ((((z + 1) % (2 * m : ℤ)).toNat : ℕ) : ℤ) = (z + 1) % (2 * m : ℤ) :=
    Int.toNat_of_nonneg h0'
  exact_mod_cast (hcast.trans (hmod.trans hcast'.symm))

lemma intToTorusCoord_injOn_Icc {n m : ℕ} (hnm : n < m) :
    Set.InjOn (intToTorusCoord m (by omega)) (Set.Icc (-(n : ℤ)) (n : ℤ)) := by
  intro a ha b hb hab
  have hval : (intToTorusCoord m (by omega) a).val = (intToTorusCoord m (by omega) b).val :=
    congrArg Fin.val hab
  have ha1 : -(n : ℤ) ≤ a ∧ a ≤ (n : ℤ) := ha
  have hb1 : -(n : ℤ) ≤ b ∧ b ≤ (n : ℤ) := hb
  by_cases hna : 0 ≤ a <;> by_cases hnb : 0 ≤ b
  · rw [intToTorusCoord_val_nonneg _ hna (by omega),
        intToTorusCoord_val_nonneg _ hnb (by omega)] at hval; omega
  · rw [intToTorusCoord_val_nonneg _ hna (by omega),
        intToTorusCoord_val_neg _ (by omega) (by omega)] at hval; omega
  · rw [intToTorusCoord_val_neg _ (by omega) (by omega),
        intToTorusCoord_val_nonneg _ hnb (by omega)] at hval; omega
  · rw [intToTorusCoord_val_neg _ (by omega) (by omega),
        intToTorusCoord_val_neg _ (by omega) (by omega)] at hval; omega

lemma torusCoordDist_intToTorusCoord {n m : ℕ} (hnm : n < m) {z : ℤ}
    (hz : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)) :
    torusCoordDist m (intToTorusCoord m (by omega) z) = z.natAbs := by
  dsimp [torusCoordDist]
  by_cases h0 : 0 ≤ z
  · rw [intToTorusCoord_val_nonneg _ h0 (by omega)]
    rw [min_eq_left (by omega)]
    omega
  · rw [intToTorusCoord_val_neg _ (by omega) (by omega)]
    rw [min_eq_right (by omega)]
    omega

/-- Embed a lattice vertex `v : LatVertex D` into `TorusVertex D m`. -/
def latToTorus {D m : ℕ} (hm : 1 ≤ m) (v : LatVertex D) : TorusVertex D m :=
  fun j => intToTorusCoord m hm (v j)

lemma latToTorus_zero {D m : ℕ} (hm : 1 ≤ m) :
    latToTorus hm (fun _ : Fin D => (0 : ℤ)) = torusZeroMode D m hm := by
  funext j; apply Fin.ext
  dsimp [latToTorus, torusZeroMode]
  rw [intToTorusCoord_val_nonneg hm le_rfl (by omega)]
  rfl

lemma latToTorus_injOn_box {D n m : ℕ} (hnm : n < m) :
    Set.InjOn (latToTorus (D := D) (m := m) (by omega)) (boxVertFinset D n : Set (LatVertex D)) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_boxVertFinset_iff] at hu hv
  funext j
  exact intToTorusCoord_injOn_Icc hnm (hu j) (hv j) (congrFun huv j)

lemma latToTorus_stepVertex {D m : ℕ} (hm : 1 ≤ m) (v : LatVertex D) (j : Fin D) :
    latToTorus hm (stepVertex D v j) = torusNext j (latToTorus hm v) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [latToTorus, stepVertex, torusNext, Function.update_self]
    exact (intToTorusCoord_add_one hm (v i)).symm
  · simp only [latToTorus, stepVertex, torusNext, Function.update_of_ne hi]

lemma ringNext_injective (m : ℕ) : Function.Injective (ringNext m) := by
  intro a b h; apply Fin.ext
  have hv := congrArg Fin.val h; dsimp [ringNext] at hv
  have ha := a.isLt; have hb := b.isLt
  by_cases h1 : a.val + 1 < 2 * m <;> by_cases h2 : b.val + 1 < 2 * m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · have hb' : b.val + 1 = 2 * m := by omega
    rw [Nat.mod_eq_of_lt h1, hb', Nat.mod_self] at hv; omega
  · have ha' : a.val + 1 = 2 * m := by omega
    rw [Nat.mod_eq_of_lt h2, ha', Nat.mod_self] at hv; omega
  · omega

lemma torusNext_injective {D m : ℕ} (j : Fin D) :
    Function.Injective (torusNext (D := D) (m := m) j) := by
  intro a b h; funext i
  have hi := congrFun h i
  by_cases hij : i = j
  · subst hij; simp only [torusNext, Function.update_self] at hi; exact ringNext_injective m hi
  · simpa [torusNext, hij] using hi

lemma torusNext_ne_self {D m : ℕ} (_hm : 1 ≤ m) (j : Fin D) (x : TorusVertex D m) :
    torusNext j x ≠ x := by
  intro h
  have hj := congrArg Fin.val (congrFun h j)
  simp only [torusNext, Function.update_self, ringNext] at hj
  have hlt := (x j).isLt
  by_cases h1 : (x j).val + 1 < 2 * m
  · rw [Nat.mod_eq_of_lt h1] at hj; omega
  · have hx' : (x j).val + 1 = 2 * m := by omega
    rw [hx', Nat.mod_self] at hj; omega

/-- Embed a canonical box edge `e ∈ boxEdgeFinset D n` into `TorusEdge D m`. -/
def boxEdgeToTorusEdge {D n m : ℕ} (hm : 1 ≤ m) (e : ↥(boxEdgeFinset D n)) : TorusEdge D m :=
  (e.1.2, latToTorus hm e.1.1)

lemma boxEdgeToTorusEdge_inj {D n m : ℕ} (hnm : n < m) :
    Function.Injective (boxEdgeToTorusEdge (D := D) (n := n) (m := m) (by omega)) := by
  intro e₁ e₂ heq
  have hdir : e₁.1.2 = e₂.1.2 := congrArg Prod.fst heq
  have hlat : latToTorus (m := m) (by omega) e₁.1.1 = latToTorus (m := m) (by omega) e₂.1.1 :=
    congrArg Prod.snd heq
  have hv1 : e₁.1.1 ∈ boxVertFinset D n :=
    mem_boxVertFinset_iff.mpr (mem_boxEdgeFinset_iff.mp e₁.2).1
  have hv2 : e₂.1.1 ∈ boxVertFinset D n :=
    mem_boxVertFinset_iff.mpr (mem_boxEdgeFinset_iff.mp e₂.2).1
  exact Subtype.ext (Prod.ext (latToTorus_injOn_box hnm hv1 hv2 hlat) hdir)

lemma torusEdgeEnds_boxEdgeToTorusEdge {D n m : ℕ} (hm : 1 ≤ m) (e : ↥(boxEdgeFinset D n)) :
    torusEdgeEnds D m (boxEdgeToTorusEdge hm e) =
      (latToTorus hm e.1.1, latToTorus hm (stepVertex D e.1.1 e.1.2)) := by
  dsimp [torusEdgeEnds, boxEdgeToTorusEdge]
  exact Prod.ext rfl (latToTorus_stepVertex hm e.1.1 e.1.2).symm

/-- Finset image of `boxEdgeFinset D n` inside `TorusEdge D m`. -/
def boxInTorusEdges (D n m : ℕ) (hm : 1 ≤ m) : Finset (TorusEdge D m) :=
  Finset.univ.image (boxEdgeToTorusEdge (D := D) (n := n) hm)

lemma stepVertex_mem_boxVertFinset {D n : ℕ} {e : LatVertex D × Fin D}
    (he : e ∈ boxEdgeFinset D n) :
    stepVertex D e.1 e.2 ∈ boxVertFinset D n := by
  have h := mem_boxEdgeFinset_iff.mp he
  rw [mem_boxVertFinset_iff]; intro j
  by_cases hj : j = e.2
  · rw [hj]; simp only [stepVertex, Function.update_self]
    have h1 := h.1 e.2; have h2 := h.2; exact ⟨by omega, by omega⟩
  · simpa [stepVertex, hj] using h.1 j

lemma boxInTorusEdges_coord_le {D n m : ℕ} (hnm : n < m) {e : TorusEdge D m}
    (he : e ∈ boxInTorusEdges D n m (by omega)) (i : Fin D) :
    torusCoordDist m (e.2 i) ≤ n ∧ torusCoordDist m ((torusEdgeEnds D m e).2 i) ≤ n := by
  rcases Finset.mem_image.mp he with ⟨e₀, _, rfl⟩
  have he₀ := mem_boxEdgeFinset_iff.mp e₀.2
  have hv_box : e₀.1.1 ∈ boxVertFinset D n := mem_boxVertFinset_iff.mpr he₀.1
  have hstep_box : stepVertex D e₀.1.1 e₀.1.2 ∈ boxVertFinset D n :=
    stepVertex_mem_boxVertFinset e₀.2
  constructor
  · change torusCoordDist m (intToTorusCoord m (by omega) (e₀.1.1 i)) ≤ n
    rw [torusCoordDist_intToTorusCoord hnm (mem_boxVertFinset_iff.mp hv_box i)]
    have h := he₀.1 i; omega
  · have hstep_eq : (torusEdgeEnds D m (boxEdgeToTorusEdge (by omega) e₀)).2 =
        latToTorus (by omega) (stepVertex D e₀.1.1 e₀.1.2) :=
      congrArg Prod.snd (torusEdgeEnds_boxEdgeToTorusEdge (by omega) e₀)
    rw [hstep_eq]
    change torusCoordDist m (intToTorusCoord m (by omega) (stepVertex D e₀.1.1 e₀.1.2 i)) ≤ n
    rw [torusCoordDist_intToTorusCoord hnm (mem_boxVertFinset_iff.mp hstep_box i)]
    have h := mem_boxVertFinset_iff.mp hstep_box i; omega

end BoxInTorus

/-! ## Section 2: Torus-to-Wired-Box Stochastic Dominance (`D ≥ 2, n < m`) -/

section TorusToWiredDom

/-- The antipodal vertex `(m, m, ..., m)` on `𝕋_{2m}^D`. -/
def torusAntipode (D m : ℕ) (hm : 1 ≤ m) : TorusVertex D m :=
  fun _ => ⟨m, by omega⟩

lemma torusCoordDist_m {m : ℕ} (hm : 1 ≤ m) :
    torusCoordDist m ⟨m, by omega⟩ = m := by
  dsimp [torusCoordDist]; omega

/-- Quotient map `π : 𝕋_{2m}^D → WiredBoxVert D n`: sends the injective image of
    `boxInteriorFinset D n` to `some v` and collapses the entire exterior to `none`. -/
noncomputable def torusToWired {D m n : ℕ} (hm : 1 ≤ m) (x : TorusVertex D m) :
    WiredBoxVert D n :=
  if h : ∃ v ∈ boxInteriorFinset D n, latToTorus hm v = x then
    some ⟨h.choose, h.choose_spec.1⟩
  else none

lemma torusToWired_eq_none_iff {D m n : ℕ} (hm : 1 ≤ m) (x : TorusVertex D m) :
    torusToWired (n := n) hm x = none ↔ ¬ ∃ v ∈ boxInteriorFinset D n, latToTorus hm v = x := by
  unfold torusToWired
  by_cases h : ∃ v ∈ boxInteriorFinset D n, latToTorus hm v = x <;> simp [h]

lemma torusToWired_eq_none_of_coord_ge {D m n : ℕ} (hnm : n < m)
    {x : TorusVertex D m} (i : Fin D) (hi : n ≤ torusCoordDist m (x i)) :
    torusToWired (n := n) (by omega) x = none := by
  rw [torusToWired_eq_none_iff]
  rintro ⟨v, hv, hvx⟩
  have hvi := (mem_boxInteriorFinset_iff.mp hv).2 i
  have hbox := (mem_boxInteriorFinset_iff.mp hv).1
  have hdist : torusCoordDist m (x i) = (v i).natAbs := by
    rw [← congrFun hvx i]
    exact torusCoordDist_intToTorusCoord hnm (mem_boxVertFinset_iff.mp hbox i)
  omega

lemma torusToWired_eq_none_exists_coord_ge {D m n : ℕ} (hnm : n < m)
    {x : TorusVertex D m} (hx : torusToWired (n := n) (by omega) x = none) :
    ∃ i : Fin D, n ≤ torusCoordDist m (x i) := by
  by_contra hall; push Not at hall
  have htoZ : ∀ r : Fin (2 * m), torusCoordDist m r < n →
      ∃ z : ℤ, -(n : ℤ) < z ∧ z < (n : ℤ) ∧ intToTorusCoord m (by omega) z = r := by
    intro r hr; dsimp [torusCoordDist] at hr
    by_cases hle : r.val ≤ m
    · rw [min_eq_left (by omega)] at hr
      refine ⟨(r.val : ℤ), by omega, by omega, ?_⟩
      apply Fin.ext; rw [intToTorusCoord_val_nonneg _ (by omega) (by omega)]; omega
    · rw [min_eq_right (by omega)] at hr
      refine ⟨(r.val : ℤ) - (2 * m : ℤ), by omega, by omega, ?_⟩
      apply Fin.ext; rw [intToTorusCoord_val_neg _ (by omega) (by omega)]; omega
  choose z hz1 hz2 hz_eq using fun i => htoZ (x i) (hall i)
  have hmem : z ∈ boxInteriorFinset D n := by
    rw [mem_boxInteriorFinset_iff]
    exact ⟨mem_boxVertFinset_iff.mpr fun i => ⟨(hz1 i).le, (hz2 i).le⟩, fun i => ⟨hz1 i, hz2 i⟩⟩
  exact (torusToWired_eq_none_iff _ x).mp hx ⟨z, hmem, funext hz_eq⟩

lemma torusToWired_latToTorus {D n m : ℕ} (hnm : n < m) {v : LatVertex D}
    (hvbox : v ∈ boxVertFinset D n) :
    torusToWired (by omega : 1 ≤ m) (latToTorus (by omega) v) = wiredCollapse D n v := by
  unfold torusToWired wiredCollapse
  by_cases hv : v ∈ boxInteriorFinset D n
  · have hex : ∃ u ∈ boxInteriorFinset D n,
        latToTorus (by omega : 1 ≤ m) u = latToTorus (by omega : 1 ≤ m) v := ⟨v, hv, rfl⟩
    rw [dite_eq_left hex, dite_eq_left hv]
    congr 1; apply Subtype.ext
    exact latToTorus_injOn_box hnm
      (mem_boxInteriorFinset_iff.mp hex.choose_spec.1).1
      (mem_boxInteriorFinset_iff.mp hv).1
      hex.choose_spec.2
  · rw [dite_eq_right hv]
    have hnot : ¬ ∃ u ∈ boxInteriorFinset D n,
        latToTorus (by omega : 1 ≤ m) u = latToTorus (by omega : 1 ≤ m) v := by
      rintro ⟨u, hu, huv⟩
      exact hv (latToTorus_injOn_box hnm (mem_boxInteriorFinset_iff.mp hu).1 hvbox huv ▸ hu)
    rw [dite_eq_right hnot]

lemma torusToWired_surjective {D n m : ℕ} (hD : 1 ≤ D) (hnm : n < m) :
    Function.Surjective (torusToWired (D := D) (m := m) (n := n) (by omega)) := by
  intro w
  cases w with
  | none =>
    refine ⟨torusAntipode D m (by omega), ?_⟩
    exact torusToWired_eq_none_of_coord_ge hnm ⟨0, by omega⟩
      (by dsimp [torusAntipode]; rw [torusCoordDist_m (by omega)]; omega)
  | some v =>
    refine ⟨latToTorus (by omega) v.1, ?_⟩
    rw [torusToWired_latToTorus hnm (mem_boxInteriorFinset_iff.mp v.2).1]
    simp [wiredCollapse, v.2]

lemma torusToWired_inj_away {D n m : ℕ} (hnm : n < m)
    {u v : TorusVertex D m}
    (h : torusToWired (n := n) (by omega) u = torusToWired (n := n) (by omega) v)
    (hne : torusToWired (n := n) (by omega) u ≠ none) : u = v := by
  unfold torusToWired at h hne
  by_cases hu : ∃ a ∈ boxInteriorFinset D n, latToTorus (by omega : 1 ≤ m) a = u
  · rw [dite_eq_left hu] at h
    by_cases hv : ∃ b ∈ boxInteriorFinset D n, latToTorus (by omega : 1 ≤ m) b = v
    · rw [dite_eq_left hv] at h
      have heq : hu.choose = hv.choose := congrArg Subtype.val (Option.some.inj h)
      rw [← hu.choose_spec.2, ← hv.choose_spec.2, heq]
    · rw [dite_eq_right hv] at h; exact absurd h (Option.some_ne_none _)
  · rw [dite_eq_right hu] at hne; exact absurd rfl hne

lemma not_mem_boxInTorusEdges_of_gt {D n m : ℕ} (hnm : n < m) {j : Fin D} {x : TorusVertex D m}
    (h : ∃ i : Fin D, n < torusCoordDist m (x i) ∨ n < torusCoordDist m (torusNext j x i)) :
    (j, x) ∉ boxInTorusEdges D n m (by omega) := by
  intro hmem
  rcases h with ⟨i, hi | hi⟩
  · have hle := (boxInTorusEdges_coord_le hnm hmem i).1; dsimp at hle; omega
  · have hle := (boxInTorusEdges_coord_le hnm hmem i).2; dsimp [torusEdgeEnds] at hle; omega

lemma outer_reach_step_coord_to_m {D n m : ℕ} (hnm : n < m)
    {E_out : Type*} {ends₂ : ↥(boxEdgeFinset D n) ⊕ E_out → TorusVertex D m × TorusVertex D m}
    (hout_surj : ∀ e : TorusEdge D m, e ∉ boxInTorusEdges D n m (by omega) →
      ∃ e' : E_out, ends₂ (Sum.inr e') = torusEdgeEnds D m e)
    {j i : Fin D} (hji : j ≠ i) {x : TorusVertex D m} (hi : n < torusCoordDist m (x i)) :
    (openGraph ends₂ (Sum.elim (fun _ => false) (fun _ => true))).Reachable
      x (Function.update x j ⟨m, by omega⟩) := by
  let G := openGraph ends₂ (Sum.elim (fun _ => false) (fun _ => true))
  have hadj : ∀ y : TorusVertex D m, n < torusCoordDist m (y i) → G.Adj y (torusNext j y) := by
    intro y hy
    have hnot : (j, y) ∉ boxInTorusEdges D n m (by omega) :=
      not_mem_boxInTorusEdges_of_gt hnm ⟨i, Or.inl hy⟩
    rcases hout_surj (j, y) hnot with ⟨e', he'⟩
    refine ⟨(torusNext_ne_self (by omega) j y).symm, Sum.inr e', rfl, Or.inl ?_⟩
    rw [he']; exact ⟨rfl, rfl⟩
  have hwalk : ∀ (k : ℕ) (y : TorusVertex D m), n < torusCoordDist m (y i) →
      G.Reachable y (Function.update y j ⟨((y j).val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    induction k with
    | zero =>
      intro y _
      have heq : Function.update y j ⟨((y j).val + 0) % (2 * m), Nat.mod_lt _ (by omega)⟩ = y := by
        funext a; by_cases ha : a = j
        · subst ha; apply Fin.ext; simp [Nat.mod_eq_of_lt (y a).isLt]
        · simp [ha]
      rw [heq]
    | succ k ih =>
      intro y hy
      have hy' : n < torusCoordDist m (torusNext j y i) := by
        simpa [torusNext, hji.symm] using hy
      refine (hadj y hy).reachable.trans ?_
      have hupd : Function.update (torusNext j y) j
            ⟨((torusNext j y j).val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
          Function.update y j ⟨((y j).val + (k + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        funext a; by_cases ha : a = j
        · subst ha; apply Fin.ext
          simp only [Function.update_self, torusNext, ringNext]
          rw [Nat.mod_add_mod]; congr 1; omega
        · simp [torusNext, ha]
      rw [← hupd]; exact ih (torusNext j y) hy'
  let k : ℕ := (m + 2 * m - (x j).val) % (2 * m)
  have heq : Function.update x j ⟨((x j).val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
      Function.update x j ⟨m, by omega⟩ := by
    funext a; by_cases ha : a = j
    · subst ha; apply Fin.ext
      simp only [Function.update_self, k]
      rw [Nat.add_mod_mod]
      have hxlt := (x a).isLt
      have hsum : (x a).val + (m + 2 * m - (x a).val) = m + 2 * m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp [ha]
  rw [← heq]; exact hwalk k x hi

lemma torus_ext_reachable_antipode {D n m : ℕ} (hD : 2 ≤ D) (hnm : n < m)
    {E_out : Type*} {ends₂ : ↥(boxEdgeFinset D n) ⊕ E_out → TorusVertex D m × TorusVertex D m}
    (hout_surj : ∀ e : TorusEdge D m, e ∉ boxInTorusEdges D n m (by omega) →
      ∃ e' : E_out, ends₂ (Sum.inr e') = torusEdgeEnds D m e)
    (x : TorusVertex D m) (hx : torusToWired (n := n) (by omega) x = none) :
    (openGraph ends₂ (Sum.elim (fun _ => false) (fun _ => true))).Reachable
      x (torusAntipode D m (by omega)) := by
  let G := openGraph ends₂ (Sum.elim (fun _ => false) (fun _ => true))
  rcases torusToWired_eq_none_exists_coord_ge hnm hx with ⟨i, hi⟩
  have hstep1 : ∃ x₁ : TorusVertex D m, G.Reachable x x₁ ∧ n < torusCoordDist m (x₁ i) := by
    by_cases hgt : n < torusCoordDist m (x i)
    · exact ⟨x, SimpleGraph.Reachable.refl x, hgt⟩
    · have heq : torusCoordDist m (x i) = n := by omega
      dsimp [torusCoordDist] at heq
      by_cases hle : (x i).val ≤ m
      · rw [min_eq_left (by omega)] at heq
        let x₁ := torusNext i x
        have hx1_val : (x₁ i).val = n + 1 := by
          dsimp [x₁, torusNext, ringNext]; simp only [Function.update_self, heq]
          exact Nat.mod_eq_of_lt (by omega)
        have hx1_d : torusCoordDist m (x₁ i) = n + 1 := by
          dsimp [torusCoordDist]; rw [hx1_val, min_eq_left (by omega)]
        have hnot : (i, x) ∉ boxInTorusEdges D n m (by omega) :=
          not_mem_boxInTorusEdges_of_gt hnm ⟨i, Or.inr (by change n < torusCoordDist m (x₁ i); omega)⟩
        rcases hout_surj (i, x) hnot with ⟨e', he'⟩
        have hadj : G.Adj x x₁ := by
          refine ⟨(torusNext_ne_self (by omega) i x).symm, Sum.inr e', rfl, Or.inl ?_⟩
          rw [he']; exact ⟨rfl, rfl⟩
        exact ⟨x₁, hadj.reachable, by omega⟩
      · rw [min_eq_right (by omega)] at heq
        have hv : (x i).val = 2 * m - n := by have := (x i).isLt; omega
        let x₁ : TorusVertex D m := Function.update x i ⟨2 * m - (n + 1), by omega⟩
        have hnext : torusNext i x₁ = x := by
          funext a; by_cases ha : a = i
          · subst ha; apply Fin.ext
            simp only [torusNext, Function.update_self, x₁, ringNext, hv]
            have hadd : 2 * m - (n + 1) + 1 = 2 * m - n := by omega
            rw [hadd, Nat.mod_eq_of_lt (by omega)]
          · simp [torusNext, x₁, ha]
        have hx1_d : torusCoordDist m (x₁ i) = n + 1 := by
          dsimp [torusCoordDist, x₁]; simp only [Function.update_self]
          rw [min_eq_right (by omega)]; omega
        have hnot : (i, x₁) ∉ boxInTorusEdges D n m (by omega) :=
          not_mem_boxInTorusEdges_of_gt hnm ⟨i, Or.inl (by omega)⟩
        rcases hout_surj (i, x₁) hnot with ⟨e', he'⟩
        have hadj : G.Adj x₁ x := by
          refine ⟨by rw [← hnext]; exact (torusNext_ne_self (by omega) i x₁).symm,
            Sum.inr e', rfl, Or.inl ?_⟩
          rw [he']; exact ⟨rfl, hnext⟩
        exact ⟨x₁, hadj.symm.reachable, by omega⟩
  rcases hstep1 with ⟨x₁, hr1, hxi⟩
  have hmarch_set : ∀ S : Finset (Fin D), i ∉ S →
      ∀ y : TorusVertex D m, n < torusCoordDist m (y i) →
        G.Reachable y (fun a => if a ∈ S then ⟨m, by omega⟩ else y a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ y _
      simp only [Finset.notMem_empty, ↓reduceIte]
      exact SimpleGraph.Reachable.refl y
    | insert j S hj ih =>
      intro hiS y hy
      have hji : j ≠ i := fun h => hiS (h ▸ Finset.mem_insert_self j S)
      have hiS' : i ∉ S := fun h => hiS (Finset.mem_insert_of_mem h)
      have h1 : G.Reachable y (Function.update y j ⟨m, by omega⟩) :=
        outer_reach_step_coord_to_m hnm hout_surj hji hy
      have hy' : n < torusCoordDist m (Function.update y j ⟨m, by omega⟩ i) := by
        simpa [hji.symm] using hy
      have h2 := ih hiS' (Function.update y j ⟨m, by omega⟩) hy'
      have heq : (fun a => if a ∈ S then ⟨m, by omega⟩ else Function.update y j ⟨m, by omega⟩ a) =
          (fun a => if a ∈ insert j S then ⟨m, by omega⟩ else y a) := by
        funext a; by_cases ha : a = j
        · subst ha; simp [hj]
        · simp [ha]
      exact h1.trans (heq ▸ h2)
  let y₁ := fun a : Fin D => if a ∈ Finset.univ.erase i then ⟨m, by omega⟩ else x₁ a
  have hr2 : G.Reachable x₁ y₁ :=
    hmarch_set (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ) x₁ hxi
  let j₀ : Fin D := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji0 : j₀ ≠ i := by
    intro h; have hv := congrArg Fin.val h
    dsimp [j₀] at hv; by_cases h0 : i.val = 0 <;> simp [h0] at hv; omega
  have hj0_dist : n < torusCoordDist m (y₁ j₀) := by
    have hmem : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ _⟩
    simp only [y₁, hmem, ↓reduceIte]
    rw [torusCoordDist_m (by omega)]; omega
  have hr3 : G.Reachable y₁ (Function.update y₁ i ⟨m, by omega⟩) :=
    outer_reach_step_coord_to_m hnm hout_surj hji0.symm hj0_dist
  have hanti : Function.update y₁ i ⟨m, by omega⟩ = torusAntipode D m (by omega) := by
    funext a; dsimp [torusAntipode]
    by_cases ha : a = i
    · subst ha; simp
    · simp [y₁, ha]
  exact hr1.trans (hr2.trans (hanti ▸ hr3))

/-- **Exact Torus-to-Wired-Box Stochastic Dominance (`D ≥ 2, n < m, q ≥ 1`)**:
    For every increasing function `f : (↥(boxEdgeFinset D n) → Bool) → ℝ`, its expectation
    under the torus FK measure (pulled back along `boxEdgeToTorusEdge`) is bounded above
    by its expectation under `fkDist (wiredBoxEdgeEnds D n)`. -/
theorem torus_expect_le_wiredBox_expect {D n m q : ℕ} (hD : 2 ≤ D) (hnm : n < m) (hq : 1 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (↥(boxEdgeFinset D n) → Bool) → ℝ)
    (hf : Monotone f) :
    (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).expect
        (fun ω => f (fun e => ω (boxEdgeToTorusEdge (by omega) e))) ≤
      (fkDist (wiredBoxEdgeEnds D n) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).expect f := by
  have hm : 1 ≤ m := by omega
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  let E_in := ↥(boxEdgeFinset D n)
  let E_out := ↥((Finset.univ : Finset (TorusEdge D m)) \ boxInTorusEdges D n m hm)
  let eSplit : E_in ⊕ E_out ≃ TorusEdge D m :=
    { toFun := fun x => match x with
        | Sum.inl e => boxEdgeToTorusEdge hm e
        | Sum.inr e => e.1
      invFun := fun e =>
        if h : e ∈ boxInTorusEdges D n m hm then
          Sum.inl (Finset.mem_image.mp h).choose
        else
          Sum.inr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun x => by
        cases x with
        | inl e =>
          have hmem : boxEdgeToTorusEdge hm e ∈ boxInTorusEdges D n m hm :=
            Finset.mem_image_of_mem _ (Finset.mem_univ e)
          simp only [dite_eq_left hmem]
          congr 1
          exact boxEdgeToTorusEdge_inj hnm (Finset.mem_image.mp hmem).choose_spec.2
        | inr e =>
          have hnot : e.1 ∉ boxInTorusEdges D n m hm := (Finset.mem_sdiff.mp e.2).2
          simp only [dite_eq_right hnot]; rfl
      right_inv := fun e => by
        by_cases h : e ∈ boxInTorusEdges D n m hm
        · simp only [dite_eq_left h]
          exact (Finset.mem_image.mp h).choose_spec.2
        · simp only [dite_eq_right h] }
  let ends₂ : E_in ⊕ E_out → TorusVertex D m × TorusVertex D m := torusEdgeEnds D m ∘ eSplit
  have heq_exp :
      (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 hq0).expect
          (fun ω => f (fun e => ω (boxEdgeToTorusEdge hm e))) =
      (fkDist ends₂ p (q : ℝ) hp0 hp1 hq0).expect (fun ω => f (ω ∘ Sum.inl)) := by
    unfold FinDist.expect
    let eConf : (E_in ⊕ E_out → Bool) ≃ (TorusEdge D m → Bool) :=
      Equiv.arrowCongr eSplit (Equiv.refl Bool)
    have hZ : (∑ ω : TorusEdge D m → Bool, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω) =
        ∑ ω : E_in ⊕ E_out → Bool, fkWeight ends₂ p (q : ℝ) ω := by
      refine (Fintype.sum_equiv eConf _ _ fun ω => ?_).symm
      exact (fkWeight_relabel_equiv eSplit (torusEdgeEnds D m) p (q : ℝ) ω).symm
    refine (Fintype.sum_equiv eConf _ _ fun ω => ?_).symm
    have hw : fkWeight (torusEdgeEnds D m) p (q : ℝ) (eConf ω) =
        fkWeight ends₂ p (q : ℝ) ω :=
      fkWeight_relabel_equiv eSplit (torusEdgeEnds D m) p (q : ℝ) ω
    change (fkWeight ends₂ p (q : ℝ) ω /
        ∑ ω' : E_in ⊕ E_out → Bool, fkWeight ends₂ p (q : ℝ) ω') * f (ω ∘ Sum.inl) =
      (fkWeight (torusEdgeEnds D m) p (q : ℝ) (eConf ω) /
        ∑ ω' : TorusEdge D m → Bool, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω') *
      f (fun e => eConf ω (boxEdgeToTorusEdge hm e))
    rw [hw, hZ]
    have harg : (fun e : E_in => eConf ω (boxEdgeToTorusEdge hm e)) = ω ∘ Sum.inl := by
      funext e
      change ω (eSplit.symm (eSplit (Sum.inl e))) = ω (Sum.inl e)
      rw [Equiv.symm_apply_apply]
    rw [harg]
  have hmarg_exp :
      (fkDist ends₂ p (q : ℝ) hp0 hp1 hq0).expect (fun ω => f (ω ∘ Sum.inl)) =
      (marginalIn (fkDist ends₂ p (q : ℝ) hp0 hp1 hq0)).expect f := by
    unfold FinDist.expect marginalIn
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (sumBoolEquiv E_in E_out).symm _ _ fun ω => ?_).symm
    rfl
  rw [heq_exp, hmarg_exp]
  have hmix_exp :
      (marginalIn (fkDist ends₂ p (q : ℝ) hp0 hp1 hq0)).expect f =
      ∑ ξ : E_out → Bool, (marginalOut (fkDist ends₂ p (q : ℝ) hp0 hp1 hq0)).p ξ *
        (fkBdryCondDist ends₂ p (q : ℝ) hp0 hp1 hq0 ξ).expect f := by
    unfold FinDist.expect
    simp_rw [fkDist_marginal_eq_mixture ends₂ hp0 hp1 hq0, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hmix_exp]
  have hcomp_one : ∀ ω : E_in → Bool,
      compCount ends₂ (Sum.elim ω (fun _ => true)) + 0 =
        compCount (wiredBoxEdgeEnds D n) ω + 0 := by
    intro ω
    simp only [add_zero]
    refine compCount_wired_quotient
      (torusToWired (n := n) hm) none (torusAntipode D m hm)
      (torusToWired_surjective (by omega) hnm)
      (torusToWired_eq_none_of_coord_ge hnm ⟨0, by omega⟩
        (by dsimp [torusAntipode]; rw [torusCoordDist_m hm]; omega))
      (fun u v huv hne => torusToWired_inj_away hnm huv hne)
      (wiredBoxEdgeEnds D n) ends₂ ?_ ?_ ?_ ω
    · intro e
      change wiredBoxEdgeEnds D n e =
        (torusToWired hm (torusEdgeEnds D m (boxEdgeToTorusEdge hm e)).1,
         torusToWired hm (torusEdgeEnds D m (boxEdgeToTorusEdge hm e)).2)
      rw [torusEdgeEnds_boxEdgeToTorusEdge]
      have he := mem_boxEdgeFinset_iff.mp e.2
      have hv1 : e.1.1 ∈ boxVertFinset D n := mem_boxVertFinset_iff.mpr he.1
      have hv2 : stepVertex D e.1.1 e.1.2 ∈ boxVertFinset D n := stepVertex_mem_boxVertFinset e.2
      rw [torusToWired_latToTorus hnm hv1, torusToWired_latToTorus hnm hv2]; rfl
    · intro e
      have hnot : e.1 ∉ boxInTorusEdges D n m hm := (Finset.mem_sdiff.mp e.2).2
      constructor
      · by_contra hne
        unfold torusToWired at hne
        by_cases hex : ∃ v ∈ boxInteriorFinset D n, latToTorus hm v = e.1.2
        · rcases hex with ⟨v, hv, hvx⟩
          have he_in : (v, e.1.1) ∈ boxEdgeFinset D n := by
            rw [mem_boxEdgeFinset_iff]
            exact ⟨mem_boxVertFinset_iff.mp (mem_boxInteriorFinset_iff.mp hv).1,
              ((mem_boxInteriorFinset_iff.mp hv).2 e.1.1).2⟩
          exact hnot (Finset.mem_image.mpr ⟨⟨(v, e.1.1), he_in⟩, Finset.mem_univ _, Prod.ext rfl hvx⟩)
        · simp [ends₂, eSplit, torusEdgeEnds, hex] at hne
      · by_contra hne
        unfold torusToWired at hne
        by_cases hex : ∃ w ∈ boxInteriorFinset D n,
            latToTorus hm w = torusNext e.1.1 e.1.2
        · rcases hex with ⟨w, hw, hwx⟩
          let v : LatVertex D := Function.update w e.1.1 (w e.1.1 - 1)
          have hw_int := (mem_boxInteriorFinset_iff.mp hw).2
          have hv_in : (v, e.1.1) ∈ boxEdgeFinset D n := by
            rw [mem_boxEdgeFinset_iff]
            refine ⟨fun j => ?_, by simp only [v, Function.update_self]; have := hw_int e.1.1; omega⟩
            by_cases hj : j = e.1.1
            · rw [hj]; simp only [v, Function.update_self]; have := hw_int e.1.1; omega
            · simp only [v, Function.update_of_ne hj]; have := hw_int j; omega
          have hstep : stepVertex D v e.1.1 = w := by
            funext j; by_cases hj : j = e.1.1
            · subst hj; simp [stepVertex, v]
            · simp [stepVertex, v, hj]
          have hlat : latToTorus hm v = e.1.2 := by
            apply torusNext_injective e.1.1
            rw [← latToTorus_stepVertex hm v e.1.1, hstep, hwx]
          exact hnot (Finset.mem_image.mpr ⟨⟨(v, e.1.1), hv_in⟩, Finset.mem_univ _, Prod.ext rfl hlat⟩)
        · simp [ends₂, eSplit, torusEdgeEnds, hex] at hne
    · intro x hx
      refine torus_ext_reachable_antipode hD hnm ?_ x hx
      intro e hnot
      exact ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot⟩⟩, rfl⟩
  let μ_out := marginalOut (fkDist ends₂ p (q : ℝ) hp0 hp1 hq0)
  calc ∑ ξ : E_out → Bool, μ_out.p ξ * (fkBdryCondDist ends₂ p (q : ℝ) hp0 hp1 hq0 ξ).expect f
      ≤ ∑ ξ : E_out → Bool, μ_out.p ξ *
          (fkBdryCondDist ends₂ p (q : ℝ) hp0 hp1 hq0 (fun _ => true)).expect f := by
        apply Finset.sum_le_sum; intro ξ _
        apply mul_le_mul_of_nonneg_left _ (μ_out.nonneg ξ)
        exact fk_cond_boundary_stochDom ends₂ hp0 le_rfl hp1 (q := (q : ℝ)) (by exact_mod_cast hq) (ξ₁ := ξ) (ξ₂ := fun _ => true) (fun _ => Bool.le_true _) f hf
    _ = ∑ ξ : E_out → Bool, μ_out.p ξ *
          (fkDist (wiredBoxEdgeEnds D n) p (q : ℝ) hp0 hp1 hq0).expect f := by
        simp_rw [fkBdryCondDist_expect_eq_fkDist_expect_of_compCount_shift
          (wiredBoxEdgeEnds D n) ends₂ hp0 hp1 hq0 (fun _ => true) 0 0 hcomp_one f]
    _ = (fkDist (wiredBoxEdgeEnds D n) p (q : ℝ) hp0 hp1 hq0).expect f := by
        rw [← Finset.sum_mul, μ_out.sum_eq_one, one_mul]

end TorusToWiredDom

/-! ## Section 3: Supercritical Bulk Percolation on `ℤ^D` (`θ¹(p, q) ≥ 1/4`) -/

section SupercriticalBulk

/-- Canonical endpoint map of `boxEdgeFinset D R` on the vertex set `↥(boxVertFinset D R)`. -/
def boxVertEdgeEnds (D R : ℕ) :
    ↥(boxEdgeFinset D R) → ↥(boxVertFinset D R) × ↥(boxVertFinset D R) :=
  fun e =>
    (⟨e.1.1, mem_boxVertFinset_iff.mpr (mem_boxEdgeFinset_iff.mp e.2).1⟩,
     ⟨stepVertex D e.1.1 e.1.2, stepVertex_mem_boxVertFinset e.2⟩)

/-- Boolean predicate: `0` is connected to some boundary vertex `v ∈ Λ_R \ int(Λ_R)`
    via open edges in `boxEdgeFinset D R`. -/
noncomputable def originToBdryPred (D R : ℕ) (ω : ↥(boxEdgeFinset D R) → Bool) : Bool := by
  classical
  exact decide (∃ v : ↥(boxVertFinset D R), ¬ isBoxInterior D R v.1 ∧
    (openGraph (boxVertEdgeEnds D R) ω).Reachable
      ⟨fun _ => 0, by rw [mem_boxVertFinset_iff]; intro _; omega⟩ v)

lemma originToBdryPred_eq_true_iff (D R : ℕ) (ω : ↥(boxEdgeFinset D R) → Bool) :
    originToBdryPred D R ω = true ↔
      ∃ v : ↥(boxVertFinset D R), ¬ isBoxInterior D R v.1 ∧
        (openGraph (boxVertEdgeEnds D R) ω).Reachable
          ⟨fun _ => 0, by rw [mem_boxVertFinset_iff]; intro _; omega⟩ v := by
  classical
  simp [originToBdryPred]

lemma originToBdryPred_mono (D R : ℕ) :
    Monotone (fun ω => if originToBdryPred D R ω then (1 : ℝ) else 0) := by
  intro ω₁ ω₂ hle
  by_cases h1 : originToBdryPred D R ω₁ = true
  · have h2 : originToBdryPred D R ω₂ = true := by
      rw [originToBdryPred_eq_true_iff] at h1 ⊢
      rcases h1 with ⟨v, hv, hr⟩
      exact ⟨v, hv, SimpleGraph.Reachable.mono (openGraph_le_of_config_le _ hle) hr⟩
    simp [h1, h2]
  · simp [h1]; split_ifs <;> norm_num

/-- Finite-cylinder event `{0 ↔ ∂Λ_R}` on `InfBondConfig D`. -/
def originToBdryEvent (D R : ℕ) : Set (InfBondConfig D) :=
  {ω | originToBdryPred D R (fun e => ω (freeEdgeMap D (boxEdgeFinset D R) e).1
      (freeEdgeMap D (boxEdgeFinset D R) e).2) = true}

lemma originToBdryEvent_isCylinder (D R : ℕ) :
    IsCylinder (originToBdryEvent D R) := by
  refine ⟨Finset.univ.image (freeEdgeMap D (boxEdgeFinset D R)), ?_⟩
  intro ω₁ ω₂ hag
  simp only [originToBdryEvent, Set.mem_ofPred_eq]
  have heq : (fun e : ↥(boxEdgeFinset D R) => ω₁ (freeEdgeMap D (boxEdgeFinset D R) e).1
        (freeEdgeMap D (boxEdgeFinset D R) e).2) =
      (fun e : ↥(boxEdgeFinset D R) => ω₂ (freeEdgeMap D (boxEdgeFinset D R) e).1
        (freeEdgeMap D (boxEdgeFinset D R) e).2) := by
    funext e
    exact hag (freeEdgeMap D (boxEdgeFinset D R) e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  rw [heq]

lemma originToBdryEvent_anti (D : ℕ) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    originToBdryEvent D R₂ ⊆ originToBdryEvent D R₁ := by
  intro ω hmem
  simp only [originToBdryEvent, Set.mem_ofPred_eq] at hmem ⊢
  rw [originToBdryPred_eq_true_iff] at hmem ⊢
  rcases hmem with ⟨v, hv_bdry, hr⟩
  rcases hr with ⟨w⟩
  have hwalk : ∀ {a b : ↥(boxVertFinset D R₂)},
      (openGraph (boxVertEdgeEnds D R₂)
        (fun e => ω (freeEdgeMap D (boxEdgeFinset D R₂) e).1
          (freeEdgeMap D (boxEdgeFinset D R₂) e).2)).Walk a b →
      ∀ (ha : a.1 ∈ boxVertFinset D R₁), ¬ isBoxInterior D R₁ b.1 →
      ∃ u : ↥(boxVertFinset D R₁), ¬ isBoxInterior D R₁ u.1 ∧
        (openGraph (boxVertEdgeEnds D R₁)
          (fun e => ω (freeEdgeMap D (boxEdgeFinset D R₁) e).1
            (freeEdgeMap D (boxEdgeFinset D R₁) e).2)).Reachable ⟨a.1, ha⟩ u := by
    intro a b pw
    induction pw with
    | nil => intro ha hb; exact ⟨⟨_, ha⟩, hb, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hadj rest ih =>
      intro ha hb
      by_cases hx_int : isBoxInterior D R₁ x.1
      · rcases hadj with ⟨hne, e, he_open, he_ends⟩
        have hy_box : y.1 ∈ boxVertFinset D R₁ := by
          rw [mem_boxVertFinset_iff]; intro j
          rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx_eq : e.1.1 = x.1 := congrArg Subtype.val h1
            have hy_eq : stepVertex D e.1.1 e.1.2 = y.1 := congrArg Subtype.val h2
            rw [← hy_eq, hx_eq]
            by_cases hj : j = e.1.2
            · rw [hj]; simp only [stepVertex, Function.update_self]; have h := hx_int e.1.2; exact ⟨by omega, by omega⟩
            · simp only [stepVertex, Function.update_of_ne hj]; have := hx_int j; omega
          · have hy_eq : e.1.1 = y.1 := congrArg Subtype.val h1
            have hx_eq : stepVertex D e.1.1 e.1.2 = x.1 := congrArg Subtype.val h2
            rw [← hy_eq]
            have he_b := mem_boxEdgeFinset_iff.mp e.2
            by_cases hj : j = e.1.2
            · rw [hj]; have h := hx_int e.1.2; rw [← hx_eq] at h; simp [stepVertex] at h; exact ⟨by omega, by omega⟩
            · have h := hx_int j; rw [← hx_eq] at h; simp [stepVertex, hj] at h; omega
        have he_in_R1 : e.1 ∈ boxEdgeFinset D R₁ := by
          rw [mem_boxEdgeFinset_iff]
          rcases he_ends with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hx_eq : e.1.1 = x.1 := congrArg Subtype.val h1
            rw [hx_eq]
            exact ⟨fun j => ⟨(hx_int j).1.le, (hx_int j).2.le⟩, (hx_int e.1.2).2⟩
          · have hy_eq : e.1.1 = y.1 := congrArg Subtype.val h1
            have hx_eq : stepVertex D e.1.1 e.1.2 = x.1 := congrArg Subtype.val h2
            rw [hy_eq]
            refine ⟨mem_boxVertFinset_iff.mp hy_box, ?_⟩
            have h1' := (hx_int e.1.2).2
            rw [← hx_eq] at h1'; simp only [stepVertex, Function.update_self] at h1'
            rw [← hy_eq]; omega
        have hstep : (openGraph (boxVertEdgeEnds D R₁)
            (fun e => ω (freeEdgeMap D (boxEdgeFinset D R₁) e).1
              (freeEdgeMap D (boxEdgeFinset D R₁) e).2)).Adj ⟨x.1, ha⟩ ⟨y.1, hy_box⟩ := by
          refine ⟨fun h => hne (Subtype.ext (congrArg (fun p : ↥(boxVertFinset D R₁) => p.1) h)), ⟨e.1, he_in_R1⟩, he_open, ?_⟩
          rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨Subtype.ext (congrArg (fun p : ↥(boxVertFinset D R₂) => p.1) h1), Subtype.ext (congrArg (fun p : ↥(boxVertFinset D R₂) => p.1) h2)⟩
          · right; exact ⟨Subtype.ext (congrArg (fun p : ↥(boxVertFinset D R₂) => p.1) h1), Subtype.ext (congrArg (fun p : ↥(boxVertFinset D R₂) => p.1) h2)⟩
        rcases ih hy_box hb with ⟨u, hu, hru⟩
        exact ⟨u, hu, hstep.reachable.trans hru⟩
      · exact ⟨⟨x.1, ha⟩, hx_int, SimpleGraph.Reachable.refl _⟩
  have h0_mem : (fun _ : Fin D => (0 : ℤ)) ∈ boxVertFinset D R₁ := by
    rw [mem_boxVertFinset_iff]; intro _; omega
  have hv_not_R1 : ¬ isBoxInterior D R₁ v.1 := by
    intro hint; apply hv_bdry; intro j
    have hj := hint j; exact ⟨by omega, by omega⟩
  exact hwalk w h0_mem hv_not_R1

/-- Any open path on `𝕋_{2m}^D` from `0` to `y` with `R < torusMaxDist y` (and `R < m`)
    yields an open path inside `boxEdgeFinset D R` from `0` to `∂Λ_R`. -/
lemma torus_conn_far_implies_originToBdry {D R m : ℕ} (hRm : R < m)
    {ω : TorusEdge D m → Bool} {y : TorusVertex D m}
    (hreach : (openGraph (torusEdgeEnds D m) ω).Reachable (torusZeroMode D m (by omega)) y)
    (hfar : R < torusMaxDist y) :
    originToBdryPred D R (fun e => ω (boxEdgeToTorusEdge (by omega) e)) = true := by
  have hm : 1 ≤ m := by omega
  rw [originToBdryPred_eq_true_iff]
  rcases hreach with ⟨w⟩
  have hwalk : ∀ {a b : TorusVertex D m},
      (openGraph (torusEdgeEnds D m) ω).Walk a b →
      ∀ u : ↥(boxVertFinset D R), latToTorus hm u.1 = a →
      R < torusMaxDist b →
      ∃ v : ↥(boxVertFinset D R), ¬ isBoxInterior D R v.1 ∧
        (openGraph (boxVertEdgeEnds D R) (fun e => ω (boxEdgeToTorusEdge hm e))).Reachable u v := by
    intro a b pw
    induction pw with
    | nil =>
      intro u hu hfb
      exfalso
      have hle : torusMaxDist (latToTorus hm u.1) ≤ R := by
        unfold torusMaxDist
        apply Finset.sup_le; intro j _
        change torusCoordDist m (intToTorusCoord m hm (u.1 j)) ≤ R
        rw [torusCoordDist_intToTorusCoord hRm (mem_boxVertFinset_iff.mp u.2 j)]
        have := mem_boxVertFinset_iff.mp u.2 j; omega
      rw [hu] at hle; omega
    | @cons x z t hadj rest ih =>
      intro u hu hft
      by_cases hu_int : isBoxInterior D R u.1
      · rcases hadj with ⟨_, e, he_open, he_ends⟩
        rcases he_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he_in : (u.1, e.1) ∈ boxEdgeFinset D R := by
            rw [mem_boxEdgeFinset_iff]
            exact ⟨fun j => ⟨(hu_int j).1.le, (hu_int j).2.le⟩, (hu_int e.1).2⟩
          let u' : ↥(boxVertFinset D R) := ⟨stepVertex D u.1 e.1, stepVertex_mem_boxVertFinset he_in⟩
          have he_eq : boxEdgeToTorusEdge hm ⟨(u.1, e.1), he_in⟩ = e := by
            rcases e with ⟨j, x₀⟩
            exact Prod.ext rfl (by change latToTorus hm u.1 = x₀; rw [hu]; exact h1.symm)
          have hstep : (openGraph (boxVertEdgeEnds D R)
              (fun e => ω (boxEdgeToTorusEdge hm e))).Adj u u' := by
            refine ⟨fun h => ?_, ⟨(u.1, e.1), he_in⟩, by dsimp only; rw [he_eq]; exact he_open, Or.inl ⟨rfl, rfl⟩⟩
            have hval : stepVertex D u.1 e.1 = u.1 := (congrArg Subtype.val h).symm
            have := congrFun hval e.1; simp [stepVertex] at this
          have hz_eq : latToTorus hm u'.1 = z := by
            change latToTorus hm (stepVertex D u.1 e.1) = z
            rw [latToTorus_stepVertex hm u.1 e.1, hu, ← h1]
            exact h2
          rcases ih u' hz_eq hft with ⟨v, hv, hrv⟩
          exact ⟨v, hv, hstep.reachable.trans hrv⟩
        · let v0 : LatVertex D := Function.update u.1 e.1 (u.1 e.1 - 1)
          have he_in : (v0, e.1) ∈ boxEdgeFinset D R := by
            rw [mem_boxEdgeFinset_iff]
            refine ⟨fun j => ?_, by simp only [v0, Function.update_self]; have := hu_int e.1; omega⟩
            by_cases hj : j = e.1
            · rw [hj]; simp only [v0, Function.update_self]; have := hu_int e.1; omega
            · simp only [v0, Function.update_of_ne hj]; have := hu_int j; omega
          let u' : ↥(boxVertFinset D R) := ⟨v0, mem_boxVertFinset_iff.mpr (mem_boxEdgeFinset_iff.mp he_in).1⟩
          have hstep_v0 : stepVertex D v0 e.1 = u.1 := by
            funext j; by_cases hj : j = e.1
            · subst hj; simp [stepVertex, v0]
            · simp [stepVertex, v0, hj]
          have hz_eq : latToTorus hm u'.1 = z := by
            apply torusNext_injective e.1
            change torusNext e.1 (latToTorus hm v0) = torusNext e.1 z
            rw [← latToTorus_stepVertex hm v0 e.1, hstep_v0, hu, ← h2, ← h1]; rfl
          have he_eq : boxEdgeToTorusEdge hm ⟨(v0, e.1), he_in⟩ = e := by
            rcases e with ⟨j, z₀⟩
            exact Prod.ext rfl (by change latToTorus hm v0 = z₀; rw [hz_eq]; exact h1.symm)
          have hstep : (openGraph (boxVertEdgeEnds D R)
              (fun e => ω (boxEdgeToTorusEdge hm e))).Adj u u' := by
            refine ⟨fun h => ?_, ⟨(v0, e.1), he_in⟩, by dsimp only; rw [he_eq]; exact he_open,
              Or.inr ⟨rfl, Subtype.ext hstep_v0⟩⟩
            have hval : v0 = u.1 := (congrArg Subtype.val h).symm
            have := congrFun hval e.1; simp [v0] at this
          rcases ih u' hz_eq hft with ⟨v, hv, hrv⟩
          exact ⟨v, hv, hstep.reachable.trans hrv⟩
      · exact ⟨u, hu_int, SimpleGraph.Reachable.refl u⟩
  exact hwalk w ⟨fun _ => 0, by rw [mem_boxVertFinset_iff]; intro _; omega⟩ (latToTorus_zero hm) hfar

/-- **Finite-Volume Wired-Box Arm Lower Bound (`D ≥ 3, q ≥ 2`, large `p`)**:
    For every `R ≥ 1` and every `n ≥ R`,
    `ENNReal.ofReal (1 / 4) ≤ wiredBoxFKMeasure D n p q (originToBdryEvent D R)`. -/
theorem wiredBoxFKMeasure_originToBdry_lb (D q : ℕ) (hD : 3 ≤ D) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 2 * (q : ℝ) ^ 2 * watsonConst D / ((q : ℝ) - 1) ≤ -Real.log (1 - p))
    {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) :
    ENNReal.ofReal ((1 : ℝ) / 4) ≤
      wiredBoxFKMeasure D n p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))
        (originToBdryEvent D R) := by
  let m : ℕ := max (n + 1) (3 * R)
  have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  have hRm : R < m := lt_of_le_of_lt hRn hnm
  have hm : 1 ≤ m := by omega
  have hsize : 4 * (3 * R) ^ D ≤ (2 * m) ^ D := by
    have h4 : 4 * (3 * R) ^ D ≤ (6 * R) ^ D := by
      have h2 : 4 ≤ 2 ^ D := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
      calc 4 * (3 * R) ^ D ≤ 2 ^ D * (3 * R) ^ D := Nat.mul_le_mul_right _ h2
        _ = (2 * (3 * R)) ^ D := (Nat.mul_pow 2 (3 * R) D).symm
        _ = (6 * R) ^ D := by ring_nf
    have hle : 6 * R ≤ 2 * m := by
      have : 3 * R ≤ m := le_max_right _ _; omega
    exact le_trans h4 (Nat.pow_le_pow_left hle D)
  rcases torus_fk_exists_far_conn D q hD hq hp0 hp1 hβ hR hm hsize with ⟨y, hfar, hconn⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let fR : (↥(boxEdgeFinset D R) → Bool) → ℝ :=
    fun ω => if originToBdryPred D R ω then 1 else 0
  let fn : (↥(boxEdgeFinset D n) → Bool) → ℝ :=
    fun ω => fR (fun e => ω ⟨e.1, boxEdgeFinset_mono hRn e.2⟩)
  have hfn_mono : Monotone fn := by
    intro ω₁ ω₂ hle
    exact originToBdryPred_mono D R (fun e => hle ⟨e.1, boxEdgeFinset_mono hRn e.2⟩)
  have h1 : (1 : ℝ) / 4 ≤
      (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 hq0).expect
        (fun ω => fn (fun e => ω (boxEdgeToTorusEdge hm e))) := by
    refine le_trans hconn ?_
    unfold torusFKConnProb FinDist.expect
    apply Finset.sum_le_sum; intro ω _
    apply mul_le_mul_of_nonneg_left _
      ((fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 hq0).nonneg ω)
    by_cases hr : (openGraph (torusEdgeEnds D m) ω).Reachable (torusZeroMode D m hm) y
    · have hbdry := torus_conn_far_implies_originToBdry hRm hr hfar
      dsimp only
      rw [ite_eq_left hr]
      change (1 : ℝ) ≤ if originToBdryPred D R (fun e => ω (boxEdgeToTorusEdge hm ⟨e.1, boxEdgeFinset_mono hRn e.2⟩)) = true then 1 else 0
      have heq_f : (fun e : ↥(boxEdgeFinset D R) => ω (boxEdgeToTorusEdge hm ⟨e.1, boxEdgeFinset_mono hRn e.2⟩)) =
          (fun e : ↥(boxEdgeFinset D R) => ω (boxEdgeToTorusEdge hm e)) := by
        funext e; rfl
      rw [heq_f, hbdry]; norm_num
    · simp [hr]; dsimp [fn, fR]; split_ifs <;> norm_num
  have h2 :=
    torus_expect_le_wiredBox_expect (D := D) (n := n) (m := m) (q := q) (by omega) hnm (by omega) hp0 hp1 fn hfn_mono
  have hle_real : (1 : ℝ) / 4 ≤
      (fkDist (wiredBoxEdgeEnds D n) p (q : ℝ) hp0 hp1 hq0).expect fn :=
    h1.trans (by convert h2)
  classical
  rw [wiredBoxFKMeasure,
    embedFinDist_apply_eq_ofReal_expect (freeEdgeMap D (boxEdgeFinset D n)) (allOpenConfig D)
      (fkDist (wiredBoxEdgeEnds D n) p (q : ℝ) hp0 hp1 hq0)
      (originToBdryEvent_isCylinder D R).measurableSet]
  refine ENNReal.ofReal_le_ofReal (le_trans hle_real ?_)
  apply le_of_eq
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hiff : embedConfig (freeEdgeMap D (boxEdgeFinset D n)) (allOpenConfig D) ω ∈ originToBdryEvent D R ↔
      originToBdryPred D R (fun e => ω ⟨e.1, boxEdgeFinset_mono hRn e.2⟩) = true := by
    change originToBdryPred D R (fun e =>
        embedConfig (freeEdgeMap D (boxEdgeFinset D n)) (allOpenConfig D) ω
          (freeEdgeMap D (boxEdgeFinset D R) e).1 (freeEdgeMap D (boxEdgeFinset D R) e).2) = true ↔ _
    have hfun : (fun e : ↥(boxEdgeFinset D R) =>
        embedConfig (freeEdgeMap D (boxEdgeFinset D n)) (allOpenConfig D) ω
          (freeEdgeMap D (boxEdgeFinset D R) e).1 (freeEdgeMap D (boxEdgeFinset D R) e).2) =
        (fun e : ↥(boxEdgeFinset D R) => ω ⟨e.1, boxEdgeFinset_mono hRn e.2⟩) := by
      funext e
      have he_eq : freeEdgeMap D (boxEdgeFinset D R) e =
          freeEdgeMap D (boxEdgeFinset D n) ⟨e.1, boxEdgeFinset_mono hRn e.2⟩ := rfl
      rw [he_eq]
      unfold embedConfig
      have hex : ∃ e₀ : ↥(boxEdgeFinset D n),
          freeEdgeMap D (boxEdgeFinset D n) e₀ = ((freeEdgeMap D (boxEdgeFinset D n) ⟨e.1, boxEdgeFinset_mono hRn e.2⟩).1, (freeEdgeMap D (boxEdgeFinset D n) ⟨e.1, boxEdgeFinset_mono hRn e.2⟩).2) ∨
          freeEdgeMap D (boxEdgeFinset D n) e₀ = ((freeEdgeMap D (boxEdgeFinset D n) ⟨e.1, boxEdgeFinset_mono hRn e.2⟩).2, (freeEdgeMap D (boxEdgeFinset D n) ⟨e.1, boxEdgeFinset_mono hRn e.2⟩).1) :=
        ⟨⟨e.1, boxEdgeFinset_mono hRn e.2⟩, Or.inl rfl⟩
      rw [dite_eq_left hex]
      congr 1
      exact freeEdgeMap_undirectedInj D (boxEdgeFinset D n) _ _ hex.choose_spec
    rw [hfun]
  congr 1
  by_cases hp : originToBdryPred D R (fun e => ω ⟨e.1, boxEdgeFinset_mono hRn e.2⟩) = true
  · rw [show fn ω = 1 by dsimp [fn, fR]; rw [ite_eq_left hp]]
    simp only [hiff.mpr hp, ↓reduceIte]
  · rw [show fn ω = 0 by dsimp [fn, fR]; rw [ite_eq_right hp]]
    simp only [show ¬ (embedConfig (freeEdgeMap D (boxEdgeFinset D n)) (allOpenConfig D) ω ∈ originToBdryEvent D R) from fun h => hp (hiff.mp h), ↓reduceIte]

/-- **Infinite-Volume Wired FK Arm Lower Bound (`D ≥ 3, q ≥ 2`, large `p`)**:
    `1/4 ≤ ϕ¹_{ℤ^D, p, q}(0 ↔ ∂Λ_R)` for every `R ≥ 1`. -/
theorem wiredFKMeasure_originToBdry_lb (D q : ℕ) (hD : 3 ≤ D) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 2 * (q : ℝ) ^ 2 * watsonConst D / ((q : ℝ) - 1) ≤ -Real.log (1 - p))
    {R : ℕ} (hR : 1 ≤ R) :
    ENNReal.ofReal ((1 : ℝ) / 4) ≤
      wiredFKMeasure (d := D) (by omega) hp0 hp1 (q := (q : ℝ)) (by exact_mod_cast (by omega : 1 ≤ q))
        (originToBdryEvent D R) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have ht := wiredFKMeasure_tendsto (d := D) (by omega) hp0 hp1 hq1 (originToBdryEvent_isCylinder D R)
  have hev : ∀ᶠ n in Filter.atTop,
      ENNReal.ofReal ((1 : ℝ) / 4) ≤
        wiredBoxFKMeasure D n p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))
          (originToBdryEvent D R) :=
    Filter.eventually_atTop.mpr ⟨R, fun n hRn =>
      wiredBoxFKMeasure_originToBdry_lb D q hD hq hp0 hp1 hβ hR hRn⟩
  exact ge_of_tendsto ht hev

/-- **First-Principles Supercritical Bulk Percolation on `ℤ^D` (`D ≥ 3, q ≥ 2`, large `p`)**:
    `1/4 ≤ ϕ¹_{ℤ^D, p, q}(⋂ R, {0 ↔ ∂Λ_{R+1}})`. -/
theorem wiredFKMeasure_supercritical_bulk_percolation (D q : ℕ) (hD : 3 ≤ D) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : 2 * (q : ℝ) ^ 2 * watsonConst D / ((q : ℝ) - 1) ≤ -Real.log (1 - p)) :
    ENNReal.ofReal ((1 : ℝ) / 4) ≤
      wiredFKMeasure (d := D) (by omega) hp0 hp1 (q := (q : ℝ)) (by exact_mod_cast (by omega : 1 ≤ q))
        (⋂ R : ℕ, originToBdryEvent D (R + 1)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  let μ := wiredFKMeasure (d := D) (by omega) hp0 hp1 (q := (q : ℝ)) hq1
  have hmeas : ∀ R : ℕ, NullMeasurableSet (originToBdryEvent D (R + 1)) μ := fun R =>
    ((originToBdryEvent_isCylinder D (R + 1)).measurableSet).nullMeasurableSet
  have hanti : Antitone (fun R : ℕ => originToBdryEvent D (R + 1)) := fun R₁ R₂ hR =>
    originToBdryEvent_anti D (Nat.add_le_add_right hR 1)
  have ht : Filter.Tendsto (fun R : ℕ => μ (originToBdryEvent D (R + 1))) Filter.atTop
      (nhds (μ (⋂ R : ℕ, originToBdryEvent D (R + 1)))) :=
    MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun R =>
    wiredFKMeasure_originToBdry_lb D q hD hq hp0 hp1 hβ (Nat.succ_pos R))

end SupercriticalBulk

end SlabPercolation
