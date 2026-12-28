import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import SlabPercolation.FiniteFK
import SlabPercolation.FiniteFKG
import SlabPercolation.TorusGaussianDomination

/-!
# Concrete Torus Edwards–Sokal Coupling and FK Infrared Bound

This module builds the exact first-principles bridge on the `D`-dimensional discrete torus
`TorusVertex D m = Fin D → Fin (2 * m)` (`m ≥ 1`, integer cluster weight `q ≥ 2`, `0 < p < 1`)
between:
- the **FSS76 reflection-positive Potts Gibbs measure** `torusGibbsDist` (`TorusGaussianDomination.lean`),
- the **Edwards–Sokal joint coupling** `esWeight` (`FiniteFK.lean`), and
- the **FK random-cluster measure** `fkDist` (`FiniteFKG.lean`).

Main theorems (all 0 `sorry`, 0 custom `axiom`):
1. `torusPottsWeight_eq_es_marginal`:
   With `β = -Real.log (1 - p)` and the one-hot Potts embedding `pottsOneHot q s a = 1_{s = a}`,
   the unnormalized torus Gibbs weight of `σ` equals `∑ ω, esWeight (torusEdgeEnds D m) p σ ω`
   **identically** (no leftover multiplicative constant!).
2. `torusES_Z_eq_torusZ` & `torusES_Z_eq_fkZ`:
   The Edwards–Sokal partition function equals both `torusZ D m q (-Real.log (1 - p)) (fun _ => 1) (pottsOneHot q) 0`
   and `∑ ω, fkWeight (torusEdgeEnds D m) p q ω`.
3. `torusES_potts_marginal` & `torusES_fk_marginal`:
   The spin marginal of `torusESDist` is `torusPottsDist` (`= torusGibbsDist`), and its bond
   marginal is `fkDist (torusEdgeEnds D m) p q`.
4. `es_two_point_conn_identity` & `torus_potts_two_point_eq_fk_conn`:
   For any colour `a : Fin q` and any vertices `x, y`,
   `𝔼_Potts[1_{σ x = a} · 1_{σ y = a}] - 1 / q² = ((q - 1) / q²) · ϕ_FK(x ↔ y)`.
5. `torus_fk_infrared_bound`:
   Plugging the single-colour test field `h x a = if a = a₀ then f x else 0` into
   `fss76_infrared_var_bound_torus` yields the exact **Torus FK Infrared Bound**:
   `((q - 1) / q²) · ∑ x, ∑ y, (-Δ f)(x) · (-Δ f)(y) · ϕ_FK(x ↔ y) ≤ (∑ j, ∑ x, (f x - f (x + e_j))²) / (-Real.log (1 - p))`.
-/

namespace SlabPercolation

/-! ## Section 1: Torus Edges, One-Hot Potts Embedding, and Exact Weight Identity -/

section TorusPottsWeights

/-- Oriented nearest-neighbor edges on the `D`-dimensional torus `TorusVertex D m`. -/
abbrev TorusEdge (D m : ℕ) := Fin D × TorusVertex D m

/-- Endpoint map `e = (j, x) ↦ (x, x + e_j)` on `TorusVertex D m`. -/
def torusEdgeEnds (D m : ℕ) (e : TorusEdge D m) : TorusVertex D m × TorusVertex D m :=
  (e.2, torusNext e.1 e.2)

/-- One-hot Potts spin embedding `φ(s)_a = 1_{s = a} ∈ {0, 1}`. -/
def pottsOneHot (q : ℕ) (s a : Fin q) : ℝ :=
  if s = a then 1 else 0

/-- Squared Euclidean distance between two one-hot Potts spins is `0` if equal and `2` if distinct. -/
lemma sum_sq_pottsOneHot_sub {q : ℕ} (s₁ s₂ : Fin q) :
    ∑ a : Fin q, (pottsOneHot q s₁ a - pottsOneHot q s₂ a) ^ 2 =
      if s₁ = s₂ then 0 else 2 := by
  by_cases h : s₁ = s₂
  · subst h; simp [pottsOneHot]
  · rw [ite_eq_right h]
    have hterm : ∀ a : Fin q,
        (pottsOneHot q s₁ a - pottsOneHot q s₂ a) ^ 2 =
        (if a = s₁ then (1 : ℝ) else 0) + (if a = s₂ then (1 : ℝ) else 0) := by
      intro a
      unfold pottsOneHot
      by_cases h1 : s₁ = a
      · subst h1
        have h2 : s₂ ≠ s₁ := Ne.symm h
        simp [h2, h]
      · by_cases h2 : s₂ = a
        · subst h2
          simp [h1, Ne.symm h1]
        · have h1' : a ≠ s₁ := Ne.symm h1
          have h2' : a ≠ s₂ := Ne.symm h2
          simp [h1, h2, h1', h2']
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num

/-- **Exact Torus Potts–ES Weight Identity**:
    With `β = -Real.log (1 - p)` (`p < 1`), the unnormalized torus Gibbs weight of `σ` under
    `pottsOneHot q` equals `∑ ω, esWeight (torusEdgeEnds D m) p σ ω` identically. -/
theorem torusPottsWeight_eq_es_marginal (D m q : ℕ) {p : ℝ} (hp1 : p < 1)
    (σ : TorusVertex D m → Fin q) :
    Real.exp (-((-Real.log (1 - p)) / 2) *
      ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin q,
        (pottsOneHot q (σ x) a - pottsOneHot q (σ (torusNext j x)) a) ^ 2) =
    ∑ ω : TorusEdge D m → Bool, esWeight (torusEdgeEnds D m) p σ ω := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  rw [es_potts_marginal (torusEdgeEnds D m) p hp1 σ]
  simp_rw [sum_sq_pottsOneHot_sub]
  -- Rewrite the product sum over `TorusEdge D m = Fin D × TorusVertex D m`.
  have hsum_split :
      (∑ j : Fin D, ∑ x : TorusVertex D m, if σ x = σ (torusNext j x) then (0 : ℝ) else 2) =
      2 * ((Fintype.card (TorusEdge D m) : ℝ) -
        ∑ e : TorusEdge D m, if σ (torusEdgeEnds D m e).1 = σ (torusEdgeEnds D m e).2 then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    have hcard : (Fintype.card (TorusEdge D m) : ℝ) =
        ∑ j : Fin D, ∑ _x : TorusVertex D m, (1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_prod, Nat.cast_mul]
    rw [hcard, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    simp only [torusEdgeEnds]
    by_cases h : σ x = σ (torusNext j x) <;> simp [h]
  rw [hsum_split]
  have hexp_pow : (1 - p) ^ Fintype.card (TorusEdge D m) =
      Real.exp (Real.log (1 - p) * (Fintype.card (TorusEdge D m) : ℝ)) := by
    rw [mul_comm (Real.log (1 - p)), Real.exp_natCast_mul, Real.exp_log h1mp]
  rw [hexp_pow, ← Real.exp_add]
  congr 1
  ring

/-- The concrete `q`-state Potts Gibbs distribution on `TorusVertex D m` at `β = -log(1 - p)`. -/
noncomputable def torusPottsDist (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (_hp1 : p < 1) :
    FinDist (TorusVertex D m → Fin q) :=
  torusGibbsDist D m q (-Real.log (1 - p)) (fun _ => 1) (pottsOneHot q)
    (fun _ => zero_le_one)
    (by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      simpa using hq_pos)

/-- Total Edwards–Sokal partition function on `TorusVertex D m` equals `torusZ ... 0`. -/
theorem torusES_Z_eq_torusZ (D m q : ℕ) {p : ℝ} (hp1 : p < 1) :
    (∑ σ : TorusVertex D m → Fin q, ∑ ω : TorusEdge D m → Bool,
      esWeight (torusEdgeEnds D m) p σ ω) =
    torusZ D m q (-Real.log (1 - p)) (fun _ => 1) (pottsOneHot q) 0 := by
  unfold torusZ
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.prod_const_one, one_mul, Pi.zero_apply, sub_zero]
  exact (torusPottsWeight_eq_es_marginal D m q hp1 σ).symm

/-- Total Edwards–Sokal partition function on `TorusVertex D m` equals the FK partition function. -/
theorem torusES_Z_eq_fkZ (D m q : ℕ) (p : ℝ) :
    (∑ σ : TorusVertex D m → Fin q, ∑ ω : TorusEdge D m → Bool,
      esWeight (torusEdgeEnds D m) p σ ω) =
    ∑ ω : TorusEdge D m → Bool, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [es_fk_marginal (torusEdgeEnds D m) p ω]
  unfold fkWeight compCount
  congr 2
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

lemma torusES_Z_pos (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ∑ σ : TorusVertex D m → Fin q, ∑ ω : TorusEdge D m → Bool,
      esWeight (torusEdgeEnds D m) p σ ω := by
  rw [torusES_Z_eq_fkZ]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  exact Finset.sum_pos (fun ω _ => fkWeight_pos (torusEdgeEnds D m) hp0 hp1 hq0 ω)
    Finset.univ_nonempty

/-- The concrete Edwards–Sokal joint probability distribution on
    `(TorusVertex D m → Fin q) × (TorusEdge D m → Bool)`. -/
noncomputable def torusESDist (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    FinDist ((TorusVertex D m → Fin q) × (TorusEdge D m → Bool)) where
  p σω := esWeight (torusEdgeEnds D m) p σω.1 σω.2 /
    (∑ σ : TorusVertex D m → Fin q, ∑ ω : TorusEdge D m → Bool,
      esWeight (torusEdgeEnds D m) p σ ω)
  nonneg σω := by
    apply div_nonneg _ (torusES_Z_pos D m q hq hp0 hp1).le
    unfold esWeight
    split_ifs
    · unfold bondWeight
      exact Finset.prod_nonneg fun e _ => by split_ifs <;> linarith
    · exact le_rfl
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    exact div_self (torusES_Z_pos D m q hq hp0 hp1).ne'

/-- **Spin Marginal Theorem**: the spin marginal of `torusESDist` is `torusPottsDist`. -/
theorem torusES_potts_marginal (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (F : (TorusVertex D m → Fin q) → ℝ) :
    (torusESDist D m q hq hp0 hp1).expect (fun σω => F σω.1) =
    (torusPottsDist D m q hq hp1).expect F := by
  unfold FinDist.expect torusESDist torusPottsDist torusGibbsDist
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [← Finset.sum_mul, ← Finset.sum_div]
  rw [← torusPottsWeight_eq_es_marginal D m q hp1 σ, torusES_Z_eq_torusZ D m q hp1]
  simp only [Finset.prod_const_one, one_mul]

/-- **Bond Marginal Theorem**: the bond marginal of `torusESDist` is `fkDist (torusEdgeEnds D m) p q`. -/
theorem torusES_fk_marginal (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (G : (TorusEdge D m → Bool) → ℝ) :
    (torusESDist D m q hq hp0 hp1).expect (fun σω => G σω.2) =
    (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).expect G := by
  classical
  unfold FinDist.expect torusESDist fkDist
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp_rw [← Finset.sum_mul, ← Finset.sum_div]
  rw [es_fk_marginal (torusEdgeEnds D m) p ω, torusES_Z_eq_fkZ D m q p]
  unfold fkWeight compCount
  have hsub : @Fintype.card (openGraph (torusEdgeEnds D m) ω).ConnectedComponent _ =
      @Fintype.card (openGraph (torusEdgeEnds D m) ω).ConnectedComponent (Fintype.ofFinite _) :=
    congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  rw [hsub]

end TorusPottsWeights

/-! ## Section 2: Exact Edwards–Sokal Two-Point Connection Identity -/

section TwoPointIdentity

open Classical

/-- Counting functions `f : α → Fin q` with a single coordinate fixed (`f c = a`). -/
private lemma card_fun_fix_one {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    (c : α) (a : Fin q) :
    q * (Finset.univ.filter fun f : α → Fin q => f c = a).card = q ^ Fintype.card α := by
  classical
  -- Map `(b, f)` with `f c = a` to `Function.update f c b` (bijection with `α → Fin q`).
  let S := Finset.univ.filter fun f : α → Fin q => f c = a
  let e : (Fin q × ↥S) ≃ (α → Fin q) :=
    { toFun := fun ⟨b, f⟩ => Function.update f.1 c b
      invFun := fun g =>
        ⟨g c, ⟨Function.update g c a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
      left_inv := fun ⟨b, ⟨f, hf⟩⟩ => by
        have hfc : f c = a := (Finset.mem_filter.mp hf).2
        apply Prod.ext
        · simp
        · apply Subtype.ext
          funext x
          by_cases hx : x = c
          · subst hx; simp [hfc]
          · simp [Function.update_of_ne hx]
      right_inv := fun g => by
        funext x
        by_cases hx : x = c
        · subst hx; simp
        · simp [Function.update_of_ne hx] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_fun] at hcard
  exact hcard

/-- Counting functions `f : α → Fin q` with two distinct coordinates fixed (`f c₁ = a ∧ f c₂ = a`). -/
private lemma card_fun_fix_two {α : Type*} [Fintype α] [DecidableEq α] {q : ℕ}
    {c₁ c₂ : α} (hne : c₁ ≠ c₂) (a : Fin q) :
    q * q * (Finset.univ.filter fun f : α → Fin q => f c₁ = a ∧ f c₂ = a).card =
      q ^ Fintype.card α := by
  classical
  let S := Finset.univ.filter fun f : α → Fin q => f c₁ = a ∧ f c₂ = a
  let e : ((Fin q × Fin q) × ↥S) ≃ (α → Fin q) :=
    { toFun := fun ⟨⟨b₁, b₂⟩, f⟩ => Function.update (Function.update f.1 c₁ b₁) c₂ b₂
      invFun := fun g =>
        ⟨⟨g c₁, g c₂⟩,
         ⟨Function.update (Function.update g c₁ a) c₂ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by simp [Function.update_of_ne hne], by simp⟩⟩⟩⟩
      left_inv := fun ⟨⟨b₁, b₂⟩, ⟨f, hf⟩⟩ => by
        have hfc := (Finset.mem_filter.mp hf).2
        apply Prod.ext
        · apply Prod.ext
          · simp [Function.update_of_ne hne]
          · simp
        · apply Subtype.ext
          funext x
          by_cases hx2 : x = c₂
          · subst hx2; simp [hfc.2]
          · by_cases hx1 : x = c₁
            · subst hx1; simp [Function.update_of_ne hne, hfc.1]
            · simp [Function.update_of_ne hx2, Function.update_of_ne hx1]
      right_inv := fun g => by
        funext x
        by_cases hx2 : x = c₂
        · subst hx2; simp
        · by_cases hx1 : x = c₁
          · subst hx1; simp [Function.update_of_ne hne]
          · simp [Function.update_of_ne hx2, Function.update_of_ne hx1] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_fun] at hcard
  exact hcard

/-- **Exact Per-Configuration Edwards–Sokal Two-Point Sum**:
    For any finite graph `(V, E, ends)`, `q ≥ 1`, colour `a : Fin q`, vertices `x, y : V`,
    and bond configuration `ω : E → Bool`:
    `∑ σ, esWeight ends p σ ω * 1_{σ x = a} * 1_{σ y = a}`
    `= fkWeight ends p q ω * (1 / q² + ((q - 1) / q²) * 1_{x ↔_ω y})`. -/
theorem es_two_point_sum_per_omega {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {q : ℕ} (hq : 1 ≤ q) (ends : E → V × V) (p : ℝ) (a : Fin q) (x y : V) (ω : E → Bool) :
    (∑ σ : V → Fin q,
      esWeight ends p σ ω * (pottsOneHot q (σ x) a * pottsOneHot q (σ y) a)) =
    fkWeight ends p (q : ℝ) ω *
      (1 / (q : ℝ) ^ 2 + (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
        if (openGraph ends ω).Reachable x y then 1 else 0) := by
  classical
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hsum_eq :
      (∑ σ : V → Fin q,
        esWeight ends p σ ω * (pottsOneHot q (σ x) a * pottsOneHot q (σ y) a)) =
      bondWeight p ω *
        ((Finset.univ.filter fun σ : V → Fin q => esCompat ends σ ω ∧ σ x = a ∧ σ y = a).card : ℝ) := by
    have h1 : ∀ σ : V → Fin q,
        esWeight ends p σ ω * (pottsOneHot q (σ x) a * pottsOneHot q (σ y) a) =
        if esCompat ends σ ω ∧ σ x = a ∧ σ y = a then bondWeight p ω else 0 := by
      intro σ
      unfold esWeight pottsOneHot
      by_cases hc : esCompat ends σ ω <;> by_cases hx : σ x = a <;> by_cases hy : σ y = a <;>
        simp [hc, hx, hy]
    simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_eq]
  unfold fkWeight compCount
  -- Transfer the cardinality to component colourings via `esCompatEquiv ends ω`.
  let cx := (openGraph ends ω).connectedComponentMk x
  let cy := (openGraph ends ω).connectedComponentMk y
  have hcard_eq :
      (Finset.univ.filter fun σ : V → Fin q => esCompat ends σ ω ∧ σ x = a ∧ σ y = a).card =
      (Finset.univ.filter fun f : (openGraph ends ω).ConnectedComponent → Fin q =>
        f cx = a ∧ f cy = a).card := by
    let S₁ := Finset.univ.filter fun σ : V → Fin q => esCompat ends σ ω ∧ σ x = a ∧ σ y = a
    let S₂ := Finset.univ.filter fun f : (openGraph ends ω).ConnectedComponent → Fin q =>
      f cx = a ∧ f cy = a
    let eqv : ↥S₁ ≃ ↥S₂ :=
      { toFun := fun ⟨σ, hσ⟩ =>
          have h := (Finset.mem_filter.mp hσ).2
          ⟨esCompatEquiv ends ω ⟨σ, h.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h.2.1, h.2.2⟩⟩⟩
        invFun := fun ⟨f, hf⟩ =>
          have h := (Finset.mem_filter.mp hf).2
          let s := (esCompatEquiv ends ω).symm f
          ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s.2, h.1, h.2⟩⟩⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          have h := (Finset.mem_filter.mp hσ).2
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val ((esCompatEquiv ends ω).left_inv ⟨σ, h.1⟩)
        right_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext
          exact (esCompatEquiv ends ω).right_inv f }
    simpa [Fintype.card_coe] using Fintype.card_congr eqv
  rw [hcard_eq, mul_assoc]
  congr 1
  by_cases hreach : (openGraph ends ω).Reachable x y
  · rw [ite_eq_left hreach]
    have hc_eq : cx = cy := SimpleGraph.ConnectedComponent.eq.mpr hreach
    have hfilt : (Finset.univ.filter fun f : (openGraph ends ω).ConnectedComponent → Fin q =>
        f cx = a ∧ f cy = a) =
        (Finset.univ.filter fun f : (openGraph ends ω).ConnectedComponent → Fin q => f cx = a) := by
      ext f; simp [hc_eq]
    rw [hfilt]
    have hcnt := card_fun_fix_one cx a
    have hcnt_r : (q : ℝ) *
        ((Finset.univ.filter fun f : (openGraph ends ω).ConnectedComponent → Fin q => f cx = a).card : ℝ) =
        (q : ℝ) ^ (@Fintype.card (openGraph ends ω).ConnectedComponent (Fintype.ofFinite _)) := by
      have hsub : Fintype.card (openGraph ends ω).ConnectedComponent =
          @Fintype.card (openGraph ends ω).ConnectedComponent (Fintype.ofFinite _) :=
        congrArg (@Fintype.card _) (Subsingleton.elim _ _)
      rw [← hsub]
      exact_mod_cast hcnt
    field_simp [hq0]
    nlinarith
  · rw [ite_eq_right hreach]
    have hc_ne : cx ≠ cy := fun h => hreach (SimpleGraph.ConnectedComponent.eq.mp h)
    have hcnt := card_fun_fix_two hc_ne a
    have hcnt_r : (q : ℝ) * (q : ℝ) *
        ((Finset.univ.filter fun f : (openGraph ends ω).ConnectedComponent → Fin q =>
          f cx = a ∧ f cy = a).card : ℝ) =
        (q : ℝ) ^ (@Fintype.card (openGraph ends ω).ConnectedComponent (Fintype.ofFinite _)) := by
      have hsub : Fintype.card (openGraph ends ω).ConnectedComponent =
          @Fintype.card (openGraph ends ω).ConnectedComponent (Fintype.ofFinite _) :=
        congrArg (@Fintype.card _) (Subsingleton.elim _ _)
      rw [← hsub]
      exact_mod_cast hcnt
    field_simp [hq0]
    nlinarith

/-- The torus FK two-point connection probability `ϕ_{Torus, p, q}(x ↔ y)`. -/
noncomputable def torusFKConnProb (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : TorusVertex D m) : ℝ :=
  by
    classical
    exact (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).expect
      (fun ω => if (openGraph (torusEdgeEnds D m) ω).Reachable x y then 1 else 0)

/-- **Torus Edwards–Sokal Two-Point Identity**:
    For every colour `a : Fin q` and every `x, y : TorusVertex D m`:
    `𝔼_Potts[1_{σ x = a} · 1_{σ y = a}] = 1 / q² + ((q - 1) / q²) · ϕ_TorusFK(x ↔ y)`. -/
theorem torus_potts_two_point_eq_fk_conn (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (a : Fin q) (x y : TorusVertex D m) :
    (torusPottsDist D m q hq hp1).expect (fun σ => pottsOneHot q (σ x) a * pottsOneHot q (σ y) a) =
    1 / (q : ℝ) ^ 2 + (((q : ℝ) - 1) / (q : ℝ) ^ 2) * torusFKConnProb D m q hq hp0 hp1 x y := by
  classical
  rw [← torusES_potts_marginal D m q hq hp0 hp1]
  unfold FinDist.expect torusESDist torusFKConnProb fkDist
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hZ_ne : (∑ σ : TorusVertex D m → Fin q, ∑ ω : TorusEdge D m → Bool,
      esWeight (torusEdgeEnds D m) p σ ω) ≠ 0 := (torusES_Z_pos D m q hq hp0 hp1).ne'
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  simp_rw [es_two_point_sum_per_omega hq (torusEdgeEnds D m) p a x y]
  rw [torusES_Z_eq_fkZ D m q p]
  have hfkZ_ne : (∑ ω : TorusEdge D m → Bool, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω) ≠ 0 := by
    rw [← torusES_Z_eq_fkZ]; exact hZ_ne
  have hsplit :
      (∑ ω : TorusEdge D m → Bool,
        fkWeight (torusEdgeEnds D m) p (q : ℝ) ω *
          (1 / (q : ℝ) ^ 2 + (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
            if (openGraph (torusEdgeEnds D m) ω).Reachable x y then 1 else 0)) =
      (1 / (q : ℝ) ^ 2) * (∑ ω, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω) +
      (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
        (∑ ω, fkWeight (torusEdgeEnds D m) p (q : ℝ) ω *
          if (openGraph (torusEdgeEnds D m) ω).Reachable x y then 1 else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro ω _ <;> ring
  rw [hsplit, add_div, mul_div_cancel_right₀ _ hfkZ_ne, mul_div_assoc, Finset.sum_div,
    div_mul_eq_mul_div]
  apply congrArg (fun t => 1 / (q : ℝ) ^ 2 + (((q : ℝ) - 1) * t) / (q : ℝ) ^ 2)
  unfold FinDist.expect
  dsimp only
  apply Finset.sum_congr rfl; intro ω _
  rw [mul_div_right_comm]

end TwoPointIdentity

/-! ## Section 3: Concrete Torus FK Infrared Bound (`fss76_infrared_var_bound_torus` → FK) -/

section TorusFKInfrared

/-- Scalar discrete negative Laplacian `(-Δ f)(x) = ∑_j (2 f(x) - f(x + e_j) - f(x - e_j))`
    on `TorusVertex D m`. -/
def torusFKNegLaplacian (D m : ℕ) (f : TorusVertex D m → ℝ) (x : TorusVertex D m) : ℝ :=
  ∑ j : Fin D, (2 * f x - f (torusNext j x) - f (torusPrev j x))

lemma sum_torusFKNegLaplacian_eq_zero (D m : ℕ) (f : TorusVertex D m → ℝ) :
    ∑ x : TorusVertex D m, torusFKNegLaplacian D m f x = 0 := by
  have h := sum_torusNegLaplacian_eq_zero D m 1 (fun x _ => f x) 0
  simpa [torusFKNegLaplacian, torusNegLaplacian] using h

/-- **Concrete Torus FK Infrared Bound (FSS76 → Edwards–Sokal → FK)**:
    For every `D, m ≥ 1`, integer cluster weight `q ≥ 1`, `0 < p < 1`, and scalar test function
    `f : TorusVertex D m → ℝ`:
    `((q - 1) / q²) * ∑ x, ∑ y, (-Δ f)(x) * (-Δ f)(y) * ϕ_TorusFK(x ↔ y)`
    `  ≤ (∑ j, ∑ x, (f x - f (x + e_j))²) / (-Real.log (1 - p))`. -/
theorem torus_fk_infrared_bound (D m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : TorusVertex D m → ℝ) :
    (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
      ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
          torusFKConnProb D m q hq hp0 hp1 x y ≤
    (∑ j : Fin D, ∑ x : TorusVertex D m, (f x - f (torusNext j x)) ^ 2) / (-Real.log (1 - p)) := by
  let a₀ : Fin q := ⟨0, by omega⟩
  let h : TorusVertex D m → Fin q → ℝ := fun x a => if a = a₀ then f x else 0
  have hβ : 0 < -Real.log (1 - p) := by
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
    have h1mp_lt1 : 1 - p < 1 := by linarith
    exact neg_pos.mpr (Real.log_neg h1mp_pos h1mp_lt1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfss := fss76_infrared_var_bound_torus (S := Fin q) D m q hm hβ
    (fun _ => 1) (pottsOneHot q) (fun _ => zero_le_one) (by simpa using hq_pos) h
  -- Simplify RHS of `hfss`: only `a = a₀` contributes.
  have hrhs :
      (∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin q, (h x a - h (torusNext j x) a) ^ 2) =
      ∑ j : Fin D, ∑ x : TorusVertex D m, (f x - f (torusNext j x)) ^ 2 := by
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro x _
    have hterm : ∀ a : Fin q,
        (h x a - h (torusNext j x) a) ^ 2 =
        if a = a₀ then (f x - f (torusNext j x)) ^ 2 else 0 := by
      intro a; dsimp only [h]; split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Simplify LHS of `hfss`: expand the square and substitute `torus_potts_two_point_eq_fk_conn`.
  have hlap_h : ∀ x a, torusNegLaplacian D m q h x a =
      if a = a₀ then torusFKNegLaplacian D m f x else 0 := by
    intro x a
    unfold torusNegLaplacian torusFKNegLaplacian
    dsimp only [h]
    split_ifs <;> simp
  have hinner_sum : ∀ σ : TorusVertex D m → Fin q,
      (∑ x : TorusVertex D m, ∑ a : Fin q, pottsOneHot q (σ x) a * torusNegLaplacian D m q h x a) =
      ∑ x : TorusVertex D m, pottsOneHot q (σ x) a₀ * torusFKNegLaplacian D m f x := by
    intro σ
    apply Finset.sum_congr rfl; intro x _
    simp_rw [hlap_h]
    have hterm : ∀ a : Fin q,
        pottsOneHot q (σ x) a * (if a = a₀ then torusFKNegLaplacian D m f x else 0) =
        if a = a₀ then pottsOneHot q (σ x) a₀ * torusFKNegLaplacian D m f x else 0 := by
      intro a; split_ifs with ha
      · subst ha; rfl
      · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlhs_expand :
      (torusPottsDist D m q hq hp1).expect
        (fun σ => (∑ x : TorusVertex D m, ∑ a : Fin q,
          pottsOneHot q (σ x) a * torusNegLaplacian D m q h x a) ^ 2) =
      (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
        ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
          torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
            torusFKConnProb D m q hq hp0 hp1 x y := by
    simp_rw [hinner_sum]
    have hsq : ∀ σ : TorusVertex D m → Fin q,
        (∑ x : TorusVertex D m, pottsOneHot q (σ x) a₀ * torusFKNegLaplacian D m f x) ^ 2 =
        ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
          (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y) *
            (pottsOneHot q (σ x) a₀ * pottsOneHot q (σ y) a₀) := by
      intro σ
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      ring
    simp_rw [hsq]
    unfold FinDist.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ x : TorusVertex D m, ∑ σ : TorusVertex D m → Fin q,
          ∑ y : TorusVertex D m,
            (torusPottsDist D m q hq hp1).p σ *
              (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
                (pottsOneHot q (σ x) a₀ * pottsOneHot q (σ y) a₀))) =
        ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
          (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y) *
            (torusPottsDist D m q hq hp1).expect
              (fun σ => pottsOneHot q (σ x) a₀ * pottsOneHot q (σ y) a₀) := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      unfold FinDist.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _
      ring
    rw [hswap2]
    simp_rw [torus_potts_two_point_eq_fk_conn D m q hq hp0 hp1 a₀]
    have hconst_zero :
        ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
          (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y) * (1 / (q : ℝ) ^ 2) = 0 := by
      have hfac :
          (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
            (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y) * (1 / (q : ℝ) ^ 2)) =
          (1 / (q : ℝ) ^ 2) *
            (∑ x : TorusVertex D m, torusFKNegLaplacian D m f x) *
            (∑ y : TorusVertex D m, torusFKNegLaplacian D m f y) := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        ring
      rw [hfac, sum_torusFKNegLaplacian_eq_zero]; ring
    calc ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
            torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
              (1 / (q : ℝ) ^ 2 + (((q : ℝ) - 1) / (q : ℝ) ^ 2) * torusFKConnProb D m q hq hp0 hp1 x y)
        = (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
            (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y) * (1 / (q : ℝ) ^ 2)) +
          (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
            ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
              torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
                torusFKConnProb D m q hq hp0 hp1 x y := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          ring
      _ = (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
            ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
              torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
                torusFKConnProb D m q hq hp0 hp1 x y := by
          rw [hconst_zero, zero_add]
      _ = ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
            (((q : ℝ) - 1) / (q : ℝ) ^ 2) *
              (torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
                torusFKConnProb D m q hq hp0 hp1 x y) := by
          simp_rw [Finset.mul_sum]
  change (torusPottsDist D m q hq hp1).expect _ ≤ _ at hfss
  rw [hlhs_expand, hrhs] at hfss
  exact hfss

/-- **Divided Torus FK Infrared Bound (`q ≥ 2`)**:
    For integer `q ≥ 2`, dividing by `(q - 1) / q² > 0` yields the clean upper bound on the
    FK connection quadratic form. -/
theorem torus_fk_infrared_bound_div (D m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : TorusVertex D m → ℝ) :
    ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
      torusFKNegLaplacian D m f x * torusFKNegLaplacian D m f y *
        torusFKConnProb D m q (by omega) hp0 hp1 x y ≤
    ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
      ((∑ j : Fin D, ∑ x : TorusVertex D m, (f x - f (torusNext j x)) ^ 2) / (-Real.log (1 - p))) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hbound := torus_fk_infrared_bound D m q hm (by omega) hp0 hp1 f
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((q : ℝ) - 1))
  have hcancel : ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) * (((q : ℝ) - 1) / (q : ℝ) ^ 2) = 1 := by
    field_simp [(by linarith : (q : ℝ) - 1 ≠ 0), (by linarith : (q : ℝ) ≠ 0)]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

end TorusFKInfrared

end SlabPercolation
