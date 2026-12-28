/-
  SlabPercolation/FiniteFKG.lean
  =============================================================================
  Zero-axiom, complete finite Boolean-lattice correlation inequalities and
  Random-Cluster (FK) monotonicity used throughout Sections 2, 8, and 10:
    1. Ahlswede–Daykin Four Functions Theorem (`ahlswede_daykin`) on `{0,1}^E`
    2. Holley's Theorem (`holley_theorem`): Holley condition ⇒ stochastic domination
    3. FKG Lattice Inequality (`fkg_inequality`): FKG lattice condition ⇒ positive association
    4. Component-count single-edge merge identity & supermodularity
       (`compCount_openEdge`, `compCount_supermodular`)
    5. Random-Cluster (FK) measure `fkDist`:
       - FKG lattice condition & positive association (`fk_fkg_inequality`)
       - Stochastic monotonicity in `p` (`fk_monotone_in_p`)
       - Exact single-edge conditional probability in `{r_p, p} ⊆ [r_p, p]`
         (`fk_single_edge_cond_prob`, `fk_single_edge_bounds`)
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import SlabPercolation.FiniteFK
import SlabPercolation.Section8_Sprinkling

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Ahlswede–Daykin, Holley's Theorem, and FKG on `{0, 1}^E` -/

section BooleanLattice

/-- An observable `f : (E → Bool) → ℝ` is increasing under the pointwise order. -/
def IsIncreasing {E : Type*} (f : (E → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : E → Bool, ω₁ ≤ ω₂ → f ω₁ ≤ f ω₂

/-- Stochastic domination `μ ≽ ν` on `E → Bool`: `ν.expect f ≤ μ.expect f`
    for every increasing observable `f`. -/
def StochDom {E : Type*} [Fintype E] [DecidableEq E] (μ ν : FinDist (E → Bool)) : Prop :=
  ∀ f : (E → Bool) → ℝ, IsIncreasing f → ν.expect f ≤ μ.expect f

/-- Holley's lattice condition for `μ` dominating `ν` on `E → Bool`. -/
def HolleyCond {E : Type*} [Fintype E] [DecidableEq E] (μ ν : FinDist (E → Bool)) : Prop :=
  ∀ ω₁ ω₂ : E → Bool, μ.p ω₁ * ν.p ω₂ ≤ μ.p (ω₁ ⊔ ω₂) * ν.p (ω₁ ⊓ ω₂)

/-- FKG lattice condition (log-supermodularity) for `μ` on `E → Bool`. -/
def FKGLatticeCond {E : Type*} [Fintype E] [DecidableEq E] (μ : FinDist (E → Bool)) : Prop :=
  HolleyCond μ μ

/-- 1-bit Ahlswede–Daykin inequality on `Bool`. -/
private lemma ahlswede_daykin_bool (α β γ δ : Bool → ℝ)
    (hα : ∀ b, 0 ≤ α b) (hβ : ∀ b, 0 ≤ β b) (hγ : ∀ b, 0 ≤ γ b) (hδ : ∀ b, 0 ≤ δ b)
    (h : ∀ a b : Bool, α a * β b ≤ γ (a ⊔ b) * δ (a ⊓ b)) :
    (∑ a : Bool, α a) * (∑ b : Bool, β b) ≤ (∑ c : Bool, γ c) * (∑ d : Bool, δ d) := by
  simp only [Fintype.sum_bool]
  have h00 : α false * β false ≤ γ false * δ false := h false false
  have h01 : α false * β true ≤ γ true * δ false := h false true
  have h10 : α true * β false ≤ γ true * δ false := h true false
  have h11 : α true * β true ≤ γ true * δ true := h true true
  have hγ0 := hγ false; have hγ1 := hγ true
  have hδ0 := hδ false; have hδ1 := hδ true
  have hα0 := hα false; have hα1 := hα true
  have hβ0 := hβ false; have hβ1 := hβ true
  by_cases hmid : γ true * δ false = 0
  · have h01' : α false * β true = 0 := le_antisymm (h01.trans_eq hmid) (mul_nonneg hα0 hβ1)
    have h10' : α true * β false = 0 := le_antisymm (h10.trans_eq hmid) (mul_nonneg hα1 hβ0)
    nlinarith [mul_nonneg hγ0 hδ1]
  · have hmid_pos : 0 < γ true * δ false :=
      lt_of_le_of_ne (mul_nonneg hγ1 hδ0) (Ne.symm hmid)
    have hprod_nonneg : 0 ≤ (γ true * δ false - α false * β true) *
        (γ true * δ false - α true * β false) :=
      mul_nonneg (by linarith) (by linarith)
    have hprod_le : (α false * β true) * (α true * β false) ≤
        (γ false * δ false) * (γ true * δ true) := by
      have heq : (α false * β true) * (α true * β false) =
          (α false * β false) * (α true * β true) := by ring
      rw [heq]
      exact mul_le_mul h00 h11 (mul_nonneg hα1 hβ1) (mul_nonneg hγ0 hδ0)
    have hcross : (γ true * δ false) * (α false * β true + α true * β false) ≤
        (γ true * δ false) * (γ true * δ false + γ false * δ true) := by
      nlinarith
    have hsum_mid : α false * β true + α true * β false ≤
        γ true * δ false + γ false * δ true :=
      le_of_mul_le_mul_left hcross hmid_pos
    nlinarith

/-- Explicit splitting equivalence `(Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool)`. -/
private def finBoolConsEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by
    rcases p with ⟨b, τ⟩
    apply Prod.ext
    · simp
    · funext i; simp [Fin.tail]
  right_inv ω := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]

/-- Ahlswede–Daykin Four Functions Theorem on `Fin n → Bool`, proved by induction on `n`. -/
private theorem ahlswede_daykin_fin : ∀ (n : ℕ) (α β γ δ : (Fin n → Bool) → ℝ),
    (∀ ω, 0 ≤ α ω) → (∀ ω, 0 ≤ β ω) → (∀ ω, 0 ≤ γ ω) → (∀ ω, 0 ≤ δ ω) →
    (∀ ω₁ ω₂, α ω₁ * β ω₂ ≤ γ (ω₁ ⊔ ω₂) * δ (ω₁ ⊓ ω₂)) →
    (∑ ω, α ω) * (∑ ω, β ω) ≤ (∑ ω, γ ω) * (∑ ω, δ ω)
  | 0, α, β, γ, δ, _, _, _, _, h => by
      have h0 := h (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      have huniv : ∀ f : (Fin 0 → Bool) → ℝ,
          (∑ ω : Fin 0 → Bool, f ω) = f (fun i => Fin.elim0 i) := by
        intro f
        rw [Fintype.sum_eq_single (fun i => Fin.elim0 i)]
        intro x hx
        exfalso; apply hx; funext i; exact Fin.elim0 i
      rw [huniv α, huniv β, huniv γ, huniv δ]
      have hsup : ((fun i => Fin.elim0 i) ⊔ (fun i => Fin.elim0 i) : Fin 0 → Bool) =
          (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      have hinf : ((fun i => Fin.elim0 i) ⊓ (fun i => Fin.elim0 i) : Fin 0 → Bool) =
          (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      simpa [hsup, hinf] using h0
  | n + 1, α, β, γ, δ, hα, hβ, hγ, hδ, h => by
      let α' : (Fin n → Bool) → ℝ := fun τ => ∑ b : Bool, α (Fin.cons b τ)
      let β' : (Fin n → Bool) → ℝ := fun τ => ∑ b : Bool, β (Fin.cons b τ)
      let γ' : (Fin n → Bool) → ℝ := fun τ => ∑ b : Bool, γ (Fin.cons b τ)
      let δ' : (Fin n → Bool) → ℝ := fun τ => ∑ b : Bool, δ (Fin.cons b τ)
      have hsum_split : ∀ f : (Fin (n + 1) → Bool) → ℝ,
          (∑ ω : Fin (n + 1) → Bool, f ω) = ∑ τ : Fin n → Bool, ∑ b : Bool, f (Fin.cons b τ) := by
        intro f
        rw [← Fintype.sum_equiv (finBoolConsEquiv n) (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)]
        rw [Fintype.sum_prod_type_right]
      rw [hsum_split α, hsum_split β, hsum_split γ, hsum_split δ]
      apply ahlswede_daykin_fin n α' β' γ' δ'
      · intro τ; exact Finset.sum_nonneg (fun b _ => hα _)
      · intro τ; exact Finset.sum_nonneg (fun b _ => hβ _)
      · intro τ; exact Finset.sum_nonneg (fun b _ => hγ _)
      · intro τ; exact Finset.sum_nonneg (fun b _ => hδ _)
      · intro τ₁ τ₂
        apply ahlswede_daykin_bool
          (fun a => α (Fin.cons a τ₁)) (fun b => β (Fin.cons b τ₂))
          (fun c => γ (Fin.cons c (τ₁ ⊔ τ₂))) (fun d => δ (Fin.cons d (τ₁ ⊓ τ₂)))
        · intro a; exact hα _
        · intro b; exact hβ _
        · intro c; exact hγ _
        · intro d; exact hδ _
        · intro a b
          have hsup : (Fin.cons a τ₁ : Fin (n + 1) → Bool) ⊔ Fin.cons b τ₂ =
              Fin.cons (a ⊔ b) (τ₁ ⊔ τ₂) := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          have hinf : (Fin.cons a τ₁ : Fin (n + 1) → Bool) ⊓ Fin.cons b τ₂ =
              Fin.cons (a ⊓ b) (τ₁ ⊓ τ₂) := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp
          have hstep := h (Fin.cons a τ₁) (Fin.cons b τ₂)
          rw [hsup, hinf] at hstep
          exact hstep

/-- **Ahlswede–Daykin Four Functions Theorem** on any finite Boolean lattice `E → Bool`. -/
theorem ahlswede_daykin {E : Type*} [Fintype E] [DecidableEq E] (α β γ δ : (E → Bool) → ℝ)
    (hα : ∀ ω, 0 ≤ α ω) (hβ : ∀ ω, 0 ≤ β ω) (hγ : ∀ ω, 0 ≤ γ ω) (hδ : ∀ ω, 0 ≤ δ ω)
    (h : ∀ ω₁ ω₂, α ω₁ * β ω₂ ≤ γ (ω₁ ⊔ ω₂) * δ (ω₁ ⊓ ω₂)) :
    (∑ ω, α ω) * (∑ ω, β ω) ≤ (∑ ω, γ ω) * (∑ ω, δ ω) := by
  let e : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let φ : (Fin (Fintype.card E) → Bool) ≃ (E → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hsum : ∀ f : (E → Bool) → ℝ, (∑ ω : E → Bool, f ω) = ∑ τ, f (φ τ) := fun f =>
    (Fintype.sum_equiv φ (fun τ => f (φ τ)) f (fun _ => rfl)).symm
  rw [hsum α, hsum β, hsum γ, hsum δ]
  apply ahlswede_daykin_fin (Fintype.card E)
    (fun τ => α (φ τ)) (fun τ => β (φ τ)) (fun τ => γ (φ τ)) (fun τ => δ (φ τ))
  · intro τ; exact hα (φ τ)
  · intro τ; exact hβ (φ τ)
  · intro τ; exact hγ (φ τ)
  · intro τ; exact hδ (φ τ)
  · intro τ₁ τ₂
    have hsup : φ (τ₁ ⊔ τ₂) = φ τ₁ ⊔ φ τ₂ := by funext x; rfl
    have hinf : φ (τ₁ ⊓ τ₂) = φ τ₁ ⊓ φ τ₂ := by funext x; rfl
    rw [hsup, hinf]
    exact h (φ τ₁) (φ τ₂)

/-- **Holley's Theorem**: If `μ` and `ν` satisfy `HolleyCond μ ν` on `E → Bool`,
    then `μ` stochastically dominates `ν`. -/
theorem holley_theorem {E : Type*} [Fintype E] [DecidableEq E]
    (μ ν : FinDist (E → Bool)) (hH : HolleyCond μ ν) : StochDom μ ν := by
  intro f hf
  let c : ℝ := ∑ ω : E → Bool, |f ω|
  let f' : (E → Bool) → ℝ := fun ω => f ω + c
  have hf'_nonneg : ∀ ω, 0 ≤ f' ω := by
    intro ω
    have hle : |f ω| ≤ c :=
      Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) (Finset.mem_univ ω)
    have habs : -|f ω| ≤ f ω := neg_abs_le (f ω)
    dsimp [f']; linarith
  have hf'_inc : IsIncreasing f' := fun ω₁ ω₂ hle => by
    dsimp [f']; linarith [hf ω₁ ω₂ hle]
  have had := ahlswede_daykin
    (fun ω => μ.p ω)
    (fun ω => f' ω * ν.p ω)
    (fun ω => f' ω * μ.p ω)
    (fun ω => ν.p ω)
    μ.nonneg
    (fun ω => mul_nonneg (hf'_nonneg ω) (ν.nonneg ω))
    (fun ω => mul_nonneg (hf'_nonneg ω) (μ.nonneg ω))
    ν.nonneg
    (fun ω₁ ω₂ => by
      have h1 : f' ω₂ ≤ f' (ω₁ ⊔ ω₂) := hf'_inc ω₂ (ω₁ ⊔ ω₂) le_sup_right
      have h2 : μ.p ω₁ * ν.p ω₂ ≤ μ.p (ω₁ ⊔ ω₂) * ν.p (ω₁ ⊓ ω₂) := hH ω₁ ω₂
      calc
        μ.p ω₁ * (f' ω₂ * ν.p ω₂)
          = f' ω₂ * (μ.p ω₁ * ν.p ω₂) := by ring
        _ ≤ f' (ω₁ ⊔ ω₂) * (μ.p (ω₁ ⊔ ω₂) * ν.p (ω₁ ⊓ ω₂)) :=
            mul_le_mul h1 h2 (mul_nonneg (μ.nonneg _) (ν.nonneg _)) (hf'_nonneg _)
        _ = (f' (ω₁ ⊔ ω₂) * μ.p (ω₁ ⊔ ω₂)) * ν.p (ω₁ ⊓ ω₂) := by ring)
  rw [μ.sum_eq_one, ν.sum_eq_one, one_mul, mul_one] at had
  have hshift : ∀ (ρ : FinDist (E → Bool)),
      (∑ ω, f' ω * ρ.p ω) = ρ.expect f + c := by
    intro ρ
    unfold FinDist.expect
    dsimp [f']
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ρ.sum_eq_one, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro ω _; ring
  rw [hshift ν, hshift μ] at had
  linarith

/-- **FKG Lattice Inequality**: If `μ` satisfies the FKG lattice condition on `E → Bool`,
    then any two increasing observables `f, g` are positively correlated. -/
theorem fkg_inequality {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (hFKG : FKGLatticeCond μ)
    (f g : (E → Bool) → ℝ) (hf : IsIncreasing f) (hg : IsIncreasing g) :
    μ.expect f * μ.expect g ≤ μ.expect (fun ω => f ω * g ω) := by
  let c : ℝ := (∑ ω : E → Bool, |g ω|) + 1
  let g' : (E → Bool) → ℝ := fun ω => g ω + c
  have hg'_pos : ∀ ω, 0 < g' ω := by
    intro ω
    have hle : |g ω| ≤ ∑ x : E → Bool, |g x| :=
      Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _) (Finset.mem_univ ω)
    have habs : -|g ω| ≤ g ω := neg_abs_le (g ω)
    dsimp [g', c]; linarith
  have hg'_inc : IsIncreasing g' := fun ω₁ ω₂ hle => by
    dsimp [g']; linarith [hg ω₁ ω₂ hle]
  let Z : ℝ := μ.expect g'
  have hZpos : 0 < Z := by
    unfold Z FinDist.expect
    have hex : ∃ ω₀ : E → Bool, 0 < μ.p ω₀ := by
      by_contra hall; push_neg at hall
      have hz : ∑ ω : E → Bool, μ.p ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (hall ω) (μ.nonneg ω))
      linarith [μ.sum_eq_one]
    rcases hex with ⟨ω₀, hω₀⟩
    have hle := Finset.single_le_sum (f := fun ω => μ.p ω * g' ω)
      (fun ω _ => mul_nonneg (μ.nonneg ω) (hg'_pos ω).le) (Finset.mem_univ ω₀)
    exact lt_of_lt_of_le (mul_pos hω₀ (hg'_pos ω₀)) hle
  let μg : FinDist (E → Bool) := {
    p := fun ω => μ.p ω * g' ω / Z
    nonneg := fun ω => div_nonneg (mul_nonneg (μ.nonneg ω) (hg'_pos ω).le) hZpos.le
    sum_eq_one := by rw [← Finset.sum_div]; exact div_self hZpos.ne'
  }
  have hH : HolleyCond μg μ := by
    intro ω₁ ω₂
    dsimp [μg]
    have h1 : g' ω₁ ≤ g' (ω₁ ⊔ ω₂) := hg'_inc ω₁ (ω₁ ⊔ ω₂) le_sup_left
    have h2 : μ.p ω₁ * μ.p ω₂ ≤ μ.p (ω₁ ⊔ ω₂) * μ.p (ω₁ ⊓ ω₂) := hFKG ω₁ ω₂
    have hnum : (μ.p ω₁ * g' ω₁) * μ.p ω₂ ≤ (μ.p (ω₁ ⊔ ω₂) * g' (ω₁ ⊔ ω₂)) * μ.p (ω₁ ⊓ ω₂) := by
      calc
        (μ.p ω₁ * g' ω₁) * μ.p ω₂ = g' ω₁ * (μ.p ω₁ * μ.p ω₂) := by ring
        _ ≤ g' (ω₁ ⊔ ω₂) * (μ.p (ω₁ ⊔ ω₂) * μ.p (ω₁ ⊓ ω₂)) :=
            mul_le_mul h1 h2 (mul_nonneg (μ.nonneg _) (μ.nonneg _)) (hg'_pos _).le
        _ = (μ.p (ω₁ ⊔ ω₂) * g' (ω₁ ⊔ ω₂)) * μ.p (ω₁ ⊓ ω₂) := by ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum hZpos.le
  have hdom := holley_theorem μg μ hH f hf
  have hμg_exp : μg.expect f = μ.expect (fun ω => f ω * g' ω) / Z := by
    unfold FinDist.expect
    dsimp [μg]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _; ring
  rw [hμg_exp, le_div_iff₀ hZpos] at hdom
  have hZ_eq : Z = μ.expect g + c := by
    unfold Z FinDist.expect
    dsimp [g']
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have hfg_eq : μ.expect (fun ω => f ω * g' ω) =
      μ.expect (fun ω => f ω * g ω) + c * μ.expect f := by
    unfold FinDist.expect
    dsimp [g']
    have hpt : ∀ ω, μ.p ω * (f ω * (g ω + c)) = μ.p ω * (f ω * g ω) + c * (μ.p ω * f ω) := by
      intro ω; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hZ_eq, hfg_eq] at hdom
  linarith

end BooleanLattice

/-! ### Part 2: Component-Count Supermodularity & Finite Random-Cluster Measure -/

section FiniteRandomCluster

open Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

set_option linter.unusedSectionVars false

/-- Connected components of a finite simple graph form a finite type. -/
private lemma finite_connectedComponent (G : SimpleGraph V) : Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk (fun C =>
    Quot.inductionOn C (fun v => ⟨v, rfl⟩))

/-- Number of connected components of `openGraph ends ω`. -/
noncomputable def compCount (ends : E → V × V) (ω : E → Bool) : ℕ :=
  letI : Finite (openGraph ends ω).ConnectedComponent := finite_connectedComponent _
  letI : Fintype (openGraph ends ω).ConnectedComponent := Fintype.ofFinite _
  Fintype.card (openGraph ends ω).ConnectedComponent

/-- Updating a single edge `e` to open (`true`) in `ω`. -/
def openEdge (ω : E → Bool) (e : E) : E → Bool :=
  Function.update ω e true

/-- Updating a single edge `e` to closed (`false`) in `ω`. -/
def closeEdge (ω : E → Bool) (e : E) : E → Bool :=
  Function.update ω e false

/-- Reachability in `openGraph` is monotone in `ω`. -/
lemma openGraph_reachable_mono (ends : E → V × V) {ω₁ ω₂ : E → Bool} (hle : ω₁ ≤ ω₂)
    {u v : V} (h : (openGraph ends ω₁).Reachable u v) :
    (openGraph ends ω₂).Reachable u v := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    apply SimpleGraph.Adj.reachable
    refine ⟨hadj.1, ?_⟩
    rcases hadj.2 with ⟨e, hω, hend⟩
    have hω₂ : ω₂ e = true := by
      have hle_e := hle e
      rw [hω] at hle_e
      cases h2 : ω₂ e
      · rw [h2] at hle_e; exact hle_e rfl
      · rfl
    exact ⟨e, hω₂, hend⟩

/-- Reachability in `openGraph ends (openEdge ω e)` characterized in terms of `openGraph ends ω`. -/
lemma openGraph_openEdge_reachable_iff (ends : E → V × V) (ω : E → Bool) (e : E) (x y : V) :
    (openGraph ends (openEdge ω e)).Reachable x y ↔
      (openGraph ends ω).Reachable x y ∨
      ((openGraph ends ω).Reachable x (ends e).1 ∧ (openGraph ends ω).Reachable (ends e).2 y) ∨
      ((openGraph ends ω).Reachable x (ends e).2 ∧ (openGraph ends ω).Reachable (ends e).1 y) := by
  have hmono : ω ≤ openEdge ω e := by
    intro e'
    by_cases h : e' = e
    · subst h; simp [openEdge]
    · simp [openEdge, h]
  constructor
  · intro hreach
    rcases hreach with ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hadj _ ih =>
      have hstep : (openGraph ends ω).Reachable a b ∨
          (a = (ends e).1 ∧ b = (ends e).2) ∨ (a = (ends e).2 ∧ b = (ends e).1) := by
        rcases hadj.2 with ⟨e', hω', hend'⟩
        by_cases he : e' = e
        · subst he
          rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
          · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
        · left
          apply SimpleGraph.Adj.reachable
          simp only [openEdge, Function.update_of_ne he] at hω'
          exact ⟨hadj.1, e', hω', hend'⟩
      rcases hstep with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hb1, h2c⟩ | ⟨hb2, h1c⟩
        · exact Or.inl (hab.trans hbc)
        · exact Or.inr (Or.inl ⟨hab.trans hb1, h2c⟩)
        · exact Or.inr (Or.inr ⟨hab.trans hb2, h1c⟩)
      · rcases ih with hbc | ⟨hb1, h2c⟩ | ⟨hb2, h1c⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hbc⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2c⟩)
        · exact Or.inl h1c
      · rcases ih with hbc | ⟨hb1, h2c⟩ | ⟨hb2, h1c⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, hbc⟩)
        · exact Or.inl h2c
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1c⟩)
  · intro h
    have h12 : (openGraph ends (openEdge ω e)).Reachable (ends e).1 (ends e).2 := by
      by_cases heq : (ends e).1 = (ends e).2
      · rw [heq]
      · apply SimpleGraph.Adj.reachable
        exact ⟨heq, e, by simp [openEdge], Or.inl ⟨rfl, rfl⟩⟩
    rcases h with hxy | ⟨hx1, h2y⟩ | ⟨hx2, h1y⟩
    · exact openGraph_reachable_mono ends hmono hxy
    · exact (openGraph_reachable_mono ends hmono hx1).trans
        (h12.trans (openGraph_reachable_mono ends hmono h2y))
    · exact (openGraph_reachable_mono ends hmono hx2).trans
        (h12.symm.trans (openGraph_reachable_mono ends hmono h1y))

/-- **Exact Single-Edge Component Merge Identity**:
    Opening edge `e = (u, v)` in `ω` leaves `compCount` unchanged if `u` and `v` are already
    connected in `openGraph ends ω`, and decreases `compCount` by exactly `1` otherwise. -/
theorem compCount_openEdge (ends : E → V × V) (ω : E → Bool) (e : E) :
    compCount ends ω =
      compCount ends (openEdge ω e) +
        if (openGraph ends ω).Reachable (ends e).1 (ends e).2 then 0 else 1 := by
  classical
  let G := openGraph ends ω
  let G' := openGraph ends (openEdge ω e)
  have hmono : ω ≤ openEdge ω e := by
    intro e'
    by_cases h : e' = e
    · subst h; simp [openEdge]
    · simp [openEdge, h]
  let φ : G.ConnectedComponent → G'.ConnectedComponent :=
    fun C => Quot.liftOn C (fun v => G'.connectedComponentMk v)
      (fun u v h => SimpleGraph.ConnectedComponent.eq.mpr (openGraph_reachable_mono ends hmono h))
  have hφ_surj : Function.Surjective φ := by
    intro C'
    induction C' using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨G.connectedComponentMk v, rfl⟩
  let C₁ : G.ConnectedComponent := G.connectedComponentMk (ends e).1
  let C₂ : G.ConnectedComponent := G.connectedComponentMk (ends e).2
  letI : Finite G.ConnectedComponent := finite_connectedComponent G
  letI : Finite G'.ConnectedComponent := finite_connectedComponent G'
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  by_cases hreach : G.Reachable (ends e).1 (ends e).2
  · have hite : (if (openGraph ends ω).Reachable (ends e).1 (ends e).2 then 0 else 1) = 0 :=
      if_pos hreach
    rw [hite, add_zero]
    have hφ_inj : Function.Injective φ := by
      intro A B hAB
      induction A using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction B using SimpleGraph.ConnectedComponent.ind with
        | h y =>
          have hxy' : G'.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hAB
          rw [SimpleGraph.ConnectedComponent.eq]
          rcases (openGraph_openEdge_reachable_iff ends ω e x y).mp hxy' with
            hxy | ⟨hx1, h2y⟩ | ⟨hx2, h1y⟩
          · exact hxy
          · exact hx1.trans (hreach.trans h2y)
          · exact hx2.trans (hreach.symm.trans h1y)
    unfold compCount
    convert Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩
  · have hite : (if (openGraph ends ω).Reachable (ends e).1 (ends e).2 then 0 else 1) = 1 :=
      if_neg hreach
    rw [hite]
    have hC12 : C₁ ≠ C₂ := fun heq => hreach (SimpleGraph.ConnectedComponent.eq.mp heq)
    have hφ_C12 : φ C₁ = φ C₂ := by
      apply SimpleGraph.ConnectedComponent.eq.mpr
      exact (openGraph_openEdge_reachable_iff ends ω e _ _).mpr
        (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩))
    let ψ : {C : G.ConnectedComponent // C ≠ C₂} → G'.ConnectedComponent := fun x => φ x.1
    have hψ_inj : Function.Injective ψ := by
      intro ⟨A, hA⟩ ⟨B, hB⟩ hAB
      apply Subtype.ext
      induction A using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction B using SimpleGraph.ConnectedComponent.ind with
        | h y =>
          have hxy' : G'.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hAB
          rcases (openGraph_openEdge_reachable_iff ends ω e x y).mp hxy' with
            hxy | ⟨hx1, h2y⟩ | ⟨hx2, h1y⟩
          · exact SimpleGraph.ConnectedComponent.eq.mpr hxy
          · exfalso; apply hB
            exact SimpleGraph.ConnectedComponent.eq.mpr h2y.symm
          · exfalso; apply hA
            exact SimpleGraph.ConnectedComponent.eq.mpr hx2
    have hψ_surj : Function.Surjective ψ := by
      intro C'
      rcases hφ_surj C' with ⟨C, rfl⟩
      by_cases hC : C = C₂
      · subst hC; exact ⟨⟨C₁, hC12⟩, hφ_C12⟩
      · exact ⟨⟨C, hC⟩, rfl⟩
    have hcard_sub : Fintype.card {C : G.ConnectedComponent // C ≠ C₂} =
        Fintype.card G'.ConnectedComponent :=
      Fintype.card_of_bijective ⟨hψ_inj, hψ_surj⟩
    have hcard_compl : Fintype.card {C : G.ConnectedComponent // C ≠ C₂} + 1 =
        Fintype.card G.ConnectedComponent := by
      have h1 : Fintype.card {C : G.ConnectedComponent // C ≠ C₂} =
          Fintype.card G.ConnectedComponent - Fintype.card {C : G.ConnectedComponent // C = C₂} :=
        Fintype.card_subtype_compl (fun C => C = C₂)
      have h2 : Fintype.card {C : G.ConnectedComponent // C = C₂} = 1 :=
        Fintype.card_subtype_eq C₂
      have hpos : 1 ≤ Fintype.card G.ConnectedComponent :=
        Fintype.card_pos_iff.mpr ⟨C₂⟩
      omega
    have hG : compCount ends ω = Fintype.card G.ConnectedComponent := by
      unfold compCount; exact Fintype.card_congr (Equiv.refl _)
    have hG' : compCount ends (openEdge ω e) = Fintype.card G'.ConnectedComponent := by
      unfold compCount; exact Fintype.card_congr (Equiv.refl _)
    rw [hG, hG']
    omega

/-- **Single-edge diminishing returns for `compCount`**:
    if `α ≤ β`, opening `e` decreases `compCount` at least as much in `α` as in `β`. -/
lemma compCount_openEdge_diminishing (ends : E → V × V) {α β : E → Bool} (hle : α ≤ β) (e : E) :
    compCount ends α + compCount ends (openEdge β e) ≥
      compCount ends (openEdge α e) + compCount ends β := by
  classical
  have hα := compCount_openEdge ends α e
  have hβ := compCount_openEdge ends β e
  by_cases h1 : (openGraph ends α).Reachable (ends e).1 (ends e).2
  · have h2 : (openGraph ends β).Reachable (ends e).1 (ends e).2 :=
      openGraph_reachable_mono ends hle h1
    rw [if_pos h1] at hα
    rw [if_pos h2] at hβ
    omega
  · rw [if_neg h1] at hα
    by_cases h2 : (openGraph ends β).Reachable (ends e).1 (ends e).2
    · rw [if_pos h2] at hβ; omega
    · rw [if_neg h2] at hβ; omega

/-- Helper: setting all edges in a `Finset E` to `true` in `ω`. -/
def openEdges (ω : E → Bool) (S : Finset E) : E → Bool :=
  fun e => if e ∈ S then true else ω e

lemma openEdges_empty (ω : E → Bool) : openEdges ω ∅ = ω := by
  funext e; simp [openEdges]

lemma openEdges_insert (ω : E → Bool) (e : E) (S : Finset E) :
    openEdges ω (insert e S) = openEdge (openEdges ω S) e := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [openEdges, openEdge]
  · simp [openEdges, openEdge, h]

lemma openEdges_mono {α β : E → Bool} (hle : α ≤ β) (S : Finset E) :
    openEdges α S ≤ openEdges β S := by
  intro e
  by_cases h : e ∈ S
  · simp [openEdges, h]
  · simp [openEdges, h, hle e]

/-- **Supermodularity of Connected-Component Count**:
    for all `ω₁, ω₂ : E → Bool`,
    `compCount ends (ω₁ ⊔ ω₂) + compCount ends (ω₁ ⊓ ω₂) ≥ compCount ends ω₁ + compCount ends ω₂`. -/
theorem compCount_supermodular (ends : E → V × V) (ω₁ ω₂ : E → Bool) :
    compCount ends ω₁ + compCount ends ω₂ ≤
      compCount ends (ω₁ ⊔ ω₂) + compCount ends (ω₁ ⊓ ω₂) := by
  have hstep : ∀ (S : Finset E) (α β : E → Bool), α ≤ β →
      compCount ends (openEdges α S) + compCount ends β ≤
        compCount ends α + compCount ends (openEdges β S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro α β _
      simp [openEdges_empty, add_comm]
    | @insert e S' _ ih =>
      intro α β hle
      rw [openEdges_insert, openEdges_insert]
      have h1 := ih α β hle
      have h2 := compCount_openEdge_diminishing ends (openEdges_mono hle S') e
      omega
  let S : Finset E := Finset.univ.filter (fun e => ω₂ e = true)
  have hinf_le : ω₁ ⊓ ω₂ ≤ ω₁ := inf_le_left
  have hleft : openEdges (ω₁ ⊓ ω₂) S = ω₂ := by
    funext e
    dsimp [openEdges, S]
    cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2]
  have hright : openEdges ω₁ S = ω₁ ⊔ ω₂ := by
    funext e
    dsimp [openEdges, S]
    cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2]
  have hmain := hstep S (ω₁ ⊓ ω₂) ω₁ hinf_le
  rw [hleft, hright] at hmain
  omega

/-- Unnormalized Random-Cluster (FK) weight `W_{p,q}(ω) = bondWeight p ω * q^{compCount ω}`. -/
noncomputable def fkWeight (ends : E → V × V) (p q : ℝ) (ω : E → Bool) : ℝ :=
  bondWeight p ω * q ^ (compCount ends ω)

lemma fkWeight_pos (ends : E → V × V) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (ω : E → Bool) : 0 < fkWeight ends p q ω := by
  unfold fkWeight bondWeight
  apply mul_pos
  · apply Finset.prod_pos
    intro e _
    cases ω e
    · exact sub_pos.mpr hp1
    · exact hp0
  · exact pow_pos hq _

/-- Normalized finite-graph Random-Cluster (FK) distribution `ϕ_{G, p, q}`. -/
noncomputable def fkDist (ends : E → V × V) (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) : FinDist (E → Bool) where
  p := fun ω => fkWeight ends p q ω / ∑ ω' : E → Bool, fkWeight ends p q ω'
  nonneg := fun ω => div_nonneg (fkWeight_pos ends hp0 hp1 hq ω).le
    (Finset.sum_nonneg (fun ω' _ => (fkWeight_pos ends hp0 hp1 hq ω').le))
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hZ : 0 < ∑ ω' : E → Bool, fkWeight ends p q ω' := by
      have hle := Finset.single_le_sum (f := fun ω' => fkWeight ends p q ω')
        (fun ω' _ => (fkWeight_pos ends hp0 hp1 hq ω').le) (Finset.mem_univ (fun _ => false))
      exact lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq _) hle
    exact div_self hZ.ne'

/-- **Holley Condition for Random-Cluster Measures with `p₁ ≤ p₂` and `q ≥ 1`**:
    `ϕ_{G, p₂, q}` dominates `ϕ_{G, p₁, q}` in the Holley sense. -/
theorem fk_holley_cond (ends : E → V × V) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    HolleyCond
      (fkDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
      (fkDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)) := by
  intro ω₁ ω₂
  have hp₂0 : 0 < p₂ := lt_of_lt_of_le hp₁0 hp₁2
  have hp₁1 : p₁ < 1 := lt_of_le_of_lt hp₁2 hp₂1
  have hq0 : 0 < q := by linarith
  dsimp [fkDist]
  set Z₂ := ∑ ω' : E → Bool, fkWeight ends p₂ q ω'
  set Z₁ := ∑ ω' : E → Bool, fkWeight ends p₁ q ω'
  have hZ₂ : 0 < Z₂ := lt_of_lt_of_le (fkWeight_pos ends hp₂0 hp₂1 hq0 (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkWeight ends p₂ q ω')
      (fun ω' _ => (fkWeight_pos ends hp₂0 hp₂1 hq0 ω').le) (Finset.mem_univ _))
  have hZ₁ : 0 < Z₁ := lt_of_lt_of_le (fkWeight_pos ends hp₁0 hp₁1 hq0 (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkWeight ends p₁ q ω')
      (fun ω' _ => (fkWeight_pos ends hp₁0 hp₁1 hq0 ω').le) (Finset.mem_univ _))
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos hZ₂ hZ₁).le
  unfold fkWeight
  have hbond : bondWeight p₂ ω₁ * bondWeight p₁ ω₂ ≤
      bondWeight p₂ (ω₁ ⊔ ω₂) * bondWeight p₁ (ω₁ ⊓ ω₂) := by
    unfold bondWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have h0 : ∀ e : E, 0 ≤ (if ω₁ e = true then p₂ else 1 - p₂) * (if ω₂ e = true then p₁ else 1 - p₁) := by
      intro e; cases ω₁ e <;> cases ω₂ e <;> simp <;> nlinarith
    have hle : ∀ e : E, (if ω₁ e = true then p₂ else 1 - p₂) * (if ω₂ e = true then p₁ else 1 - p₁) ≤
        (if (ω₁ ⊔ ω₂) e = true then p₂ else 1 - p₂) * (if (ω₁ ⊓ ω₂) e = true then p₁ else 1 - p₁) := by
      intro e; cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> (simp [h1, h2]; try nlinarith)
    induction (Finset.univ : Finset E) using Finset.cons_induction with
    | empty => simp
    | cons e s he ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hle e) ih (Finset.prod_nonneg fun x _ => h0 x) (le_trans (h0 e) (hle e))
  have hcomp : q ^ compCount ends ω₁ * q ^ compCount ends ω₂ ≤
      q ^ compCount ends (ω₁ ⊔ ω₂) * q ^ compCount ends (ω₁ ⊓ ω₂) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hq (compCount_supermodular ends ω₁ ω₂)
  calc
    bondWeight p₂ ω₁ * q ^ compCount ends ω₁ * (bondWeight p₁ ω₂ * q ^ compCount ends ω₂)
      = (bondWeight p₂ ω₁ * bondWeight p₁ ω₂) * (q ^ compCount ends ω₁ * q ^ compCount ends ω₂) := by ring
    _ ≤ (bondWeight p₂ (ω₁ ⊔ ω₂) * bondWeight p₁ (ω₁ ⊓ ω₂)) *
        (q ^ compCount ends (ω₁ ⊔ ω₂) * q ^ compCount ends (ω₁ ⊓ ω₂)) :=
        mul_le_mul hbond hcomp (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _))
          (by
            unfold bondWeight
            exact mul_nonneg
              (Finset.prod_nonneg (fun e _ => by cases (ω₁ ⊔ ω₂) e <;> simp <;> linarith))
              (Finset.prod_nonneg (fun e _ => by cases (ω₁ ⊓ ω₂) e <;> simp <;> linarith)))
    _ = bondWeight p₂ (ω₁ ⊔ ω₂) * q ^ compCount ends (ω₁ ⊔ ω₂) *
        (bondWeight p₁ (ω₁ ⊓ ω₂) * q ^ compCount ends (ω₁ ⊓ ω₂)) := by ring

/-- **Random-Cluster FKG Inequality** (finite graphs, `p ∈ (0, 1)`, `q ≥ 1`):
    any two increasing observables are positively correlated under `ϕ_{G, p, q}`. -/
theorem fk_fkg_inequality (ends : E → V × V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f g : (E → Bool) → ℝ) (hf : IsIncreasing f) (hg : IsIncreasing g) :
    (fkDist ends p q hp0 hp1 (by linarith)).expect f *
      (fkDist ends p q hp0 hp1 (by linarith)).expect g ≤
      (fkDist ends p q hp0 hp1 (by linarith)).expect (fun ω => f ω * g ω) :=
  fkg_inequality _ (fk_holley_cond ends hp0 le_rfl hp1 hq) f g hf hg

/-- **Stochastic Monotonicity in `p`** for the finite Random-Cluster measure (`p₁ ≤ p₂`, `q ≥ 1`). -/
theorem fk_monotone_in_p (ends : E → V × V) {p₁ p₂ q : ℝ}
    (hp₁0 : 0 < p₁) (hp₁2 : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    StochDom
      (fkDist ends p₂ q (lt_of_lt_of_le hp₁0 hp₁2) hp₂1 (by linarith))
      (fkDist ends p₁ q hp₁0 (lt_of_le_of_lt hp₁2 hp₂1) (by linarith)) :=
  holley_theorem _ _ (fk_holley_cond ends hp₁0 hp₁2 hp₂1 hq)

/-- **Exact Single-Edge Conditional Probability under `ϕ_{G, p, q}`**
    (used in Section 8 sprinkling and Lemma 10.1 Holley comparison):
    given all edges outside `e` (encoded by `ω₀ = closeEdge ω e`), the conditional probability
    that edge `e` is open equals `p` if `(ends e).1` and `(ends e).2` are connected in `ω₀`,
    and equals `r_p = p / (p + q(1 - p))` otherwise. -/
theorem fk_single_edge_cond_prob (ends : E → V × V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ω : E → Bool) (e : E) :
    let ω₀ := closeEdge ω e
    let ω₁ := openEdge ω e
    fkWeight ends p q ω₁ / (fkWeight ends p q ω₁ + fkWeight ends p q ω₀) =
      if (openGraph ends ω₀).Reachable (ends e).1 (ends e).2 then p else singleEdgeLB p q := by
  classical
  intro ω₀ ω₁
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hω₁_eq : ω₁ = openEdge ω₀ e := by
    funext e'
    by_cases h : e' = e
    · subst h; simp [ω₁, ω₀, openEdge, closeEdge]
    · simp [ω₁, ω₀, openEdge, closeEdge, h]
  let B : ℝ := ∏ e' ∈ Finset.univ.erase e, if ω e' then p else 1 - p
  have hBpos : 0 < B := by
    apply Finset.prod_pos
    intro e' _
    cases ω e'
    · exact h1mp
    · exact hp0
  have hb1 : bondWeight p ω₁ = p * B := by
    unfold bondWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    simp only [ω₁, openEdge, Function.update_self, ↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro e' he'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  have hb0 : bondWeight p ω₀ = (1 - p) * B := by
    unfold bondWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    simp only [ω₀, closeEdge, Function.update_self, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro e' he'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  have hcomp := compCount_openEdge ends ω₀ e
  rw [← hω₁_eq] at hcomp
  unfold fkWeight
  rw [hb1, hb0]
  by_cases hreach : (openGraph ends ω₀).Reachable (ends e).1 (ends e).2
  · rw [if_pos hreach, add_zero] at hcomp
    rw [if_pos hreach, hcomp]
    have hqpow : 0 < q ^ compCount ends ω₁ := pow_pos hq _
    field_simp [hBpos.ne', hqpow.ne']
    ring
  · rw [if_neg hreach] at hcomp
    rw [if_neg hreach, hcomp, pow_succ]
    unfold singleEdgeLB
    have hqpow : 0 < q ^ compCount ends ω₁ := pow_pos hq _
    have hden : 0 < p + q * (1 - p) := by nlinarith
    field_simp [hBpos.ne', hqpow.ne', hden.ne']

/-- **Uniform Single-Edge Probability Bounds `[r_p, p]`** for `q ≥ 1`. -/
theorem fk_single_edge_bounds (ends : E → V × V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (ω : E → Bool) (e : E) :
    let ω₀ := closeEdge ω e
    let ω₁ := openEdge ω e
    singleEdgeLB p q ≤ fkWeight ends p q ω₁ / (fkWeight ends p q ω₁ + fkWeight ends p q ω₀) ∧
      fkWeight ends p q ω₁ / (fkWeight ends p q ω₁ + fkWeight ends p q ω₀) ≤ p := by
  classical
  intro ω₀ ω₁
  have hcond := fk_single_edge_cond_prob ends hp0 hp1 (by linarith) ω e
  dsimp only at hcond
  dsimp only [ω₀, ω₁]
  rw [hcond]
  have hle : singleEdgeLB p q ≤ p := by
    unfold singleEdgeLB
    have hden : 1 ≤ p + q * (1 - p) := by nlinarith
    have hden_pos : 0 < p + q * (1 - p) := by linarith
    rw [div_le_iff₀ hden_pos]
    nlinarith
  by_cases hreach : (openGraph ends ω₀).Reachable (ends e).1 (ends e).2
  · rw [if_pos hreach]; exact ⟨hle, le_rfl⟩
  · rw [if_neg hreach]; exact ⟨le_rfl, hle⟩


/-- Product Bernoulli distribution `Ber(p)^⊗E` on `E → Bool`. -/
noncomputable def bernoulliDist (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FinDist (E → Bool) where
  p := bondWeight p
  nonneg := fun ω => Finset.prod_nonneg (fun e _ => by cases ω e <;> simp <;> linarith)
  sum_eq_one := by
    unfold bondWeight
    have hswap := (Fintype.prod_sum (fun (_e : E) (b : Bool) => if b then p else 1 - p)).symm
    rw [hswap]
    apply Finset.prod_eq_one
    intro e _
    rw [Fintype.sum_bool]
    simp

/-- `compCount` is antitone in `ω`: adding edges cannot increase the number of components. -/
lemma compCount_antitone (ends : E → V × V) {ω₁ ω₂ : E → Bool} (hle : ω₁ ≤ ω₂) :
    compCount ends ω₂ ≤ compCount ends ω₁ := by
  have hstep : ∀ (S : Finset E) (α : E → Bool), compCount ends (openEdges α S) ≤ compCount ends α := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro α; simp [openEdges_empty]
    | @insert e S' _ ih =>
      intro α
      rw [openEdges_insert]
      have h1 := ih α
      have h2 := compCount_openEdge ends (openEdges α S') e
      omega
  let S : Finset E := Finset.univ.filter (fun e => ω₂ e = true)
  have heq : openEdges ω₁ S = ω₂ := by
    funext e
    dsimp [openEdges, S]
    have hle_e := hle e
    cases h1 : ω₁ e <;> cases h2 : ω₂ e
    · simp [h1, h2]
    · simp [h2]
    · rw [h1, h2] at hle_e; exact Bool.noConfusion (hle_e rfl)
    · simp [h2]
  rw [← heq]
  exact hstep S ω₁

/-- Opening `|S|` edges decreases `compCount` by at most `|S|`. -/
lemma compCount_openEdges_le_add_card (ends : E → V × V) (α : E → Bool) (S : Finset E) :
    compCount ends α ≤ compCount ends (openEdges α S) + S.card := by
  induction S using Finset.induction_on with
  | empty => simp [openEdges_empty]
  | @insert e S' he ih =>
    rw [openEdges_insert, Finset.card_insert_of_notMem he]
    have h1 := compCount_openEdge ends (openEdges α S') e
    by_cases hr : (openGraph ends (openEdges α S')).Reachable (ends e).1 (ends e).2
    · rw [if_pos hr] at h1; omega
    · rw [if_neg hr] at h1; omega

/-- **Upper Bernoulli Domination (`ϕ_{G,p,q} ≼ Ber(p)`)** for `q ≥ 1` (Grimmett Thm. 3.21). -/
theorem bernoulli_ub_dom_fk (ends : E → V × V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    StochDom (bernoulliDist p hp0 hp1) (fkDist ends p q hp0 hp1 (by linarith)) := by
  apply holley_theorem
  intro ω₁ ω₂
  have hq0 : 0 < q := by linarith
  dsimp [bernoulliDist, fkDist]
  set Z := ∑ ω' : E → Bool, fkWeight ends p q ω'
  have hZ : 0 < Z := lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq0 (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkWeight ends p q ω')
      (fun ω' _ => (fkWeight_pos ends hp0 hp1 hq0 ω').le) (Finset.mem_univ _))
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hZ.le
  unfold fkWeight
  have hbond_eq : bondWeight p ω₁ * bondWeight p ω₂ =
      bondWeight p (ω₁ ⊔ ω₂) * bondWeight p (ω₁ ⊓ ω₂) := by
    unfold bondWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2, mul_comm]
  have hcomp : q ^ compCount ends ω₂ ≤ q ^ compCount ends (ω₁ ⊓ ω₂) :=
    pow_le_pow_right₀ hq (compCount_antitone ends inf_le_right)
  have hbond_nonneg : 0 ≤ bondWeight p (ω₁ ⊔ ω₂) * bondWeight p (ω₁ ⊓ ω₂) := by
    unfold bondWeight
    exact mul_nonneg
      (Finset.prod_nonneg (fun e _ => by cases (ω₁ ⊔ ω₂) e <;> simp <;> linarith))
      (Finset.prod_nonneg (fun e _ => by cases (ω₁ ⊓ ω₂) e <;> simp <;> linarith))
  calc
    bondWeight p ω₁ * (bondWeight p ω₂ * q ^ compCount ends ω₂)
      = (bondWeight p ω₁ * bondWeight p ω₂) * q ^ compCount ends ω₂ := by ring
    _ = (bondWeight p (ω₁ ⊔ ω₂) * bondWeight p (ω₁ ⊓ ω₂)) * q ^ compCount ends ω₂ := by rw [hbond_eq]
    _ ≤ (bondWeight p (ω₁ ⊔ ω₂) * bondWeight p (ω₁ ⊓ ω₂)) * q ^ compCount ends (ω₁ ⊓ ω₂) :=
        mul_le_mul_of_nonneg_left hcomp hbond_nonneg
    _ = bondWeight p (ω₁ ⊔ ω₂) * (bondWeight p (ω₁ ⊓ ω₂) * q ^ compCount ends (ω₁ ⊓ ω₂)) := by ring

/-- **Lower Bernoulli Domination (`Ber(r_p) ≼ ϕ_{G,p,q}`)** for `q ≥ 1` (Grimmett Thm. 3.21),
    with `r_p = p / (p + q(1 - p))`. -/
theorem fk_dom_bernoulli_lb (ends : E → V × V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    have hden : 0 < p + q * (1 - p) := by nlinarith
    have hr0 : 0 < singleEdgeLB p q := div_pos hp0 hden
    have hr1 : singleEdgeLB p q < 1 := by
      unfold singleEdgeLB; rw [div_lt_one hden]; nlinarith
    StochDom (fkDist ends p q hp0 hp1 (by linarith)) (bernoulliDist (singleEdgeLB p q) hr0 hr1) := by
  intro hden hr0 hr1
  apply holley_theorem
  intro ω₁ ω₂
  have hq0 : 0 < q := by linarith
  dsimp [bernoulliDist, fkDist]
  set Z := ∑ ω' : E → Bool, fkWeight ends p q ω'
  have hZ : 0 < Z := lt_of_lt_of_le (fkWeight_pos ends hp0 hp1 hq0 (fun _ => false))
    (Finset.single_le_sum (f := fun ω' => fkWeight ends p q ω')
      (fun ω' _ => (fkWeight_pos ends hp0 hp1 hq0 ω').le) (Finset.mem_univ _))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hZ.le
  unfold fkWeight
  -- Let S = {e | ω₁ e = false ∧ ω₂ e = true}
  let S : Finset E := Finset.univ.filter (fun e => ω₁ e = false ∧ ω₂ e = true)
  have hsup_eq : openEdges ω₁ S = ω₁ ⊔ ω₂ := by
    funext e
    dsimp [openEdges, S]
    cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [h1, h2]
  have hcomp_diff : compCount ends ω₁ ≤ compCount ends (ω₁ ⊔ ω₂) + S.card := by
    rw [← hsup_eq]
    exact compCount_openEdges_le_add_card ends ω₁ S
  have hq_le : q ^ compCount ends ω₁ ≤ q ^ compCount ends (ω₁ ⊔ ω₂) * q ^ S.card := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hq hcomp_diff
  -- Exact bond ratio: bondWeight p (ω₁ ⊔ ω₂) * bondWeight r_p (ω₁ ⊓ ω₂)
  --                 = bondWeight p ω₁ * bondWeight r_p ω₂ * q^{|S|}
  have hratio_edge : p * (1 - singleEdgeLB p q) = (1 - p) * singleEdgeLB p q * q := by
    unfold singleEdgeLB
    field_simp [hden.ne']
    ring
  have hbond_mul :
      bondWeight p (ω₁ ⊔ ω₂) * bondWeight (singleEdgeLB p q) (ω₁ ⊓ ω₂) =
      bondWeight p ω₁ * bondWeight (singleEdgeLB p q) ω₂ * q ^ S.card := by
    unfold bondWeight
    have hqcard : q ^ S.card = ∏ e : E, (if e ∈ S then q else 1) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2
      ext e; simp [S]
    rw [hqcard, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    cases h1 : ω₁ e <;> cases h2 : ω₂ e <;> simp [S, h1, h2, hratio_edge]
  have hbond_nonneg : 0 ≤ bondWeight p ω₁ * bondWeight (singleEdgeLB p q) ω₂ := by
    unfold bondWeight
    exact mul_nonneg
      (Finset.prod_nonneg (fun e _ => by cases ω₁ e <;> simp <;> linarith))
      (Finset.prod_nonneg (fun e _ => by cases ω₂ e <;> simp <;> linarith))
  calc
    bondWeight p ω₁ * q ^ compCount ends ω₁ * bondWeight (singleEdgeLB p q) ω₂
      = (bondWeight p ω₁ * bondWeight (singleEdgeLB p q) ω₂) * q ^ compCount ends ω₁ := by ring
    _ ≤ (bondWeight p ω₁ * bondWeight (singleEdgeLB p q) ω₂) *
          (q ^ compCount ends (ω₁ ⊔ ω₂) * q ^ S.card) :=
        mul_le_mul_of_nonneg_left hq_le hbond_nonneg
    _ = (bondWeight p ω₁ * bondWeight (singleEdgeLB p q) ω₂ * q ^ S.card) *
          q ^ compCount ends (ω₁ ⊔ ω₂) := by ring
    _ = (bondWeight p (ω₁ ⊔ ω₂) * bondWeight (singleEdgeLB p q) (ω₁ ⊓ ω₂)) *
          q ^ compCount ends (ω₁ ⊔ ω₂) := by rw [← hbond_mul]
    _ = bondWeight p (ω₁ ⊔ ω₂) * q ^ compCount ends (ω₁ ⊔ ω₂) *
          bondWeight (singleEdgeLB p q) (ω₁ ⊓ ω₂) := by ring

end FiniteRandomCluster

end SlabPercolation
