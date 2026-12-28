/-
  SlabPercolation/TorusGaussianDomination.lean
  =============================================================================
  Zero-axiom first-principles proof of Fröhlich–Simon–Spencer (1976) Theorem 2.1
  (Multi-Dimensional Vector-Valued Gaussian Domination & Infrared Variance Bound)
  on the `D`-dimensional even torus `𝕋_{2m}^D = (Fin D → Fin (2 * m))` with
  `N`-component vector spins `φ : S → Fin N → ℝ` (directly covering the column
  vectors `S_x ∈ ℝ^{q|I|}` of Section 4, Lemma 4.1).

  Contents:
    1. Arbitrary-arity PSD exponential kernel theorem:
       - `psd_exp_sum_finset`: `0 ≤ ∑ x, ∑ y, f x * f y * exp (β * ∑ α ∈ s, v α x * v α y)`
         proved by clean induction on `s : Finset ι` (no multinomial expansion needed).
    2. `D`-dimensional even torus `TorusVertex D m := Fin D → Fin (2 * m)`:
       - `torusNext`, `torusPrev`, `torusShift`, `torusReflect`,
         `torusReflectLeft`, `torusReflectRight`
       - Vector-valued shifted-gradient partition function `torusZ`
       - `torusZ_add_const`, `torusZ_shift_invariant`
       - `torusZ_reflection_ineq`:
         `torusZ(h)² ≤ torusZ(torusReflectLeft j₀ h) * torusZ(torusReflectRight j₀ h)`
    3. Multi-dimensional jump-count descent & compact global maximizer:
       - `torusJumpCount`: total vector jump edges across all `D` directions
       - `torusJumpCount_reflect_sum_lt`: strict descent whenever a seam edge jumps
       - `torusZ_exists_global_max`: coercivity + `Metric.closedBall` compactness
       - `fss76_gaussian_domination_torus`: **Full `D`-dim vector [FSS76, Theorem 2.1]**:
         `∀ h, torusZ D m N β ρ φ h ≤ torusZ D m N β ρ φ 0`
    4. `D`-dimensional discrete Green's identity, MGF bound & Infrared Variance Bound:
       - `torus_summation_by_parts`
       - `fss76_mgf_bound_torus`:
         `E_0[exp(β ⟨φ(σ), (-Δ) h⟩)] ≤ exp((β / 2) ‖∇h‖₂²)`
       - `fss76_infrared_var_bound_torus`:
         `E_0[(⟨φ(σ), (-Δ) h⟩ - E_0[⟨φ(σ), (-Δ) h⟩])²] ≤ (1 / β) ‖∇h‖₂²`
-/

import SlabPercolation.Basic
import SlabPercolation.ReflectionPositivity
import SlabPercolation.GaussianDomination

open scoped BigOperators
open Finset Real Topology

namespace SlabPercolation

/-! ### Part 1: Arbitrary-Arity Positive-Semidefinite Exponential Kernel -/

section ArbitraryPSDExp

/-- **Arbitrary-arity PSD exponential kernel**:
    for any finite index type `Ω`, any `s : Finset ι`, any `v : ι → Ω → ℝ`,
    any `f : Ω → ℝ`, and `β ≥ 0`,
    `0 ≤ ∑ x, ∑ y, f x * f y * exp (β * ∑ α ∈ s, v α x * v α y)`.
    Proved by induction on `s` using the 1D Taylor expansion of `Real.exp`. -/
theorem psd_exp_sum_finset {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (β : ℝ) (hβ : 0 ≤ β) (v : ι → Ω → ℝ) :
    ∀ (s : Finset ι) (f : Ω → ℝ),
      0 ≤ ∑ x : Ω, ∑ y : Ω, f x * f y * Real.exp (β * ∑ α ∈ s, v α x * v α y) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f
    simp only [Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    have hsq : ∑ x : Ω, ∑ y : Ω, f x * f y = (∑ x : Ω, f x) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hsq]
    exact sq_nonneg _
  | @insert a s ha ih =>
    intro f
    have hexp : ∀ z : ℝ, Real.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℝ) := by
      intro z
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    let K : Ω → Ω → ℝ := fun x y => Real.exp (β * ∑ α ∈ s, v α x * v α y)
    have hsplit : ∀ x y : Ω,
        f x * f y * Real.exp (β * ∑ α ∈ insert a s, v α x * v α y) =
        ∑' n : ℕ, (β ^ n / (n.factorial : ℝ)) *
          ((f x * v a x ^ n) * (f y * v a y ^ n) * K x y) := by
      intro x y
      rw [Finset.sum_insert ha, mul_add, Real.exp_add, hexp (β * (v a x * v a y)),
          ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [mul_pow, mul_pow]
      ring
    have hterm_summable : ∀ x y : Ω,
        Summable (fun n : ℕ => (β ^ n / (n.factorial : ℝ)) *
          ((f x * v a x ^ n) * (f y * v a y ^ n) * K x y)) := by
      intro x y
      have h1 := ((Real.summable_pow_div_factorial (β * (v a x * v a y))).mul_left (f x * f y)).mul_right (K x y)
      refine h1.congr fun n => ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [hsplit]
    have hswap1 : ∀ x : Ω,
        ∑ y : Ω, ∑' n : ℕ, (β ^ n / (n.factorial : ℝ)) * ((f x * v a x ^ n) * (f y * v a y ^ n) * K x y) =
        ∑' n : ℕ, ∑ y : Ω, (β ^ n / (n.factorial : ℝ)) * ((f x * v a x ^ n) * (f y * v a y ^ n) * K x y) :=
      fun x => (Summable.tsum_finsetSum (fun y _ => hterm_summable x y)).symm
    simp_rw [hswap1]
    rw [(Summable.tsum_finsetSum (fun x _ => summable_sum (fun y _ => hterm_summable x y))).symm]
    apply tsum_nonneg
    intro n
    have hfac :
        ∑ x : Ω, ∑ y : Ω, (β ^ n / (n.factorial : ℝ)) * ((f x * v a x ^ n) * (f y * v a y ^ n) * K x y) =
        (β ^ n / (n.factorial : ℝ)) *
          ∑ x : Ω, ∑ y : Ω, (f x * v a x ^ n) * (f y * v a y ^ n) * K x y := by
      simp_rw [← Finset.mul_sum]
    rw [hfac]
    exact mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _)) (ih (fun x => f x * v a x ^ n))

end ArbitraryPSDExp

/-! ### Part 2: `D`-Dimensional Even Torus Geometry & Reflection Inequality -/

section TorusGeometry

/-- Vertices of the `D`-dimensional even torus `𝕋_{2m}^D = (Fin D → Fin (2 * m))`. -/
abbrev TorusVertex (D m : ℕ) := Fin D → Fin (2 * m)

/-- Step `+1` in coordinate `j` on `𝕋_{2m}^D`. -/
def torusNext {D m : ℕ} (j : Fin D) (x : TorusVertex D m) : TorusVertex D m :=
  Function.update x j (ringNext m (x j))

/-- Step `-1` in coordinate `j` on `𝕋_{2m}^D`. -/
def torusPrev {D m : ℕ} (j : Fin D) (x : TorusVertex D m) : TorusVertex D m :=
  Function.update x j (ringPrev m (x j))

/-- Translation by `s` in coordinate `j` on `𝕋_{2m}^D`. -/
def torusShift {D m : ℕ} (j : Fin D) (s : ℕ) (x : TorusVertex D m) : TorusVertex D m :=
  Function.update x j (ringShift m s (x j))

/-- Reflection across the canonical hyperplane in coordinate `j`: `x_j ↦ 2m - 1 - x_j`. -/
def torusReflect {D m : ℕ} (j : Fin D) (x : TorusVertex D m) : TorusVertex D m :=
  Function.update x j (ringReflect m (x j))

lemma torusReflect_involutive {D m : ℕ} (j : Fin D) (x : TorusVertex D m) :
    torusReflect j (torusReflect j x) = x := by
  unfold torusReflect
  rw [Function.update_self, ringReflect_involutive, Function.update_idem, Function.update_eq_self]

lemma torusPrev_torusNext {D m : ℕ} (j : Fin D) (x : TorusVertex D m) :
    torusPrev j (torusNext j x) = x := by
  unfold torusPrev torusNext
  rw [Function.update_self, ringPrev_ringNext, Function.update_idem, Function.update_eq_self]

lemma torusNext_torusPrev {D m : ℕ} (j : Fin D) (x : TorusVertex D m) :
    torusNext j (torusPrev j x) = x := by
  unfold torusNext torusPrev
  rw [Function.update_self, ringNext_ringPrev, Function.update_idem, Function.update_eq_self]

/-- `torusNext j` as an equivalence on `TorusVertex D m`. -/
def torusNextEquiv {D m : ℕ} (j : Fin D) : TorusVertex D m ≃ TorusVertex D m where
  toFun := torusNext j
  invFun := torusPrev j
  left_inv := torusPrev_torusNext j
  right_inv := torusNext_torusPrev j

/-- `torusShift j s` as an equivalence on `TorusVertex D m`. -/
def torusShiftEquiv {D m : ℕ} (j : Fin D) (s : ℕ) : TorusVertex D m ≃ TorusVertex D m where
  toFun := torusShift j s
  invFun := fun x => Function.update x j ((ringShiftEquiv m s).symm (x j))
  left_inv := fun x => by
    dsimp [torusShift]
    rw [Function.update_self]
    change Function.update (Function.update x j _) j ((ringShiftEquiv m s).symm ((ringShiftEquiv m s) (x j))) = x
    rw [(ringShiftEquiv m s).symm_apply_apply, Function.update_idem, Function.update_eq_self]
  right_inv := fun x => by
    dsimp [torusShift]
    rw [Function.update_self]
    change Function.update (Function.update x j _) j ((ringShiftEquiv m s) ((ringShiftEquiv m s).symm (x j))) = x
    rw [(ringShiftEquiv m s).apply_symm_apply, Function.update_idem, Function.update_eq_self]

lemma torusNext_torusShift {D m : ℕ} (j₀ j : Fin D) (s : ℕ) (x : TorusVertex D m) :
    torusShift j₀ s (torusNext j x) = torusNext j (torusShift j₀ s x) := by
  by_cases hj : j = j₀
  · subst hj
    unfold torusShift torusNext
    rw [Function.update_self, Function.update_self, Function.update_idem, Function.update_idem,
        ringNext_ringShift]
  · unfold torusShift torusNext
    rw [Function.update_of_ne hj, Function.update_of_ne (Ne.symm hj), Function.update_comm hj]

lemma torusNext_torusReflect_ne {D m : ℕ} {j₀ j : Fin D} (hj : j ≠ j₀) (x : TorusVertex D m) :
    torusReflect j₀ (torusNext j x) = torusNext j (torusReflect j₀ x) := by
  unfold torusReflect torusNext
  rw [Function.update_of_ne hj, Function.update_of_ne (Ne.symm hj), Function.update_comm hj]

/-- Left-reflected vector field along direction `j₀`. -/
def torusReflectLeft {D m N : ℕ} (j₀ : Fin D) (h : TorusVertex D m → Fin N → ℝ)
    (x : TorusVertex D m) : Fin N → ℝ :=
  if (x j₀).val < m then h x else h (torusReflect j₀ x)

/-- Right-reflected vector field along direction `j₀`. -/
def torusReflectRight {D m N : ℕ} (j₀ : Fin D) (h : TorusVertex D m → Fin N → ℝ)
    (x : TorusVertex D m) : Fin N → ℝ :=
  if (x j₀).val < m then h (torusReflect j₀ x) else h x

/-- **Vector-valued shifted-gradient partition function on `𝕋_{2m}^D`**:
    `Z(h) = ∑_σ (∏_x ρ(σ_x)) * exp(-(β/2) ∑_{j, x, a} (φ(σ_x)_a - φ(σ_{x+e_j})_a - (h_{x,a} - h_{x+e_j,a}))²)`. -/
noncomputable def torusZ {S : Type*} [Fintype S] (D m N : ℕ) (β : ℝ)
    (ρ : S → ℝ) (φ : S → Fin N → ℝ) (h : TorusVertex D m → Fin N → ℝ) : ℝ :=
  ∑ σ : TorusVertex D m → S,
    (∏ x : TorusVertex D m, ρ (σ x)) *
      Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (φ (σ x) a - φ (σ (torusNext j x)) a - (h x a - h (torusNext j x) a)) ^ 2)

lemma torusZ_add_const {S : Type*} [Fintype S] (D m N : ℕ) (β : ℝ)
    (ρ : S → ℝ) (φ : S → Fin N → ℝ) (h : TorusVertex D m → Fin N → ℝ) (c : Fin N → ℝ) :
    torusZ D m N β ρ φ (fun x a => h x a + c a) = torusZ D m N β ρ φ h := by
  unfold torusZ
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine congrArg ((∏ x : TorusVertex D m, ρ (σ x)) * ·) ?_
  refine congrArg Real.exp ?_
  refine congrArg (-(β / 2) * ·) ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

lemma torusZ_shift_invariant {S : Type*} [Fintype S] (D m N : ℕ) (j₀ : Fin D) (s : ℕ)
    (β : ℝ) (ρ : S → ℝ) (φ : S → Fin N → ℝ) (h : TorusVertex D m → Fin N → ℝ) :
    torusZ D m N β ρ φ (fun x => h (torusShift j₀ s x)) = torusZ D m N β ρ φ h := by
  unfold torusZ
  let eConf : (TorusVertex D m → S) ≃ (TorusVertex D m → S) :=
    Equiv.arrowCongr (torusShiftEquiv j₀ s) (Equiv.refl S)
  refine Fintype.sum_equiv eConf _ _ fun σ => ?_
  have heConf : ∀ x, (eConf σ) (torusShift j₀ s x) = σ x := by
    intro x
    change σ ((torusShiftEquiv j₀ s).symm ((torusShiftEquiv j₀ s) x)) = σ x
    rw [(torusShiftEquiv j₀ s).symm_apply_apply]
  have hprod : ∏ x : TorusVertex D m, ρ (σ x) = ∏ x : TorusVertex D m, ρ ((eConf σ) x) := by
    refine Fintype.prod_equiv (torusShiftEquiv j₀ s) _ _ fun x => ?_
    change ρ (σ x) = ρ ((eConf σ) (torusShift j₀ s x))
    rw [heConf]
  have hsum :
      ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (φ (σ x) a - φ (σ (torusNext j x)) a -
          (h (torusShift j₀ s x) a - h (torusShift j₀ s (torusNext j x)) a)) ^ 2 =
      ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (φ ((eConf σ) x) a - φ ((eConf σ) (torusNext j x)) a -
          (h x a - h (torusNext j x) a)) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (torusShiftEquiv j₀ s) _ _ fun x => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : (eConf σ) (torusNext j (torusShift j₀ s x)) = σ (torusNext j x) := by
      rw [← torusNext_torusShift, heConf]
    change (φ (σ x) a - φ (σ (torusNext j x)) a -
        (h (torusShift j₀ s x) a - h (torusShift j₀ s (torusNext j x)) a)) ^ 2 =
      (φ ((eConf σ) (torusShift j₀ s x)) a - φ ((eConf σ) (torusNext j (torusShift j₀ s x))) a -
        (h (torusShift j₀ s x) a - h (torusNext j (torusShift j₀ s x)) a)) ^ 2
    rw [heConf, h2, torusNext_torusShift]
  rw [hprod, hsum]

/-- Half-torus vertices `{x ∈ 𝕋_{2m}^D | (x j₀).val < m}`. -/
abbrev HalfTorus (D m : ℕ) (j₀ : Fin D) := {x : TorusVertex D m // (x j₀).val < m}

/-- Split a torus configuration `TorusVertex D m → S` into left-half and reflected-right-half configs. -/
def splitTorusEquiv (D m : ℕ) (j₀ : Fin D) (S : Type*) :
    (TorusVertex D m → S) ≃ ((HalfTorus D m j₀ → S) × (HalfTorus D m j₀ → S)) where
  toFun σ := (fun x => σ x.val, fun x => σ (torusReflect j₀ x.val))
  invFun p x :=
    if h : (x j₀).val < m then p.1 ⟨x, h⟩
    else p.2 ⟨torusReflect j₀ x, by
      unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega⟩
  left_inv σ := by
    funext x
    by_cases h : (x j₀).val < m
    · simp [h]
    · simp only [h, ↓reduceDIte, torusReflect_involutive]
  right_inv p := by
    rcases p with ⟨σL, σR⟩
    apply Prod.ext
    · funext ⟨x, hx⟩
      simp [hx]
    · funext ⟨x, hx⟩
      have hge : ¬ ((torusReflect j₀ x) j₀).val < m := by
        unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
      simp only [hge, ↓reduceDIte]
      have heq : (⟨torusReflect j₀ (torusReflect j₀ x), by
          rw [torusReflect_involutive]; exact hx⟩ : HalfTorus D m j₀) =
          ⟨x, hx⟩ := Subtype.ext (torusReflect_involutive j₀ x)
      exact congrArg σR heq

/-- Half-torus Boltzmann weight `W(hHalf, σHalf)` including internal edges (both transverse and
    longitudinal) plus the seam self-energies at `(x j₀).val = 0` and `(x j₀).val = m - 1`. -/
noncomputable def halfTorusWeight {S : Type*} (D m N : ℕ) (j₀ : Fin D) (β : ℝ)
    (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hHalf : HalfTorus D m j₀ → Fin N → ℝ) (σHalf : HalfTorus D m j₀ → S) : ℝ :=
  (∏ x : HalfTorus D m j₀, ρ (σHalf x)) *
    Real.exp (-(β / 2) *
      ((∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          if hj : j ≠ j₀ then
            ((φ (σHalf x) a - hHalf x a) -
              (φ (σHalf ⟨torusNext j x.val, by
                unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
               hHalf ⟨torusNext j x.val, by
                unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩ a)) ^ 2
          else if hx : (x.val j₀).val + 1 < m then
            ((φ (σHalf x) a - hHalf x a) -
              (φ (σHalf ⟨torusNext j₀ x.val, by
                unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
               hHalf ⟨torusNext j₀ x.val, by
                unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩ a)) ^ 2
          else 0) +
       (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          ((if (x.val j₀).val = 0 then (φ (σHalf x) a - hHalf x a) ^ 2 else 0) +
           (if (x.val j₀).val = m - 1 then (φ (σHalf x) a - hHalf x a) ^ 2 else 0)))))

/-- Seam observable `seamObs` indexed by `Bool × HalfTorus D m j₀ × Fin N`:
    `false` tracks the `(2m-1, 0)` seam and `true` tracks the `(m-1, m)` seam. -/
noncomputable def seamObs {S : Type*} (D m N : ℕ) (j₀ : Fin D) (φ : S → Fin N → ℝ)
    (hHalf : HalfTorus D m j₀ → Fin N → ℝ)
    (idx : Bool × HalfTorus D m j₀ × Fin N) (σHalf : HalfTorus D m j₀ → S) : ℝ :=
  match idx with
  | (false, x, a) => if (x.val j₀).val = 0 then φ (σHalf x) a - hHalf x a else 0
  | (true, x, a)  => if (x.val j₀).val = m - 1 then φ (σHalf x) a - hHalf x a else 0

/-- **Exact factorization of `torusZ` across the canonical reflection hyperplane in direction `j₀`**. -/
lemma torusZ_eq_bilinear {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m) (j₀ : Fin D)
    (β : ℝ) (ρ : S → ℝ) (φ : S → Fin N → ℝ) (h : TorusVertex D m → Fin N → ℝ) :
    torusZ D m N β ρ φ h =
      ∑ σL : HalfTorus D m j₀ → S, ∑ σR : HalfTorus D m j₀ → S,
        halfTorusWeight D m N j₀ β ρ φ (fun x => h x.val) σL *
        halfTorusWeight D m N j₀ β ρ φ (fun x => h (torusReflect j₀ x.val)) σR *
        Real.exp (β * ∑ idx : Bool × HalfTorus D m j₀ × Fin N,
          seamObs D m N j₀ φ (fun x => h x.val) idx σL *
          seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx σR) := by
  unfold torusZ
  rw [Fintype.sum_equiv (splitTorusEquiv D m j₀ S) _ (fun p =>
    halfTorusWeight D m N j₀ β ρ φ (fun x => h x.val) p.1 *
    halfTorusWeight D m N j₀ β ρ φ (fun x => h (torusReflect j₀ x.val)) p.2 *
    Real.exp (β * ∑ idx : Bool × HalfTorus D m j₀ × Fin N,
      seamObs D m N j₀ φ (fun x => h x.val) idx p.1 *
      seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx p.2))]
  · rw [Fintype.sum_prod_type]
  · intro σ
    set σL : HalfTorus D m j₀ → S := fun x => σ x.val
    set σR : HalfTorus D m j₀ → S := fun x => σ (torusReflect j₀ x.val)
    -- 1. Product splits into left and right halves
    have hprod : ∏ x : TorusVertex D m, ρ (σ x) =
        (∏ x : HalfTorus D m j₀, ρ (σL x)) * (∏ x : HalfTorus D m j₀, ρ (σR x)) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (p := fun x : TorusVertex D m => (x j₀).val < m) (f := fun x => ρ (σ x))
      rw [← hsplit]
      congr 1
      · refine Finset.prod_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : HalfTorus D m j₀))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val heq
        · intro y _; exact ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro x _; rfl
      · refine Finset.prod_bij (fun x hx => (⟨torusReflect j₀ x, by
            have := (Finset.mem_filter.mp hx).2
            unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega⟩ : HalfTorus D m j₀))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ heq
          have hv : torusReflect j₀ x₁ = torusReflect j₀ x₂ := congrArg Subtype.val heq
          have := congrArg (torusReflect j₀) hv
          rwa [torusReflect_involutive, torusReflect_involutive] at this
        · intro y _
          refine ⟨torusReflect j₀ y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; have := y.2; omega
          · exact Subtype.ext (torusReflect_involutive j₀ y.val)
        · intro x _
          dsimp [σR]
          rw [torusReflect_involutive]
    -- 2. Split energy sum by direction `j`
    let eEdge (j : Fin D) (x : TorusVertex D m) (a : Fin N) : ℝ :=
      ((φ (σ x) a - h x a) - (φ (σ (torusNext j x)) a - h (torusNext j x) a)) ^ 2
    have he_rew : ∀ j x a,
        (φ (σ x) a - φ (σ (torusNext j x)) a - (h x a - h (torusNext j x) a)) ^ 2 = eEdge j x a :=
      fun _ _ _ => by dsimp [eEdge]; ring
    simp_rw [he_rew]
    -- Helper: split any `f : TorusVertex D m → ℝ` into `∑ x : HalfTorus, f x.val + ∑ x : HalfTorus, f (torusReflect j₀ x.val)`
    have hsplit_sum : ∀ f : TorusVertex D m → ℝ,
        ∑ x : TorusVertex D m, f x =
        (∑ x : HalfTorus D m j₀, f x.val) + (∑ x : HalfTorus D m j₀, f (torusReflect j₀ x.val)) := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : TorusVertex D m => (x j₀).val < m)]
      congr 1
      · refine Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : HalfTorus D m j₀))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val heq
        · intro y _; exact ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro x _; rfl
      · refine Finset.sum_bij (fun x hx => (⟨torusReflect j₀ x, by
            have := (Finset.mem_filter.mp hx).2
            unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega⟩ : HalfTorus D m j₀))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ heq
          have hv : torusReflect j₀ x₁ = torusReflect j₀ x₂ := congrArg Subtype.val heq
          have := congrArg (torusReflect j₀) hv
          rwa [torusReflect_involutive, torusReflect_involutive] at this
        · intro y _
          refine ⟨torusReflect j₀ y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; have := y.2; omega
          · exact Subtype.ext (torusReflect_involutive j₀ y.val)
        · intro x _; rw [torusReflect_involutive]
    -- Compute the seam quadratic sum
    have hseam_quad :
        ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          ((if (x.val j₀).val = 0 then
              ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0) +
           (if (x.val j₀).val = m - 1 then
              ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0)) =
        (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          ((if (x.val j₀).val = 0 then (φ (σL x) a - h x.val a) ^ 2 else 0) +
           (if (x.val j₀).val = m - 1 then (φ (σL x) a - h x.val a) ^ 2 else 0))) +
        (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          ((if (x.val j₀).val = 0 then (φ (σR x) a - h (torusReflect j₀ x.val) a) ^ 2 else 0) +
           (if (x.val j₀).val = m - 1 then (φ (σR x) a - h (torusReflect j₀ x.val) a) ^ 2 else 0))) -
        2 * ∑ idx : Bool × HalfTorus D m j₀ × Fin N,
          seamObs D m N j₀ φ (fun x => h x.val) idx σL *
          seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx σR := by
      have hidx_sum :
          ∑ idx : Bool × HalfTorus D m j₀ × Fin N,
            seamObs D m N j₀ φ (fun x => h x.val) idx σL *
            seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx σR =
          ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
            ((if (x.val j₀).val = 0 then (φ (σL x) a - h x.val a) * (φ (σR x) a - h (torusReflect j₀ x.val) a) else 0) +
             (if (x.val j₀).val = m - 1 then (φ (σL x) a - h x.val a) * (φ (σR x) a - h (torusReflect j₀ x.val) a) else 0)) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, Fintype.sum_prod_type, seamObs]
        rw [add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hidx_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    -- Split the full energy `∑ j, ∑ x, ∑ a, eEdge j x a`
    have henergy :
        ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N, eEdge j x a =
        (∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          if hj : j ≠ j₀ then
            ((φ (σL x) a - h x.val a) -
              (φ (σL ⟨torusNext j x.val, by
                unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
               h (torusNext j x.val) a)) ^ 2
          else if hx : (x.val j₀).val + 1 < m then
            ((φ (σL x) a - h x.val a) -
              (φ (σL ⟨torusNext j₀ x.val, by
                unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
               h (torusNext j₀ x.val) a)) ^ 2
          else 0) +
        (∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          if hj : j ≠ j₀ then
            ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
              (φ (σR ⟨torusNext j x.val, by
                unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
               h (torusReflect j₀ (torusNext j x.val)) a)) ^ 2
          else if hx : (x.val j₀).val + 1 < m then
            ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
              (φ (σR ⟨torusNext j₀ x.val, by
                unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
               h (torusReflect j₀ (torusNext j₀ x.val)) a)) ^ 2
          else 0) +
        ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
          ((if (x.val j₀).val = 0 then
              ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0) +
           (if (x.val j₀).val = m - 1 then
              ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0)) := by
      -- Split each direction `j`
      have hdir : ∀ j : Fin D,
          ∑ x : TorusVertex D m, ∑ a : Fin N, eEdge j x a =
          (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
            if hj : j ≠ j₀ then
              ((φ (σL x) a - h x.val a) -
                (φ (σL ⟨torusNext j x.val, by
                  unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
                 h (torusNext j x.val) a)) ^ 2
            else if hx : (x.val j₀).val + 1 < m then
              ((φ (σL x) a - h x.val a) -
                (φ (σL ⟨torusNext j₀ x.val, by
                  unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                  rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                 h (torusNext j₀ x.val) a)) ^ 2
            else 0) +
          (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
            if hj : j ≠ j₀ then
              ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                (φ (σR ⟨torusNext j x.val, by
                  unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
                 h (torusReflect j₀ (torusNext j x.val)) a)) ^ 2
            else if hx : (x.val j₀).val + 1 < m then
              ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                (φ (σR ⟨torusNext j₀ x.val, by
                  unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                  rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                 h (torusReflect j₀ (torusNext j₀ x.val)) a)) ^ 2
            else 0) +
          (if j = j₀ then
            ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              ((if (x.val j₀).val = 0 then
                  ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0) +
               (if (x.val j₀).val = m - 1 then
                  ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0))
          else 0) := by
        intro j
        rw [hsplit_sum (fun x => ∑ a : Fin N, eEdge j x a)]
        by_cases hj : j ≠ j₀
        · have hj' : ¬ j = j₀ := hj
          simp only [hj', ↓reduceIte, add_zero]
          congr 1
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
            rw [dif_pos hj]
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
            rw [dif_pos hj]; dsimp [eEdge, σR]
            rw [← torusNext_torusReflect_ne hj]
        · push_neg at hj
          subst j
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte]
          -- Left half: `(x j₀).val + 1 < m` vs `(x j₀).val = m - 1`
          have hL_j0 :
              ∑ x : HalfTorus D m j₀, ∑ a : Fin N, eEdge j₀ x.val a =
              (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                if hx : (x.val j₀).val + 1 < m then
                  ((φ (σL x) a - h x.val a) -
                    (φ (σL ⟨torusNext j₀ x.val, by
                      unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                      rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                     h (torusNext j₀ x.val) a)) ^ 2
                else 0) +
              (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                if (x.val j₀).val = m - 1 then
                  ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2
                else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hxlt := x.2
            by_cases hx : (x.val j₀).val + 1 < m
            · have hne : (x.val j₀).val ≠ m - 1 := by omega
              rw [dif_pos hx, if_neg hne, add_zero]
            · have heq : (x.val j₀).val = m - 1 := by omega
              rw [dif_neg hx, if_pos heq, zero_add]
              dsimp [eEdge, σL, σR]
              have hnext : torusNext j₀ x.val = torusReflect j₀ x.val := by
                funext k
                by_cases hk : k = j₀
                · subst k
                  unfold torusNext torusReflect
                  rw [Function.update_self, Function.update_self]
                  ext; dsimp [ringNext, ringReflect]
                  have h1 : (x.val j₀).val + 1 = m := by omega
                  have h2 : 2 * m - 1 - (x.val j₀).val = m := by omega
                  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
                · unfold torusNext torusReflect
                  rw [Function.update_of_ne hk, Function.update_of_ne hk]
              rw [hnext]
          -- Right half: `(x j₀).val = 0` (wraps to `x.val`) vs `(x j₀).val > 0` (reindexed by `torusPrev j₀`)
          have hR_j0 :
              ∑ x : HalfTorus D m j₀, ∑ a : Fin N, eEdge j₀ (torusReflect j₀ x.val) a =
              (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                if hx : (x.val j₀).val + 1 < m then
                  ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                    (φ (σR ⟨torusNext j₀ x.val, by
                      unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                      rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                     h (torusReflect j₀ (torusNext j₀ x.val)) a)) ^ 2
                else 0) +
              (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                if (x.val j₀).val = 0 then
                  ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2
                else 0) := by
            -- Split `∑ x` into `(x j₀).val = 0` and `(x j₀).val ≠ 0`
            have hsplit0 :
                ∑ x : HalfTorus D m j₀, ∑ a : Fin N, eEdge j₀ (torusReflect j₀ x.val) a =
                (∑ x : HalfTorus D m j₀, if (x.val j₀).val ≠ 0 then ∑ a : Fin N, eEdge j₀ (torusReflect j₀ x.val) a else 0) +
                (∑ x : HalfTorus D m j₀, if (x.val j₀).val = 0 then ∑ a : Fin N, eEdge j₀ (torusReflect j₀ x.val) a else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h0 : (x.val j₀).val = 0 <;> simp [h0]
            rw [hsplit0]
            congr 1
            · -- Bijection between `{x | (x j₀).val ≠ 0}` and `{y | (y j₀).val + 1 < m}` via `torusPrev j₀`
              rw [← Finset.sum_filter]
              have hrhs :
                  (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                    if hx : (x.val j₀).val + 1 < m then
                      ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                        (φ (σR ⟨torusNext j₀ x.val, by
                          unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                          rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                         h (torusReflect j₀ (torusNext j₀ x.val)) a)) ^ 2
                    else 0) =
                  ∑ y ∈ Finset.univ.filter (fun y : HalfTorus D m j₀ => (y.val j₀).val + 1 < m),
                    ∑ a : Fin N,
                      if hy : (y.val j₀).val + 1 < m then
                        ((φ (σR y) a - h (torusReflect j₀ y.val) a) -
                          (φ (σR ⟨torusNext j₀ y.val, by
                            unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                            rw [Nat.mod_eq_of_lt (by omega)]; exact hy⟩) a -
                           h (torusReflect j₀ (torusNext j₀ y.val)) a)) ^ 2
                      else 0 := by
                refine (Finset.sum_filter_of_ne fun y _ hne => ?_).symm
                by_contra hnot
                apply hne
                exact Finset.sum_eq_zero fun a _ => dif_neg hnot
              rw [hrhs]
              refine Finset.sum_bij (fun x hx => (⟨torusPrev j₀ x.val, by
                  have hne : (x.val j₀).val ≠ 0 := (Finset.mem_filter.mp hx).2
                  have hxlt := x.2
                  unfold torusPrev; rw [Function.update_self]; dsimp [ringPrev]
                  have h1 : (x.val j₀).val + (2 * m - 1) = ((x.val j₀).val - 1) + 2 * m := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  omega⟩ : HalfTorus D m j₀)) ?_ ?_ ?_ ?_
              · intro x hx
                have hne : (x.val j₀).val ≠ 0 := (Finset.mem_filter.mp hx).2
                have hxlt := x.2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only; unfold torusPrev; rw [Function.update_self]; dsimp [ringPrev]
                have h1 : (x.val j₀).val + (2 * m - 1) = ((x.val j₀).val - 1) + 2 * m := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · intro x₁ _ x₂ _ heq
                have hv : torusPrev j₀ x₁.val = torusPrev j₀ x₂.val := congrArg Subtype.val heq
                have := congrArg (torusNext j₀) hv
                rw [torusNext_torusPrev, torusNext_torusPrev] at this
                exact Subtype.ext this
              · intro y hy
                have hylt : (y.val j₀).val + 1 < m := (Finset.mem_filter.mp hy).2
                let x : HalfTorus D m j₀ := ⟨torusNext j₀ y.val, by
                  unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                  rw [Nat.mod_eq_of_lt (by omega)]; exact hylt⟩
                refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · dsimp [x]; unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                · exact Subtype.ext (torusPrev_torusNext j₀ y.val)
              · intro x hx
                have hne : (x.val j₀).val ≠ 0 := (Finset.mem_filter.mp hx).2
                have hxlt := x.2
                have hprev_lt : ((torusPrev j₀ x.val) j₀).val + 1 < m := by
                  unfold torusPrev; rw [Function.update_self]; dsimp [ringPrev]
                  have h1 : (x.val j₀).val + (2 * m - 1) = ((x.val j₀).val - 1) + 2 * m := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  omega
                refine Finset.sum_congr rfl fun a _ => ?_
                simp only [hprev_lt, ↓reduceDIte]
                have hnext_prev : torusNext j₀ (torusPrev j₀ x.val) = x.val := torusNext_torusPrev j₀ x.val
                have hnext_refl : torusNext j₀ (torusReflect j₀ x.val) = torusReflect j₀ (torusPrev j₀ x.val) := by
                  funext k
                  by_cases hk : k = j₀
                  · subst k
                    unfold torusNext torusReflect torusPrev
                    rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self]
                    ext; dsimp [ringNext, ringReflect, ringPrev]
                    have h1 : (x.val j₀).val + (2 * m - 1) = ((x.val j₀).val - 1) + 2 * m := by omega
                    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    have h2 : 2 * m - 1 - (x.val j₀).val + 1 = 2 * m - 1 - ((x.val j₀).val - 1) := by omega
                    rw [h2, Nat.mod_eq_of_lt (by omega)]
                  · unfold torusNext torusReflect torusPrev
                    rw [Function.update_of_ne hk, Function.update_of_ne hk,
                        Function.update_of_ne hk, Function.update_of_ne hk]
                dsimp [eEdge, σR]
                rw [hnext_refl, hnext_prev]
                ring
            · refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h0 : (x.val j₀).val = 0
              · simp only [h0, ↓reduceIte]
                refine Finset.sum_congr rfl fun a _ => ?_
                dsimp [eEdge, σL, σR]
                have hnext : torusNext j₀ (torusReflect j₀ x.val) = x.val := by
                  funext k
                  by_cases hk : k = j₀
                  · subst k
                    unfold torusNext torusReflect
                    rw [Function.update_self, Function.update_self]
                    ext; dsimp [ringNext, ringReflect]
                    rw [h0]
                    have h1 : 2 * m - 1 - 0 + 1 = 2 * m := by omega
                    rw [h1, Nat.mod_self]
                  · unfold torusNext torusReflect
                    rw [Function.update_of_ne hk, Function.update_of_ne hk]
                rw [hnext]
                ring
              · simp [h0]
          rw [hL_j0, hR_j0]
          have hadd_seam :
              (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                if (x.val j₀).val = m - 1 then
                  ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0) +
              (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                if (x.val j₀).val = 0 then
                  ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0) =
              ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
                ((if (x.val j₀).val = 0 then
                    ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0) +
                 (if (x.val j₀).val = m - 1 then
                    ((φ (σL x) a - h x.val a) - (φ (σR x) a - h (torusReflect j₀ x.val) a)) ^ 2 else 0)) := by
            rw [add_comm, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => (Finset.sum_add_distrib).symm
          linarith
      simp_rw [hdir, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq']
      simp
    -- 3. Assemble `hprod`, `henergy`, and `hseam_quad`
    unfold halfTorusWeight
    dsimp [splitTorusEquiv]
    rw [hprod, henergy, hseam_quad]
    have hexp_split :
        Real.exp (-(β / 2) *
          ((∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              if hj : j ≠ j₀ then
                ((φ (σL x) a - h x.val a) -
                  (φ (σL ⟨torusNext j x.val, by
                    unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
                   h (torusNext j x.val) a)) ^ 2
              else if hx : (x.val j₀).val + 1 < m then
                ((φ (σL x) a - h x.val a) -
                  (φ (σL ⟨torusNext j₀ x.val, by
                    unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                    rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                   h (torusNext j₀ x.val) a)) ^ 2
              else 0) +
           (∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              if hj : j ≠ j₀ then
                ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                  (φ (σR ⟨torusNext j x.val, by
                    unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
                   h (torusReflect j₀ (torusNext j x.val)) a)) ^ 2
              else if hx : (x.val j₀).val + 1 < m then
                ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                  (φ (σR ⟨torusNext j₀ x.val, by
                    unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                    rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                   h (torusReflect j₀ (torusNext j₀ x.val)) a)) ^ 2
              else 0) +
           ((∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              ((if (x.val j₀).val = 0 then (φ (σL x) a - h x.val a) ^ 2 else 0) +
               (if (x.val j₀).val = m - 1 then (φ (σL x) a - h x.val a) ^ 2 else 0))) +
            (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              ((if (x.val j₀).val = 0 then (φ (σR x) a - h (torusReflect j₀ x.val) a) ^ 2 else 0) +
               (if (x.val j₀).val = m - 1 then (φ (σR x) a - h (torusReflect j₀ x.val) a) ^ 2 else 0))) -
            2 * ∑ idx : Bool × HalfTorus D m j₀ × Fin N,
              seamObs D m N j₀ φ (fun x => h x.val) idx σL *
              seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx σR))) =
        Real.exp (-(β / 2) *
          ((∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              if hj : j ≠ j₀ then
                ((φ (σL x) a - h x.val a) -
                  (φ (σL ⟨torusNext j x.val, by
                    unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
                   h (torusNext j x.val) a)) ^ 2
              else if hx : (x.val j₀).val + 1 < m then
                ((φ (σL x) a - h x.val a) -
                  (φ (σL ⟨torusNext j₀ x.val, by
                    unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                    rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                   h (torusNext j₀ x.val) a)) ^ 2
              else 0) +
           (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              ((if (x.val j₀).val = 0 then (φ (σL x) a - h x.val a) ^ 2 else 0) +
               (if (x.val j₀).val = m - 1 then (φ (σL x) a - h x.val a) ^ 2 else 0))))) *
        Real.exp (-(β / 2) *
          ((∑ j : Fin D, ∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              if hj : j ≠ j₀ then
                ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                  (φ (σR ⟨torusNext j x.val, by
                    unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact x.2⟩) a -
                   h (torusReflect j₀ (torusNext j x.val)) a)) ^ 2
              else if hx : (x.val j₀).val + 1 < m then
                ((φ (σR x) a - h (torusReflect j₀ x.val) a) -
                  (φ (σR ⟨torusNext j₀ x.val, by
                    unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
                    rw [Nat.mod_eq_of_lt (by omega)]; exact hx⟩) a -
                   h (torusReflect j₀ (torusNext j₀ x.val)) a)) ^ 2
              else 0) +
           (∑ x : HalfTorus D m j₀, ∑ a : Fin N,
              ((if (x.val j₀).val = 0 then (φ (σR x) a - h (torusReflect j₀ x.val) a) ^ 2 else 0) +
               (if (x.val j₀).val = m - 1 then (φ (σR x) a - h (torusReflect j₀ x.val) a) ^ 2 else 0))))) *
        Real.exp (β * ∑ idx : Bool × HalfTorus D m j₀ × Fin N,
          seamObs D m N j₀ φ (fun x => h x.val) idx σL *
          seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx σR) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    have hmul5 : ∀ a b c d e : ℝ, (a * b) * (c * d * e) = a * c * (b * d) * e := fun _ _ _ _ _ => by ring
    exact hmul5 _ _ _ _ _

/-- **`D`-Dimensional Reflection Inequality on `𝕋_{2m}^D`**:
    `torusZ(h)² ≤ torusZ(torusReflectLeft j₀ h) * torusZ(torusReflectRight j₀ h)`. -/
theorem torusZ_reflection_ineq {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m) (j₀ : Fin D)
    (β : ℝ) (hβ : 0 ≤ β) (ρ : S → ℝ) (φ : S → Fin N → ℝ) (h : TorusVertex D m → Fin N → ℝ) :
    (torusZ D m N β ρ φ h) ^ 2 ≤
      torusZ D m N β ρ φ (torusReflectLeft j₀ h) * torusZ D m N β ρ φ (torusReflectRight j₀ h) := by
  let Ω := (HalfTorus D m j₀ → S) ⊕ (HalfTorus D m j₀ → S)
  let v : (Bool × HalfTorus D m j₀ × Fin N) → Ω → ℝ := fun idx =>
    Sum.elim
      (seamObs D m N j₀ φ (fun x => h x.val) idx)
      (seamObs D m N j₀ φ (fun x => h (torusReflect j₀ x.val)) idx)
  let K : Ω → Ω → ℝ := fun x y =>
    Real.exp (β * ∑ idx : Bool × HalfTorus D m j₀ × Fin N, v idx x * v idx y)
  have hKsym : ∀ x y, K x y = K y x := fun x y => by
    dsimp [K]
    congr 2
    refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
  have hKpsd : ∀ f : Ω → ℝ, 0 ≤ ∑ x : Ω, ∑ y : Ω, f x * f y * K x y :=
    fun f => psd_exp_sum_finset β hβ v Finset.univ f
  let F : Ω → ℝ := Sum.elim
    (halfTorusWeight D m N j₀ β ρ φ (fun x => h x.val))
    (fun _ => 0)
  let G : Ω → ℝ := Sum.elim
    (fun _ => 0)
    (halfTorusWeight D m N j₀ β ρ φ (fun x => h (torusReflect j₀ x.val)))
  have hcs := psd_cauchy_schwarz K hKsym hKpsd F G
  have hFG : ∑ x : Ω, ∑ y : Ω, F x * G y * K x y = torusZ D m N β ρ φ h := by
    rw [torusZ_eq_bilinear D m N hm j₀ β ρ φ h]
    simp [Ω, F, G, K, v, Fintype.sum_sum_type]
  have hFF : ∑ x : Ω, ∑ y : Ω, F x * F y * K x y =
      torusZ D m N β ρ φ (torusReflectLeft j₀ h) := by
    rw [torusZ_eq_bilinear D m N hm j₀ β ρ φ (torusReflectLeft j₀ h)]
    have hL : (fun x : HalfTorus D m j₀ => torusReflectLeft j₀ h x.val) = (fun x => h x.val) := by
      funext x; simp [torusReflectLeft, x.2]
    have hR : (fun x : HalfTorus D m j₀ => torusReflectLeft j₀ h (torusReflect j₀ x.val)) =
        (fun x => h x.val) := by
      funext x
      have hge : ¬ ((torusReflect j₀ x.val) j₀).val < m := by
        unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; have := x.2; omega
      simp [torusReflectLeft, hge, torusReflect_involutive]
    rw [hL, hR]
    simp [Ω, F, K, v, Fintype.sum_sum_type]
  have hGG : ∑ x : Ω, ∑ y : Ω, G x * G y * K x y =
      torusZ D m N β ρ φ (torusReflectRight j₀ h) := by
    rw [torusZ_eq_bilinear D m N hm j₀ β ρ φ (torusReflectRight j₀ h)]
    have hL : (fun x : HalfTorus D m j₀ => torusReflectRight j₀ h x.val) =
        (fun x => h (torusReflect j₀ x.val)) := by
      funext x; simp [torusReflectRight, x.2]
    have hR : (fun x : HalfTorus D m j₀ => torusReflectRight j₀ h (torusReflect j₀ x.val)) =
        (fun x => h (torusReflect j₀ x.val)) := by
      funext x
      have hge : ¬ ((torusReflect j₀ x.val) j₀).val < m := by
        unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; have := x.2; omega
      simp [torusReflectRight, hge]
    rw [hL, hR]
    simp [Ω, G, K, v, Fintype.sum_sum_type]
  rw [hFG, hFF, hGG] at hcs
  exact hcs

end TorusGeometry

/-! ### Part 3: Multi-Dimensional Jump Descent, Compact Global Maximizer & [FSS76, Theorem 2.1] -/

section TorusGaussianDominationProof

open Classical in
/-- Total number of directed torus edges `(j, x)` where `h x ≠ h (torusNext j x)`. -/
noncomputable def torusJumpCount {D m N : ℕ} (h : TorusVertex D m → Fin N → ℝ) : ℕ :=
  ∑ j : Fin D, (Finset.univ.filter (fun x : TorusVertex D m => h x ≠ h (torusNext j x))).card

lemma torusJumpCount_shift {D m N : ℕ} (j₀ : Fin D) (s : ℕ) (h : TorusVertex D m → Fin N → ℝ) :
    torusJumpCount (fun x => h (torusShift j₀ s x)) = torusJumpCount h := by
  classical
  unfold torusJumpCount
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.card_bij (fun x _ => torusShift j₀ s x) ?_ ?_ ?_
  · intro x hx
    have hne : h (torusShift j₀ s x) ≠ h (torusShift j₀ s (torusNext j x)) := (Finset.mem_filter.mp hx).2
    rw [torusNext_torusShift] at hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  · intro x₁ _ x₂ _ heq
    exact (torusShiftEquiv j₀ s).injective heq
  · intro y hy
    have hne : h y ≠ h (torusNext j y) := (Finset.mem_filter.mp hy).2
    refine ⟨(torusShiftEquiv j₀ s).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (torusShiftEquiv j₀ s).apply_symm_apply y⟩
    have h1 : torusShift j₀ s ((torusShiftEquiv j₀ s).symm y) = y := (torusShiftEquiv j₀ s).apply_symm_apply y
    dsimp only
    rw [torusNext_torusShift, h1]
    exact hne



open Classical in
private noncomputable def torusJumpSet {D m N : ℕ} (j : Fin D)
    (f : TorusVertex D m → Fin N → ℝ) : Finset (TorusVertex D m) :=
  Finset.univ.filter (fun x => f x ≠ f (torusNext j x))

private lemma mem_torusJumpSet_iff {D m N : ℕ} (j : Fin D)
    (f : TorusVertex D m → Fin N → ℝ) (x : TorusVertex D m) :
    x ∈ torusJumpSet j f ↔ f x ≠ f (torusNext j x) := by
  simp [torusJumpSet]

private def torusIntL {D m : ℕ} (j₀ : Fin D) : Finset (TorusVertex D m) :=
  Finset.univ.filter (fun x => (x j₀).val + 1 < m)

private def torusIntR {D m : ℕ} (j₀ : Fin D) : Finset (TorusVertex D m) :=
  Finset.univ.filter (fun x => m ≤ (x j₀).val ∧ (x j₀).val + 1 < 2 * m)

/-- **Multi-dimensional jump-count descent under reflection in direction `j₀`**:
    if some seam edge `(x₀, torusNext j₀ x₀)` with `(x₀ j₀).val = 2m - 1` has `h x₀ ≠ h (torusNext j₀ x₀)`,
    then `torusJumpCount (torusReflectLeft j₀ h) + torusJumpCount (torusReflectRight j₀ h) < 2 * torusJumpCount h`. -/
lemma torusJumpCount_reflect_sum_lt {D m N : ℕ} (hm : 1 ≤ m) (j₀ : Fin D)
    (h : TorusVertex D m → Fin N → ℝ)
    (x₀ : TorusVertex D m) (hx₀_seam : (x₀ j₀).val = 2 * m - 1)
    (hx₀_jump : h x₀ ≠ h (torusNext j₀ x₀)) :
    torusJumpCount (torusReflectLeft j₀ h) + torusJumpCount (torusReflectRight j₀ h) <
      2 * torusJumpCount h := by
  classical
  unfold torusJumpCount
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  -- Longitudinal direction `j = j₀`: strict inequality `<`
  have hlt_j0 :
      (Finset.univ.filter (fun x : TorusVertex D m =>
        torusReflectLeft j₀ h x ≠ torusReflectLeft j₀ h (torusNext j₀ x))).card +
      (Finset.univ.filter (fun x : TorusVertex D m =>
        torusReflectRight j₀ h x ≠ torusReflectRight j₀ h (torusNext j₀ x))).card <
      2 * (Finset.univ.filter (fun x : TorusVertex D m => h x ≠ h (torusNext j₀ x))).card := by

    -- Left reflection: every jump in `torusJumpSet j₀ (torusReflectLeft j₀ h)` comes from an internal left jump
    have hL_bound : (torusJumpSet j₀ (torusReflectLeft j₀ h)).card ≤
        2 * ((torusIntL j₀).filter (fun x => h x ≠ h (torusNext j₀ x))).card := by
      rw [← Finset.card_filter_add_card_filter_not
        (s := torusJumpSet j₀ (torusReflectLeft j₀ h)) (p := fun x : TorusVertex D m => (x j₀).val < m),
        Nat.two_mul ((torusIntL j₀).filter (fun x => h x ≠ h (torusNext j₀ x))).card]
      apply add_le_add
      · apply Finset.card_le_card
        intro x hx
        have ⟨hmem, hxlt⟩ := Finset.mem_filter.mp hx
        have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
        have hlt : (x j₀).val + 1 < m := by
          by_contra hnot
          have hxval : (x j₀).val = m - 1 := by omega
          have hnext_eq : torusNext j₀ x = torusReflect j₀ x := by
            funext k
            by_cases hk : k = j₀
            · subst k
              unfold torusNext torusReflect
              rw [Function.update_self, Function.update_self]
              ext; dsimp [ringNext, ringReflect]
              have h1 : (x j₀).val + 1 = m := by omega
              have h2 : 2 * m - 1 - (x j₀).val = m := by omega
              rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
            · unfold torusNext torusReflect
              rw [Function.update_of_ne hk, Function.update_of_ne hk]
          have hge : ¬ ((torusReflect j₀ x) j₀).val < m := by
            unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
          have h1 : torusReflectLeft j₀ h x = h x := by simp [torusReflectLeft, hxlt]
          have h2 : torusReflectLeft j₀ h (torusNext j₀ x) = h x := by
            rw [hnext_eq]; simp only [torusReflectLeft, hge, ↓reduceIte, torusReflect_involutive]
          exact hne (by rw [h1, h2])
        have hnext_lt : ((torusNext j₀ x) j₀).val < m := by
          unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
          rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
        have h1 : torusReflectLeft j₀ h x = h x := by simp [torusReflectLeft, hxlt]
        have h2 : torusReflectLeft j₀ h (torusNext j₀ x) = h (torusNext j₀ x) := by
          simp [torusReflectLeft, hnext_lt]
        rw [h1, h2] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hne⟩
      · -- Map `x` with `¬ (x j₀).val < m` injectively into `(torusIntL j₀).filter (jump h)` via `x_j0 ↦ 2m - 2 - x_j0`
        refine Finset.card_le_card_of_injOn
          (fun x => Function.update x j₀ ⟨2 * m - 2 - (x j₀).val, by omega⟩) ?_ ?_
        · intro x hx
          have ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
          have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
          have hx_lt : (x j₀).val + 1 < 2 * m := by
            by_contra hnot
            have hxval : (x j₀).val = 2 * m - 1 := by omega
            have hnext_eq : torusNext j₀ x = torusReflect j₀ x := by
              funext k
              by_cases hk : k = j₀
              · subst k
                unfold torusNext torusReflect
                rw [Function.update_self, Function.update_self]
                ext; dsimp [ringNext, ringReflect]
                have h1 : (x j₀).val + 1 = 2 * m := by omega
                have h2 : 2 * m - 1 - (x j₀).val = 0 := by omega
                rw [h1, h2, Nat.mod_self]
              · unfold torusNext torusReflect
                rw [Function.update_of_ne hk, Function.update_of_ne hk]
            have hnext_lt : ((torusReflect j₀ x) j₀).val < m := by
              unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
            have h1 : torusReflectLeft j₀ h x = h (torusReflect j₀ x) := by
              simp [torusReflectLeft, hge]
            have h2 : torusReflectLeft j₀ h (torusNext j₀ x) = h (torusReflect j₀ x) := by
              rw [hnext_eq]; simp only [torusReflectLeft, hnext_lt, ↓reduceIte]
            exact hne (by rw [h1, h2])
          set y : TorusVertex D m := Function.update x j₀ ⟨2 * m - 2 - (x j₀).val, by omega⟩
          have hy_lt : (y j₀).val + 1 < m := by
            dsimp [y]; rw [Function.update_self]; dsimp; omega
          have hnext_y : torusNext j₀ y = torusReflect j₀ x := by
            funext k
            by_cases hk : k = j₀
            · subst k
              unfold torusNext torusReflect
              rw [Function.update_self, Function.update_self]
              dsimp [y]; rw [Function.update_self]
              ext; dsimp [ringNext, ringReflect]
              have : 2 * m - 2 - (x j₀).val + 1 = 2 * m - 1 - (x j₀).val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            · unfold torusNext torusReflect
              rw [Function.update_of_ne hk, Function.update_of_ne hk]
              dsimp [y]; rw [Function.update_of_ne hk]
          have hnext_x_ge : ¬ ((torusNext j₀ x) j₀).val < m := by
            unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hrefl_next_x : torusReflect j₀ (torusNext j₀ x) = y := by
            funext k
            by_cases hk : k = j₀
            · subst k
              unfold torusReflect torusNext
              rw [Function.update_self, Function.update_self]
              dsimp [y]; rw [Function.update_self]
              ext; dsimp [ringReflect, ringNext]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · unfold torusReflect torusNext
              rw [Function.update_of_ne hk, Function.update_of_ne hk]
              dsimp [y]; rw [Function.update_of_ne hk]
          have h1 : torusReflectLeft j₀ h x = h (torusNext j₀ y) := by
            simp only [torusReflectLeft, hge, ↓reduceIte, hnext_y]
          have h2 : torusReflectLeft j₀ h (torusNext j₀ x) = h y := by
            simp only [torusReflectLeft, hnext_x_ge, ↓reduceIte, hrefl_next_x]
          rw [h1, h2] at hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_lt⟩, Ne.symm hne⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hne1 : torusReflectLeft j₀ h x₁ ≠ torusReflectLeft j₀ h (torusNext j₀ x₁) := by simpa [torusJumpSet] using (Finset.mem_filter.mp hx₁).1
          have hne2 : torusReflectLeft j₀ h x₂ ≠ torusReflectLeft j₀ h (torusNext j₀ x₂) := by simpa [torusJumpSet] using (Finset.mem_filter.mp hx₂).1
          have hx1_lt : (x₁ j₀).val + 1 < 2 * m := by
            by_contra hnot
            have hxval : (x₁ j₀).val = 2 * m - 1 := by omega
            have hnext_eq : torusNext j₀ x₁ = torusReflect j₀ x₁ := by
              funext k
              by_cases hk : k = j₀
              · subst k; unfold torusNext torusReflect
                rw [Function.update_self, Function.update_self]
                ext; dsimp [ringNext, ringReflect]
                have ha : (x₁ j₀).val + 1 = 2 * m := by omega
                have hb : 2 * m - 1 - (x₁ j₀).val = 0 := by omega
                rw [ha, hb, Nat.mod_self]
              · unfold torusNext torusReflect; rw [Function.update_of_ne hk, Function.update_of_ne hk]
            have hlt' : ((torusReflect j₀ x₁) j₀).val < m := by
              unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
            exact hne1 (by rw [hnext_eq]; simp only [torusReflectLeft, h1, hlt', ↓reduceIte])
          have hx2_lt : (x₂ j₀).val + 1 < 2 * m := by
            by_contra hnot
            have hxval : (x₂ j₀).val = 2 * m - 1 := by omega
            have hnext_eq : torusNext j₀ x₂ = torusReflect j₀ x₂ := by
              funext k
              by_cases hk : k = j₀
              · subst k; unfold torusNext torusReflect
                rw [Function.update_self, Function.update_self]
                ext; dsimp [ringNext, ringReflect]
                have ha : (x₂ j₀).val + 1 = 2 * m := by omega
                have hb : 2 * m - 1 - (x₂ j₀).val = 0 := by omega
                rw [ha, hb, Nat.mod_self]
              · unfold torusNext torusReflect; rw [Function.update_of_ne hk, Function.update_of_ne hk]
            have hlt' : ((torusReflect j₀ x₂) j₀).val < m := by
              unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
            exact hne2 (by rw [hnext_eq]; simp only [torusReflectLeft, h2, hlt', ↓reduceIte])
          funext k
          by_cases hk : k = j₀
          · subst k
            have hv := congrArg Fin.val (congrFun heq j₀)
            dsimp only at hv
            rw [Function.update_self, Function.update_self] at hv
            dsimp at hv
            ext; omega
          · have hk' := congrFun heq k
            dsimp only at hk'
            rwa [Function.update_of_ne hk, Function.update_of_ne hk] at hk'
    -- Right reflection: every jump in `torusJumpSet j₀ (torusReflectRight j₀ h)` comes from an internal right jump
    have hR_bound : (torusJumpSet j₀ (torusReflectRight j₀ h)).card ≤
        2 * ((torusIntR j₀).filter (fun x => h x ≠ h (torusNext j₀ x))).card := by
      rw [← Finset.card_filter_add_card_filter_not
        (s := torusJumpSet j₀ (torusReflectRight j₀ h)) (p := fun x : TorusVertex D m => (x j₀).val < m),
        Nat.two_mul ((torusIntR j₀).filter (fun x => h x ≠ h (torusNext j₀ x))).card]
      apply add_le_add
      · refine Finset.card_le_card_of_injOn
          (fun x => Function.update x j₀ ⟨2 * m - 2 - (x j₀).val, by omega⟩) ?_ ?_
        · intro x hx
          have ⟨hmem, hxlt⟩ := Finset.mem_filter.mp hx
          have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
          have hlt : (x j₀).val + 1 < m := by
            by_contra hnot
            have hxval : (x j₀).val = m - 1 := by omega
            have hnext_eq : torusNext j₀ x = torusReflect j₀ x := by
              funext k
              by_cases hk : k = j₀
              · subst k; unfold torusNext torusReflect
                rw [Function.update_self, Function.update_self]
                ext; dsimp [ringNext, ringReflect]
                have h1 : (x j₀).val + 1 = m := by omega
                have h2 : 2 * m - 1 - (x j₀).val = m := by omega
                rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
              · unfold torusNext torusReflect; rw [Function.update_of_ne hk, Function.update_of_ne hk]
            have hge : ¬ ((torusReflect j₀ x) j₀).val < m := by
              unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
            exact hne (by rw [hnext_eq]; simp only [torusReflectRight, hxlt, hge, ↓reduceIte])
          set y : TorusVertex D m := Function.update x j₀ ⟨2 * m - 2 - (x j₀).val, by omega⟩
          have hy_intR : m ≤ (y j₀).val ∧ (y j₀).val + 1 < 2 * m := by
            dsimp [y]; rw [Function.update_self]; dsimp; omega
          have hnext_y : torusNext j₀ y = torusReflect j₀ x := by
            funext k
            by_cases hk : k = j₀
            · subst k; unfold torusNext torusReflect
              rw [Function.update_self, Function.update_self]
              dsimp [y]; rw [Function.update_self]
              ext; dsimp [ringNext, ringReflect]
              have : 2 * m - 2 - (x j₀).val + 1 = 2 * m - 1 - (x j₀).val := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            · unfold torusNext torusReflect
              rw [Function.update_of_ne hk, Function.update_of_ne hk]
              dsimp [y]; rw [Function.update_of_ne hk]
          have hnext_x_lt : ((torusNext j₀ x) j₀).val < m := by
            unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hrefl_next_x : torusReflect j₀ (torusNext j₀ x) = y := by
            funext k
            by_cases hk : k = j₀
            · subst k; unfold torusReflect torusNext
              rw [Function.update_self, Function.update_self]
              dsimp [y]; rw [Function.update_self]
              ext; dsimp [ringReflect, ringNext]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · unfold torusReflect torusNext
              rw [Function.update_of_ne hk, Function.update_of_ne hk]
              dsimp [y]; rw [Function.update_of_ne hk]
          have h1 : torusReflectRight j₀ h x = h (torusNext j₀ y) := by
            simp only [torusReflectRight, hxlt, ↓reduceIte, hnext_y]
          have h2 : torusReflectRight j₀ h (torusNext j₀ x) = h y := by
            simp only [torusReflectRight, hnext_x_lt, ↓reduceIte, hrefl_next_x]
          rw [h1, h2] at hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_intR⟩, Ne.symm hne⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          funext k
          by_cases hk : k = j₀
          · subst k
            have hv := congrArg Fin.val (congrFun heq j₀)
            dsimp only at hv
            rw [Function.update_self, Function.update_self] at hv
            dsimp at hv
            ext; omega
          · have hk' := congrFun heq k
            dsimp only at hk'
            rwa [Function.update_of_ne hk, Function.update_of_ne hk] at hk'
      · apply Finset.card_le_card
        intro x hx
        have ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
        have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
        have hx_lt : (x j₀).val + 1 < 2 * m := by
          by_contra hnot
          have hxval : (x j₀).val = 2 * m - 1 := by omega
          have hnext_eq : torusNext j₀ x = torusReflect j₀ x := by
            funext k
            by_cases hk : k = j₀
            · subst k; unfold torusNext torusReflect
              rw [Function.update_self, Function.update_self]
              ext; dsimp [ringNext, ringReflect]
              have ha : (x j₀).val + 1 = 2 * m := by omega
              have hb : 2 * m - 1 - (x j₀).val = 0 := by omega
              rw [ha, hb, Nat.mod_self]
            · unfold torusNext torusReflect; rw [Function.update_of_ne hk, Function.update_of_ne hk]
          have hnext_lt : ((torusReflect j₀ x) j₀).val < m := by
            unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
          exact hne (by rw [hnext_eq]; simp only [torusReflectRight, hge, hnext_lt, ↓reduceIte, torusReflect_involutive])
        have h1 : torusReflectRight j₀ h x = h x := by simp [torusReflectRight, hge]
        have hnext_ge : ¬ ((torusNext j₀ x) j₀).val < m := by
          unfold torusNext; rw [Function.update_self]; dsimp [ringNext]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h2 : torusReflectRight j₀ h (torusNext j₀ x) = h (torusNext j₀ x) := by
          simp [torusReflectRight, hnext_ge]
        rw [h1, h2] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, hx_lt⟩⟩, hne⟩
    -- `(torusIntL j₀).filter`, `(torusIntR j₀).filter`, and `{x₀}` are pairwise disjoint subsets of `torusJumpSet j₀ h`
    have hseam_mem : x₀ ∈ torusJumpSet j₀ h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_jump⟩
    have hdisjLR : Disjoint ((torusIntL j₀).filter (fun x => h x ≠ h (torusNext j₀ x)))
        ((torusIntR j₀).filter (fun x => h x ≠ h (torusNext j₀ x))) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      have h1 : (x j₀).val + 1 < m := by simpa [torusIntL] using (Finset.mem_filter.mp hxL).1
      have h2 : m ≤ (x j₀).val ∧ (x j₀).val + 1 < 2 * m := by simpa [torusIntR] using (Finset.mem_filter.mp hxR).1
      omega
    have hnotmem : x₀ ∉
        (torusIntL j₀).filter (fun x => h x ≠ h (torusNext j₀ x)) ∪
        (torusIntR j₀).filter (fun x => h x ≠ h (torusNext j₀ x)) := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hL | hR
      · have h1 : (x₀ j₀).val + 1 < m := by simpa [torusIntL] using (Finset.mem_filter.mp hL).1
        omega
      · have h2 : m ≤ (x₀ j₀).val ∧ (x₀ j₀).val + 1 < 2 * m := by simpa [torusIntR] using (Finset.mem_filter.mp hR).1
        omega
    have hsub : insert x₀
        ((torusIntL j₀).filter (fun x => h x ≠ h (torusNext j₀ x)) ∪
         (torusIntR j₀).filter (fun x => h x ≠ h (torusNext j₀ x))) ⊆ torusJumpSet j₀ h := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hU
      · exact hseam_mem
      · rcases Finset.mem_union.mp hU with hL | hR
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩
    have hcard_le : ((torusIntL j₀).filter (fun x => h x ≠ h (torusNext j₀ x))).card +
        ((torusIntR j₀).filter (fun x => h x ≠ h (torusNext j₀ x))).card + 1 ≤ (torusJumpSet j₀ h).card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisjLR] at h1
      omega
    change (torusJumpSet j₀ (torusReflectLeft j₀ h)).card + (torusJumpSet j₀ (torusReflectRight j₀ h)).card < 2 * (torusJumpSet j₀ h).card
    omega
  -- Prove `≤` for every `j : Fin D`
  have hle_all : ∀ j : Fin D,
      (Finset.univ.filter (fun x : TorusVertex D m =>
        torusReflectLeft j₀ h x ≠ torusReflectLeft j₀ h (torusNext j x))).card +
      (Finset.univ.filter (fun x : TorusVertex D m =>
        torusReflectRight j₀ h x ≠ torusReflectRight j₀ h (torusNext j x))).card ≤
      2 * (Finset.univ.filter (fun x : TorusVertex D m => h x ≠ h (torusNext j x))).card := by
    intro j
    by_cases hj : j ≠ j₀
    · have hL_eq : (torusJumpSet j (torusReflectLeft j₀ h)).card = 2 * ((torusJumpSet j h).filter (fun x => (x j₀).val < m)).card := by
        rw [← Finset.card_filter_add_card_filter_not (s := (torusJumpSet j (torusReflectLeft j₀ h))) (p := fun x => (x j₀).val < m),
          Nat.two_mul ((torusJumpSet j h).filter (fun x => (x j₀).val < m)).card]
        congr 1
        · congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusJumpSet]
          constructor
          · rintro ⟨hne, hx⟩
            have hx' : ((torusNext j x) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hx
            simp only [torusReflectLeft, hx, hx', ↓reduceIte] at hne
            exact ⟨hne, hx⟩
          · rintro ⟨hne, hx⟩
            have hx' : ((torusNext j x) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hx
            exact ⟨by simp only [torusReflectLeft, hx, hx', ↓reduceIte]; exact hne, hx⟩
        · refine Finset.card_bij (fun x _ => torusReflect j₀ x) ?_ ?_ ?_
          · intro x hx
            have ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
            have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
            have hge' : ¬ ((torusNext j x) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hge
            simp only [torusReflectLeft, hge, hge', ↓reduceIte] at hne
            rw [torusNext_torusReflect_ne hj] at hne
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
            unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
          · intro x₁ _ x₂ _ heq
            have := congrArg (torusReflect j₀) heq
            rwa [torusReflect_involutive, torusReflect_involutive] at this
          · intro y hy
            have ⟨hmem, hylt⟩ := Finset.mem_filter.mp hy
            have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
            have hge : ¬ ((torusReflect j₀ y) j₀).val < m := by
              unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
            have hge' : ¬ ((torusNext j (torusReflect j₀ y)) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hge
            refine ⟨torusReflect j₀ y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hge⟩,
              torusReflect_involutive j₀ y⟩
            simp only [torusReflectLeft, hge, hge', ↓reduceIte, torusReflect_involutive]
            rw [← torusNext_torusReflect_ne hj, torusReflect_involutive]
            exact hne
      have hR_eq : (torusJumpSet j (torusReflectRight j₀ h)).card = 2 * ((torusJumpSet j h).filter (fun x => ¬ (x j₀).val < m)).card := by
        clear hL_eq
        rw [← Finset.card_filter_add_card_filter_not (s := (torusJumpSet j (torusReflectRight j₀ h))) (p := fun x => (x j₀).val < m),
          Nat.two_mul ((torusJumpSet j h).filter (fun x => ¬ (x j₀).val < m)).card, add_comm]
        congr 1
        · congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusJumpSet]
          constructor
          · rintro ⟨hne, hge⟩
            have hge' : ¬ ((torusNext j x) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hge
            simp only [torusReflectRight, hge, hge', ↓reduceIte] at hne
            exact ⟨hne, hge⟩
          · rintro ⟨hne, hge⟩
            have hge' : ¬ ((torusNext j x) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hge
            exact ⟨by simp only [torusReflectRight, hge, hge', ↓reduceIte]; exact hne, hge⟩
        · refine Finset.card_bij (fun x _ => torusReflect j₀ x) ?_ ?_ ?_
          · intro x hx
            have ⟨hmem, hxlt⟩ := Finset.mem_filter.mp hx
            have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
            have hxlt' : ((torusNext j x) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hxlt
            simp only [torusReflectRight, hxlt, hxlt', ↓reduceIte] at hne
            rw [torusNext_torusReflect_ne hj] at hne
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
            unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
          · intro x₁ _ x₂ _ heq
            have := congrArg (torusReflect j₀) heq
            rwa [torusReflect_involutive, torusReflect_involutive] at this
          · intro y hy
            have ⟨hmem, hyge⟩ := Finset.mem_filter.mp hy
            have hne := (mem_torusJumpSet_iff _ _ _).mp hmem
            have hxlt : ((torusReflect j₀ y) j₀).val < m := by
              unfold torusReflect; rw [Function.update_self]; dsimp [ringReflect]; omega
            have hxlt' : ((torusNext j (torusReflect j₀ y)) j₀).val < m := by
              unfold torusNext; rw [Function.update_of_ne (Ne.symm hj)]; exact hxlt
            refine ⟨torusReflect j₀ y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxlt⟩,
              torusReflect_involutive j₀ y⟩
            simp only [torusReflectRight, hxlt, hxlt', ↓reduceIte, torusReflect_involutive]
            rw [← torusNext_torusReflect_ne hj, torusReflect_involutive]
            exact hne
      have hspJ := Finset.card_filter_add_card_filter_not (s := torusJumpSet j h) (p := fun x => (x j₀).val < m)
      change (torusJumpSet j (torusReflectLeft j₀ h)).card + (torusJumpSet j (torusReflectRight j₀ h)).card ≤ 2 * (torusJumpSet j h).card
      linarith
    · push_neg at hj; subst hj
      exact hlt_j0.le
  exact Finset.sum_lt_sum (fun j _ => hle_all j) ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩

/-- Helper prefix vertex agreeing with `x` on coordinates `< k` and `0` on coordinates `≥ k`. -/
def prefixVertex {D m : ℕ} (hm : 1 ≤ m) (x : TorusVertex D m) (k : ℕ) : TorusVertex D m :=
  fun j => if j.val < k then x j else ⟨0, by omega⟩

lemma prefixVertex_zero {D m : ℕ} (hm : 1 ≤ m) (x : TorusVertex D m) :
    prefixVertex hm x 0 = fun _ => ⟨0, by omega⟩ := by
  funext j; simp [prefixVertex]

lemma prefixVertex_eq_self {D m : ℕ} (hm : 1 ≤ m) (x : TorusVertex D m) :
    prefixVertex hm x D = x := by
  funext j; simp [prefixVertex, j.isLt]

lemma prefixVertex_succ {D m : ℕ} (hm : 1 ≤ m) (x : TorusVertex D m) {k : ℕ} (hk : k < D) :
    prefixVertex hm x (k + 1) = Function.update (prefixVertex hm x k) ⟨k, hk⟩ (x ⟨k, hk⟩) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj; simp [prefixVertex]
  · rw [Function.update_of_ne hj]
    have hval : j.val ≠ k := fun h => hj (Fin.ext h)
    unfold prefixVertex
    by_cases hlt : j.val < k
    · have hlt' : j.val < k + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ j.val < k + 1 := by omega
      simp [hlt, hlt']

/-- Continuity of `torusZ D m N β ρ φ : (TorusVertex D m → Fin N → ℝ) → ℝ`. -/
lemma continuous_torusZ {S : Type*} [Fintype S] (D m N : ℕ) (β : ℝ)
    (ρ : S → ℝ) (φ : S → Fin N → ℝ) :
    Continuous (torusZ D m N β ρ φ) := by
  unfold torusZ
  fun_prop

/-- **Existence of a global maximizer of `torusZ D m N β ρ φ`** on `TorusVertex D m → Fin N → ℝ`
    when `m ≥ 1`, `β > 0`, `ρ ≥ 0`, `∑ ρ > 0`. -/
theorem torusZ_exists_global_max {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s) :
    ∃ hMax : TorusVertex D m → Fin N → ℝ,
      ∀ h : TorusVertex D m → Fin N → ℝ, torusZ D m N β ρ φ h ≤ torusZ D m N β ρ φ hMax := by
  -- Step 1: `torusZ 0 > 0`
  have hZ0_pos : 0 < torusZ D m N β ρ φ 0 := by
    unfold torusZ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
      by_contra hall
      push_neg at hall
      have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
      linarith
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
      ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
  -- Step 2: Uniform bound `Mφ := ∑ s, ∑ a, |φ s a| ≥ 0` and `Mtot > 0`
  set Mφ : ℝ := ∑ s : S, ∑ a : Fin N, |φ s a|
  have hMφ_nonneg : 0 ≤ Mφ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMφ : ∀ (s : S) (a : Fin N), |φ s a| ≤ Mφ := by
    intro s a
    have h1 : |φ s a| ≤ ∑ b : Fin N, |φ s b| :=
      Finset.single_le_sum (f := fun b => |φ s b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : (∑ b : Fin N, |φ s b|) ≤ Mφ :=
      Finset.single_le_sum (f := fun t => ∑ b : Fin N, |φ t b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    linarith
  set Mtot : ℝ := ∑ σ : TorusVertex D m → S, ∏ x : TorusVertex D m, ρ (σ x)
  have hMtot_pos : 0 < Mtot := by
    have hprod_eq : Mtot = (∑ s : S, ρ s) ^ (Fintype.card (TorusVertex D m)) := by
      dsimp [Mtot]
      rw [← Fintype.prod_sum]
      simp [Finset.prod_const, Finset.card_univ]
    rw [hprod_eq]
    exact pow_pos hρ_pos _
  -- Step 3: Threshold `E > 0` with `Mtot * exp(-(β/2) E²) ≤ Z(0)`
  set E : ℝ := Real.sqrt (2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β) + 1
  have hE_pos : 0 < E := by positivity
  have hE_sq : 2 * Real.log (Mtot / torusZ D m N β ρ φ 0) / β ≤ E ^ 2 := by
    have h1 : 0 ≤ 2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β := by positivity
    have hsq : Real.sqrt (2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β) ^ 2 =
        2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β := Real.sq_sqrt h1
    have hle : Real.sqrt (2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β) ≤ E := by
      dsimp [E]; linarith
    have hle2 : 2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β ≤ E ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β)]
    have hmax : Real.log (Mtot / torusZ D m N β ρ φ 0) ≤
        max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) := le_max_right _ _
    have h3 : 2 * Real.log (Mtot / torusZ D m N β ρ φ 0) / β ≤
        2 * max 0 (Real.log (Mtot / torusZ D m N β ρ φ 0)) / β :=
      div_le_div_of_nonneg_right (by linarith) hβ.le
    linarith
  have hdecay : Mtot * Real.exp (-(β / 2) * E ^ 2) ≤ torusZ D m N β ρ φ 0 := by
    have hexp_le : -(β / 2) * E ^ 2 ≤ -Real.log (Mtot / torusZ D m N β ρ φ 0) := by
      have h1 := (div_le_iff₀ hβ).mp hE_sq
      linarith
    calc Mtot * Real.exp (-(β / 2) * E ^ 2)
        ≤ Mtot * Real.exp (-Real.log (Mtot / torusZ D m N β ρ φ 0)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hMtot_pos.le
      _ = Mtot * (Mtot / torusZ D m N β ρ φ 0)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hMtot_pos hZ0_pos)]
      _ = torusZ D m N β ρ φ 0 := by field_simp [hMtot_pos.ne', hZ0_pos.ne']
  -- Step 4: Compact ball of radius `R = D * (2 * m) * (2 * Mφ + E)`
  set C : ℝ := 2 * Mφ + E
  have hC_nonneg : 0 ≤ C := by dsimp [C]; linarith
  set R : ℝ := (D : ℝ) * (2 * m : ℝ) * C
  have hR_nonneg : 0 ≤ R := by positivity
  have hK_compact : IsCompact (Metric.closedBall (0 : TorusVertex D m → Fin N → ℝ) R) :=
    isCompact_closedBall 0 R
  have h0_mem : (0 : TorusVertex D m → Fin N → ℝ) ∈ Metric.closedBall (0 : TorusVertex D m → Fin N → ℝ) R :=
    Metric.mem_closedBall_self hR_nonneg
  obtain ⟨hMax, _, hMax_isMax⟩ :=
    hK_compact.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_torusZ D m N β ρ φ).continuousOn
  refine ⟨hMax, fun h => ?_⟩
  let origin : TorusVertex D m := fun _ => ⟨0, by omega⟩
  let h' : TorusVertex D m → Fin N → ℝ := fun x a => h x a + (-h origin a)
  have hZ_eq : torusZ D m N β ρ φ h' = torusZ D m N β ρ φ h := torusZ_add_const D m N β ρ φ h _
  rw [← hZ_eq]
  by_cases hbig : ∃ (j : Fin D) (x : TorusVertex D m) (a : Fin N), C ≤ |h' x a - h' (torusNext j x) a|
  · rcases hbig with ⟨j₀, x₀, a₀, hx₀⟩
    have hZ_le_Z0 : torusZ D m N β ρ φ h' ≤ torusZ D m N β ρ φ 0 := by
      have hterm : ∀ σ : TorusVertex D m → S,
          (∏ x : TorusVertex D m, ρ (σ x)) *
            Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
              (φ (σ x) a - φ (σ (torusNext j x)) a - (h' x a - h' (torusNext j x) a)) ^ 2) ≤
          (∏ x : TorusVertex D m, ρ (σ x)) * Real.exp (-(β / 2) * E ^ 2) := by
        intro σ
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => hρ _))
        apply Real.exp_le_exp.mpr
        have hsingle : E ^ 2 ≤
            (φ (σ x₀) a₀ - φ (σ (torusNext j₀ x₀)) a₀ - (h' x₀ a₀ - h' (torusNext j₀ x₀) a₀)) ^ 2 := by
          have habs : E ≤ |φ (σ x₀) a₀ - φ (σ (torusNext j₀ x₀)) a₀ - (h' x₀ a₀ - h' (torusNext j₀ x₀) a₀)| := by
            have h1 : |φ (σ x₀) a₀ - φ (σ (torusNext j₀ x₀)) a₀| ≤ 2 * Mφ := by
              calc |φ (σ x₀) a₀ - φ (σ (torusNext j₀ x₀)) a₀|
                  ≤ |φ (σ x₀) a₀| + |φ (σ (torusNext j₀ x₀)) a₀| := abs_sub _ _
                _ ≤ Mφ + Mφ := add_le_add (hMφ _ _) (hMφ _ _)
                _ = 2 * Mφ := by ring
            have htri := abs_sub_abs_le_abs_sub
              (h' x₀ a₀ - h' (torusNext j₀ x₀) a₀) (φ (σ x₀) a₀ - φ (σ (torusNext j₀ x₀)) a₀)
            rw [abs_sub_comm (h' x₀ a₀ - h' (torusNext j₀ x₀) a₀)
              (φ (σ x₀) a₀ - φ (σ (torusNext j₀ x₀)) a₀)] at htri
            dsimp [C] at hx₀
            linarith
          have hmul := mul_self_le_mul_self hE_pos.le habs
          rwa [← sq, ← sq, sq_abs] at hmul
        have hsum_a : E ^ 2 ≤ ∑ a : Fin N,
            (φ (σ x₀) a - φ (σ (torusNext j₀ x₀)) a - (h' x₀ a - h' (torusNext j₀ x₀) a)) ^ 2 :=
          le_trans hsingle (Finset.single_le_sum
            (f := fun a : Fin N =>
              (φ (σ x₀) a - φ (σ (torusNext j₀ x₀)) a - (h' x₀ a - h' (torusNext j₀ x₀) a)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀))
        have hsum_x : E ^ 2 ≤ ∑ x : TorusVertex D m, ∑ a : Fin N,
            (φ (σ x) a - φ (σ (torusNext j₀ x)) a - (h' x a - h' (torusNext j₀ x) a)) ^ 2 :=
          le_trans hsum_a (Finset.single_le_sum
            (f := fun x : TorusVertex D m => ∑ a : Fin N,
              (φ (σ x) a - φ (σ (torusNext j₀ x)) a - (h' x a - h' (torusNext j₀ x) a)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x₀))
        have hsum_j : E ^ 2 ≤ ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
            (φ (σ x) a - φ (σ (torusNext j x)) a - (h' x a - h' (torusNext j x) a)) ^ 2 :=
          le_trans hsum_x (Finset.single_le_sum
            (f := fun j : Fin D => ∑ x : TorusVertex D m, ∑ a : Fin N,
              (φ (σ x) a - φ (σ (torusNext j x)) a - (h' x a - h' (torusNext j x) a)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ j₀))
        exact mul_le_mul_of_nonpos_left hsum_j (by linarith : -(β / 2) ≤ 0)
      calc torusZ D m N β ρ φ h'
          ≤ ∑ σ : TorusVertex D m → S, (∏ x : TorusVertex D m, ρ (σ x)) * Real.exp (-(β / 2) * E ^ 2) :=
            Finset.sum_le_sum (fun σ _ => hterm σ)
        _ = Mtot * Real.exp (-(β / 2) * E ^ 2) := by rw [← Finset.sum_mul]
        _ ≤ torusZ D m N β ρ φ 0 := hdecay
    exact le_trans hZ_le_Z0 (hMax_isMax h0_mem)
  · push_neg at hbig
    -- Every coordinate edge jump is `< C`, and `h' origin a = 0`, so `h' ∈ closedBall 0 R`
    have hmem : h' ∈ Metric.closedBall (0 : TorusVertex D m → Fin N → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
      intro x
      rw [pi_norm_le_iff_of_nonneg hR_nonneg]
      intro a
      rw [Real.norm_eq_abs]
      -- Induction on `k ≤ D` for `prefixVertex hm x k`
      suffices ∀ (k : ℕ), k ≤ D → |h' (prefixVertex hm x k) a| ≤ (k : ℝ) * (2 * m : ℝ) * C by
        simpa [prefixVertex_eq_self] using this D le_rfl
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : h' (prefixVertex hm x 0) a = 0 := by
          rw [prefixVertex_zero]; simp [h', origin]
        rw [h0, abs_zero]; simp
      | succ k ih =>
        intro hkD
        have hk : k < D := by omega
        rw [prefixVertex_succ hm x hk]
        -- Inner induction along coordinate `j_k = ⟨k, hk⟩` from `0` to `(x ⟨k, hk⟩).val`
        have hcoord : ∀ (n : ℕ) (hn : n < 2 * m),
            |h' (Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n, hn⟩) a| ≤
              |h' (prefixVertex hm x k) a| + (n : ℝ) * C := by
          intro n
          induction n with
          | zero =>
            intro hn
            have heq : Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨0, hn⟩ = prefixVertex hm x k := by
              funext j
              by_cases hj : j = ⟨k, hk⟩
              · subst hj; rw [Function.update_self]; simp [prefixVertex]
              · rw [Function.update_of_ne hj]
            rw [heq]; simp
          | succ n ihn =>
            intro hn
            have hn' : n < 2 * m := by omega
            set v : TorusVertex D m := Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n, hn'⟩
            have hnext_v : torusNext ⟨k, hk⟩ v =
                Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n + 1, hn⟩ := by
              unfold torusNext
              dsimp [v]
              rw [Function.update_self, Function.update_idem]
              refine congrArg (Function.update (prefixVertex hm x k) ⟨k, hk⟩) (Fin.ext ?_); dsimp [ringNext]; exact Nat.mod_eq_of_lt hn
            have hstep := (hbig ⟨k, hk⟩ v a).le
            rw [hnext_v] at hstep
            have hprev := ihn hn'
            have htri : |h' (Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n + 1, hn⟩) a| ≤
                |h' v a| + |h' v a - h' (Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n + 1, hn⟩) a| := by
              have hrew : h' (Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n + 1, hn⟩) a =
                  h' v a - (h' v a - h' (Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n + 1, hn⟩) a) := by ring
              conv_lhs => rw [hrew]
              exact abs_sub _ _
            push_cast
            linarith
        have h1 := hcoord (x ⟨k, hk⟩).val (x ⟨k, hk⟩).isLt
        have h2 : ((x ⟨k, hk⟩).val : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (x ⟨k, hk⟩).isLt.le
        have h3 : ((x ⟨k, hk⟩).val : ℝ) * C ≤ (2 * m : ℝ) * C := mul_le_mul_of_nonneg_right h2 hC_nonneg
        have h4 := ih (by omega)
        push_cast
        linarith
    exact hMax_isMax hmem

/-- **Fröhlich–Simon–Spencer (1976) Theorem 2.1 (Multi-Dimensional Vector Gaussian Domination)**:
    on the `D`-dimensional even torus `𝕋_{2m}^D` (`m ≥ 1`), for any `N`-component vector spin
    observable `φ : S → Fin N → ℝ`, `β > 0`, nonnegative single-site weight `ρ` with `∑ ρ > 0`,
    and ANY vector-valued external source `h : TorusVertex D m → Fin N → ℝ`:
      `torusZ D m N β ρ φ h ≤ torusZ D m N β ρ φ 0`. -/
theorem fss76_gaussian_domination_torus {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (h : TorusVertex D m → Fin N → ℝ) :
    torusZ D m N β ρ φ h ≤ torusZ D m N β ρ φ 0 := by
  classical
  obtain ⟨hMax, hMax_glob⟩ := torusZ_exists_global_max D m N hm hβ ρ φ hρ hρ_pos
  set M := torusZ D m N β ρ φ hMax
  have hZ0_pos : 0 < torusZ D m N β ρ φ 0 := by
    unfold torusZ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
      by_contra hall
      push_neg at hall
      have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
      linarith
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
      ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hZ0_pos (hMax_glob 0)
  have hex_k : ∃ k : ℕ, ∃ g : TorusVertex D m → Fin N → ℝ,
      torusZ D m N β ρ φ g = M ∧ torusJumpCount g = k :=
    ⟨torusJumpCount hMax, hMax, rfl, rfl⟩
  let kMin := Nat.find hex_k
  obtain ⟨g, hg_max, hg_k⟩ := Nat.find_spec hex_k
  have hkMin_zero : kMin = 0 := by
    by_contra hkpos
    have hpos : 0 < torusJumpCount g := by omega
    unfold torusJumpCount at hpos
    obtain ⟨j₀, _, hj₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hnonempty : (Finset.univ.filter (fun x : TorusVertex D m => g x ≠ g (torusNext j₀ x))).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hj₀_pos)
    rcases hnonempty with ⟨x₀, hx₀⟩
    have hx₀_ne : g x₀ ≠ g (torusNext j₀ x₀) := (Finset.mem_filter.mp hx₀).2
    -- Shift `g` along direction `j₀` by `s = (x₀ j₀).val + 1` so the jump lands on seam `y₀`
    let s : ℕ := (x₀ j₀).val + 1
    let g' : TorusVertex D m → Fin N → ℝ := fun x => g (torusShift j₀ s x)
    have hg'_max : torusZ D m N β ρ φ g' = M := by
      rw [torusZ_shift_invariant, hg_max]
    have hg'_k : torusJumpCount g' = kMin := by
      rw [torusJumpCount_shift, hg_k]
    let y₀ : TorusVertex D m := Function.update x₀ j₀ ⟨2 * m - 1, by omega⟩
    have hy₀_seam : (y₀ j₀).val = 2 * m - 1 := by
      dsimp [y₀]; rw [Function.update_self]
    have hy₀_jump : g' y₀ ≠ g' (torusNext j₀ y₀) := by
      have h1 : torusShift j₀ s y₀ = x₀ := by
        funext k
        by_cases hk : k = j₀
        · subst k
          unfold torusShift; dsimp [y₀]
          rw [Function.update_self, Function.update_self]
          ext; dsimp [ringShift, s]
          have hx := (x₀ j₀).isLt
          have : 2 * m - 1 + ((x₀ j₀).val + 1) = (x₀ j₀).val + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · unfold torusShift; dsimp [y₀]
          rw [Function.update_of_ne hk, Function.update_of_ne hk]
      have h2 : torusShift j₀ s (torusNext j₀ y₀) = torusNext j₀ x₀ := by
        rw [torusNext_torusShift, h1]
      dsimp [g']
      rw [h1, h2]
      exact hx₀_ne
    have hrefl := torusZ_reflection_ineq D m N hm j₀ β hβ.le ρ φ g'
    rw [hg'_max] at hrefl
    have hL_le : torusZ D m N β ρ φ (torusReflectLeft j₀ g') ≤ M := hMax_glob _
    have hR_le : torusZ D m N β ρ φ (torusReflectRight j₀ g') ≤ M := hMax_glob _
    have hL_nonneg : 0 ≤ torusZ D m N β ρ φ (torusReflectLeft j₀ g') := by
      unfold torusZ
      exact Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le
    have hR_nonneg : 0 ≤ torusZ D m N β ρ φ (torusReflectRight j₀ g') := by
      unfold torusZ
      exact Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le
    have hL_eq : torusZ D m N β ρ φ (torusReflectLeft j₀ g') = M := by nlinarith
    have hR_eq : torusZ D m N β ρ φ (torusReflectRight j₀ g') = M := by nlinarith
    have hlt := torusJumpCount_reflect_sum_lt hm j₀ g' y₀ hy₀_seam hy₀_jump
    rw [hg'_k] at hlt
    have hmin_lt : torusJumpCount (torusReflectLeft j₀ g') < kMin ∨
        torusJumpCount (torusReflectRight j₀ g') < kMin := by omega
    rcases hmin_lt with hL_lt | hR_lt
    · exact Nat.find_min hex_k hL_lt ⟨torusReflectLeft j₀ g', hL_eq, rfl⟩
    · exact Nat.find_min hex_k hR_lt ⟨torusReflectRight j₀ g', hR_eq, rfl⟩
  -- Since `torusJumpCount g = 0`, `g` is constant across the whole `D`-dimensional torus
  let origin : TorusVertex D m := fun _ => ⟨0, by omega⟩
  have hg_const : ∀ x : TorusVertex D m, g x = g origin := by
    have hzero : torusJumpCount g = 0 := by rw [hg_k]; exact hkMin_zero
    have hnojump : ∀ (j : Fin D) (x : TorusVertex D m), g x = g (torusNext j x) := by
      intro j x
      by_contra hne
      have hmem : x ∈ Finset.univ.filter (fun y : TorusVertex D m => g y ≠ g (torusNext j y)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos_j : 0 < (Finset.univ.filter (fun y : TorusVertex D m => g y ≠ g (torusNext j y))).card :=
        Finset.card_pos.mpr ⟨x, hmem⟩
      have hle : (Finset.univ.filter (fun y : TorusVertex D m => g y ≠ g (torusNext j y))).card ≤
          torusJumpCount g :=
        Finset.single_le_sum (f := fun i : Fin D =>
          (Finset.univ.filter (fun y : TorusVertex D m => g y ≠ g (torusNext i y))).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    intro x
    suffices ∀ (k : ℕ), k ≤ D → g (prefixVertex hm x k) = g origin by
      simpa [prefixVertex_eq_self] using this D le_rfl
    intro k
    induction k with
    | zero => intro _; rw [prefixVertex_zero]
    | succ k ih =>
      intro hkD
      have hk : k < D := by omega
      rw [prefixVertex_succ hm x hk]
      have hcoord : ∀ (n : ℕ) (hn : n < 2 * m),
          g (Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n, hn⟩) = g (prefixVertex hm x k) := by
        intro n
        induction n with
        | zero =>
          intro hn
          have heq : Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨0, hn⟩ = prefixVertex hm x k := by
            funext j
            by_cases hj : j = ⟨k, hk⟩
            · subst hj; rw [Function.update_self]; simp [prefixVertex]
            · rw [Function.update_of_ne hj]
          rw [heq]
        | succ n ihn =>
          intro hn
          have hn' : n < 2 * m := by omega
          set v : TorusVertex D m := Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n, hn'⟩
          have hnext_v : torusNext ⟨k, hk⟩ v =
              Function.update (prefixVertex hm x k) ⟨k, hk⟩ ⟨n + 1, hn⟩ := by
            unfold torusNext; dsimp [v]
            rw [Function.update_self, Function.update_idem]
            refine congrArg (Function.update (prefixVertex hm x k) ⟨k, hk⟩) (Fin.ext ?_); dsimp [ringNext]; exact Nat.mod_eq_of_lt hn
          rw [← hnext_v, ← hnojump ⟨k, hk⟩ v, ihn hn']
      rw [hcoord (x ⟨k, hk⟩).val (x ⟨k, hk⟩).isLt, ih (by omega)]
  have hZg_eq_Z0 : torusZ D m N β ρ φ g = torusZ D m N β ρ φ 0 := by
    have hfun : g = fun x a => (0 : TorusVertex D m → Fin N → ℝ) x a + g origin a := by
      funext x a; simp [hg_const x]
    rw [hfun]
    exact torusZ_add_const D m N β ρ φ 0 (g origin)
  calc torusZ D m N β ρ φ h ≤ M := hMax_glob h
    _ = torusZ D m N β ρ φ g := hg_max.symm
    _ = torusZ D m N β ρ φ 0 := hZg_eq_Z0

end TorusGaussianDominationProof

/-! ### Part 4: `D`-Dim Discrete Green's Identity, MGF Bound & Infrared Variance Bound -/

section TorusInfraredBound

/-- Discrete `D`-dimensional torus negative Laplacian:
    `(-Δ h)(x, a) = ∑ j : Fin D, (2 * h x a - h (torusNext j x) a - h (torusPrev j x) a)`. -/
def torusNegLaplacian (D m N : ℕ) (h : TorusVertex D m → Fin N → ℝ)
    (x : TorusVertex D m) (a : Fin N) : ℝ :=
  ∑ j : Fin D, (2 * h x a - h (torusNext j x) a - h (torusPrev j x) a)

/-- **`D`-dimensional discrete summation by parts (Green's identity) on `𝕋_{2m}^D`**:
    `∑ j, ∑ x, ∑ a, (u x a - u (x + e_j) a) * (v x a - v (x + e_j) a) = ∑ x, ∑ a, u x a * (-Δ v) x a`. -/
theorem torus_summation_by_parts (D m N : ℕ) (u v : TorusVertex D m → Fin N → ℝ) :
    ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (u x a - u (torusNext j x) a) * (v x a - v (torusNext j x) a) =
      ∑ x : TorusVertex D m, ∑ a : Fin N, u x a * torusNegLaplacian D m N v x a := by
  have hdir : ∀ j : Fin D,
      ∑ x : TorusVertex D m, ∑ a : Fin N,
        (u x a - u (torusNext j x) a) * (v x a - v (torusNext j x) a) =
      ∑ x : TorusVertex D m, ∑ a : Fin N,
        u x a * (2 * v x a - v (torusNext j x) a - v (torusPrev j x) a) := by
    intro j
    have hexpand : ∀ (x : TorusVertex D m) (a : Fin N),
        (u x a - u (torusNext j x) a) * (v x a - v (torusNext j x) a) =
        (u x a * v x a - u x a * v (torusNext j x) a) +
        (u (torusNext j x) a * v (torusNext j x) a - u (torusNext j x) a * v x a) := by
      intro x a; ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    have hshift :
        ∑ x : TorusVertex D m, ∑ a : Fin N,
          (u (torusNext j x) a * v (torusNext j x) a - u (torusNext j x) a * v x a) =
        ∑ x : TorusVertex D m, ∑ a : Fin N,
          (u x a * v x a - u x a * v (torusPrev j x) a) := by
      refine Fintype.sum_equiv (torusNextEquiv j) _ _ fun x => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      change u (torusNext j x) a * v (torusNext j x) a - u (torusNext j x) a * v x a =
        u (torusNext j x) a * v (torusNext j x) a - u (torusNext j x) a * v (torusPrev j (torusNext j x)) a
      rw [torusPrev_torusNext]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hdir]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold torusNegLaplacian
  rw [Finset.mul_sum]

/-- The zero-field finite-volume Gibbs probability distribution on `𝕋_{2m}^D` as a `FinDist`. -/
noncomputable def torusGibbsDist {S : Type*} [Fintype S] (D m N : ℕ)
    (β : ℝ) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s) :
    FinDist (TorusVertex D m → S) where
  p σ :=
    ((∏ x : TorusVertex D m, ρ (σ x)) *
      Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2)) /
    torusZ D m N β ρ φ 0
  nonneg σ := by
    have hZ0_pos : 0 < torusZ D m N β ρ φ 0 := by
      unfold torusZ
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
        by_contra hall
        push_neg at hall
        have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
        linarith
      refine Finset.sum_pos' (fun τ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
        ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
    exact div_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le) hZ0_pos.le
  sum_eq_one := by
    have hZ0_pos : 0 < torusZ D m N β ρ φ 0 := by
      unfold torusZ
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
        by_contra hall
        push_neg at hall
        have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
        linarith
      refine Finset.sum_pos' (fun τ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
        ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
    rw [← Finset.sum_div]
    have hnum : (∑ σ : TorusVertex D m → S,
        (∏ x : TorusVertex D m, ρ (σ x)) *
          Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
            (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2)) = torusZ D m N β ρ φ 0 := by
      unfold torusZ
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine congrArg ((∏ x : TorusVertex D m, ρ (σ x)) * ·) ?_
      refine congrArg Real.exp ?_
      refine congrArg (-(β / 2) * ·) ?_
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [hnum, div_self hZ0_pos.ne']

/-- **Exact `D`-Dimensional Vector MGF Form of [FSS76, Theorem 2.1]**:
    `E_0[exp(β ⟨φ(σ), (-Δ) h⟩)] ≤ exp((β / 2) ‖∇h‖₂²)`. -/
theorem fss76_mgf_bound_torus {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (h : TorusVertex D m → Fin N → ℝ) :
    (torusGibbsDist D m N β ρ φ hρ hρ_pos).expect
      (fun σ => Real.exp (β * ∑ x : TorusVertex D m, ∑ a : Fin N,
        φ (σ x) a * torusNegLaplacian D m N h x a)) ≤
    Real.exp ((β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
      (h x a - h (torusNext j x) a) ^ 2) := by
  have hdom := fss76_gaussian_domination_torus D m N hm hβ ρ φ hρ hρ_pos h
  have hZ0_pos : 0 < torusZ D m N β ρ φ 0 := by
    unfold torusZ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
      by_contra hall
      push_neg at hall
      have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
      linarith
    refine Finset.sum_pos' (fun τ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
      ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
  have hfactor :
      torusZ D m N β ρ φ h =
      Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (h x a - h (torusNext j x) a) ^ 2) *
      ∑ σ : TorusVertex D m → S,
        ((∏ x : TorusVertex D m, ρ (σ x)) *
          Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
            (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2)) *
        Real.exp (β * ∑ x : TorusVertex D m, ∑ a : Fin N,
          φ (σ x) a * torusNegLaplacian D m N h x a) := by
    unfold torusZ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hexp_eq :
        Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
          (φ (σ x) a - φ (σ (torusNext j x)) a - (h x a - h (torusNext j x) a)) ^ 2) =
        Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
          (h x a - h (torusNext j x) a) ^ 2) *
        Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
          (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2) *
        Real.exp (β * ∑ x : TorusVertex D m, ∑ a : Fin N,
          φ (σ x) a * torusNegLaplacian D m N h x a) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsq : ∀ (j : Fin D) (x : TorusVertex D m) (a : Fin N),
          (φ (σ x) a - φ (σ (torusNext j x)) a - (h x a - h (torusNext j x) a)) ^ 2 =
          (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2 -
          2 * ((φ (σ x) a - φ (σ (torusNext j x)) a) * (h x a - h (torusNext j x) a)) +
          (h x a - h (torusNext j x) a) ^ 2 := by
        intro j x a; ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [torus_summation_by_parts D m N (fun x a => φ (σ x) a) h]
      ring
    rw [hexp_eq]
    ring
  rw [hfactor] at hdom
  unfold FinDist.expect torusGibbsDist
  dsimp only
  have hdiv_sum :
      (∑ σ : TorusVertex D m → S,
        ((∏ x : TorusVertex D m, ρ (σ x)) *
          Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
            (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2) /
          torusZ D m N β ρ φ 0) *
        Real.exp (β * ∑ x : TorusVertex D m, ∑ a : Fin N,
          φ (σ x) a * torusNegLaplacian D m N h x a)) =
      (∑ σ : TorusVertex D m → S,
        ((∏ x : TorusVertex D m, ρ (σ x)) *
          Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
            (φ (σ x) a - φ (σ (torusNext j x)) a) ^ 2)) *
        Real.exp (β * ∑ x : TorusVertex D m, ∑ a : Fin N,
          φ (σ x) a * torusNegLaplacian D m N h x a)) /
      torusZ D m N β ρ φ 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hdiv_sum, div_le_iff₀ hZ0_pos]
  have hexp_pos : 0 < Real.exp ((β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
      (h x a - h (torusNext j x) a) ^ 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hdom hexp_pos.le
  have hcancel :
      Real.exp ((β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (h x a - h (torusNext j x) a) ^ 2) *
      Real.exp (-(β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
        (h x a - h (torusNext j x) a) ^ 2) = 1 := by
    rw [← Real.exp_add]
    have : (β / 2) * (∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
          (h x a - h (torusNext j x) a) ^ 2) +
        -(β / 2) * (∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
          (h x a - h (torusNext j x) a) ^ 2) = 0 := by ring
    rw [this, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith

/-- Full vector translation on `𝕋_{2m}^D`: `(torusTranslate v x) j = ringShift m (v j).val (x j)`. -/
def torusTranslate {D m : ℕ} (v x : TorusVertex D m) : TorusVertex D m :=
  fun j => ringShift m (v j).val (x j)

/-- `torusTranslate v` as an equivalence on `TorusVertex D m`. -/
def torusTranslateEquiv {D m : ℕ} (v : TorusVertex D m) : TorusVertex D m ≃ TorusVertex D m where
  toFun := torusTranslate v
  invFun := fun x j => (ringShiftEquiv m (v j).val).symm (x j)
  left_inv x := funext fun j => (ringShiftEquiv m (v j).val).symm_apply_apply (x j)
  right_inv x := funext fun j => (ringShiftEquiv m (v j).val).apply_symm_apply (x j)

lemma torusNext_torusTranslate {D m : ℕ} (v : TorusVertex D m) (j : Fin D) (x : TorusVertex D m) :
    torusTranslate v (torusNext j x) = torusNext j (torusTranslate v x) := by
  funext k
  by_cases hk : k = j
  · subst k
    unfold torusTranslate torusNext
    rw [Function.update_self, Function.update_self, ringNext_ringShift]
  · unfold torusTranslate torusNext
    rw [Function.update_of_ne hk, Function.update_of_ne hk]

/-- Translation invariance of single-site expectation under `torusGibbsDist`. -/
lemma torusGibbsDist_expect_site_const {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m)
    (β : ℝ) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (x : TorusVertex D m) (a : Fin N) :
    (torusGibbsDist D m N β ρ φ hρ hρ_pos).expect (fun σ => φ (σ x) a) =
      (torusGibbsDist D m N β ρ φ hρ hρ_pos).expect (fun σ => φ (σ (fun _ => ⟨0, by omega⟩)) a) := by
  unfold FinDist.expect torusGibbsDist
  dsimp only
  let eConf : (TorusVertex D m → S) ≃ (TorusVertex D m → S) :=
    Equiv.arrowCongr (torusTranslateEquiv x) (Equiv.refl S)
  refine (Fintype.sum_equiv eConf _ _ fun σ => ?_).symm
  have heConf : ∀ y, (eConf σ) (torusTranslate x y) = σ y := by
    intro y
    change σ ((torusTranslateEquiv x).symm ((torusTranslateEquiv x) y)) = σ y
    rw [(torusTranslateEquiv x).symm_apply_apply]
  have hprod : ∏ y : TorusVertex D m, ρ (σ y) = ∏ y : TorusVertex D m, ρ ((eConf σ) y) := by
    refine Fintype.prod_equiv (torusTranslateEquiv x) _ _ fun y => ?_
    change ρ (σ y) = ρ ((eConf σ) (torusTranslate x y))
    rw [heConf]
  have hsum :
      ∑ j : Fin D, ∑ y : TorusVertex D m, ∑ b : Fin N, (φ (σ y) b - φ (σ (torusNext j y)) b) ^ 2 =
      ∑ j : Fin D, ∑ y : TorusVertex D m, ∑ b : Fin N,
        (φ ((eConf σ) y) b - φ ((eConf σ) (torusNext j y)) b) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (torusTranslateEquiv x) _ _ fun y => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : (eConf σ) (torusNext j (torusTranslate x y)) = σ (torusNext j y) := by
      rw [← torusNext_torusTranslate, heConf]
    change (φ (σ y) b - φ (σ (torusNext j y)) b) ^ 2 =
      (φ ((eConf σ) (torusTranslate x y)) b - φ ((eConf σ) (torusNext j (torusTranslate x y))) b) ^ 2
    rw [heConf, h2]
  have h0 : torusTranslate x (fun _ => ⟨0, by omega⟩) = x := by
    funext j
    ext; dsimp [torusTranslate, ringShift]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (x j).isLt]
  have hsite : (eConf σ) x = σ (fun _ => ⟨0, by omega⟩) := by
    rw [← h0, heConf]
  rw [hprod, hsum, hsite]

/-- The discrete torus Laplacian has zero spatial sum: `∑ x, (-Δ h) x a = 0`. -/
lemma sum_torusNegLaplacian_eq_zero (D m N : ℕ) (h : TorusVertex D m → Fin N → ℝ) (a : Fin N) :
    ∑ x : TorusVertex D m, torusNegLaplacian D m N h x a = 0 := by
  unfold torusNegLaplacian
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∑ x : TorusVertex D m, h (torusNext j x) a = ∑ x : TorusVertex D m, h x a :=
    Fintype.sum_equiv (torusNextEquiv j) _ _ fun _ => rfl
  have h2 : ∑ x : TorusVertex D m, h (torusPrev j x) a = ∑ x : TorusVertex D m, h x a :=
    Fintype.sum_equiv (torusNextEquiv j).symm _ _ fun _ => rfl
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- The Laplacian-tested spin observable `⟨φ(σ), (-Δ) h⟩` has exact mean zero under `torusGibbsDist`. -/
lemma torusGibbsDist_expect_laplacian_eq_zero {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m)
    (β : ℝ) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (h : TorusVertex D m → Fin N → ℝ) :
    (torusGibbsDist D m N β ρ φ hρ hρ_pos).expect
      (fun σ => ∑ x : TorusVertex D m, ∑ a : Fin N, φ (σ x) a * torusNegLaplacian D m N h x a) = 0 := by
  let μ := torusGibbsDist D m N β ρ φ hρ hρ_pos
  change ∑ σ : TorusVertex D m → S,
      μ.p σ * (∑ x : TorusVertex D m, ∑ a : Fin N, φ (σ x) a * torusNegLaplacian D m N h x a) = 0
  have hswap :
      (∑ σ : TorusVertex D m → S,
        μ.p σ * (∑ x : TorusVertex D m, ∑ a : Fin N, φ (σ x) a * torusNegLaplacian D m N h x a)) =
      ∑ a : Fin N, ∑ x : TorusVertex D m,
        μ.expect (fun σ => φ (σ x) a) * torusNegLaplacian D m N h x a := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ x : TorusVertex D m,
        (∑ σ : TorusVertex D m → S, ∑ a : Fin N, μ.p σ * (φ (σ x) a * torusNegLaplacian D m N h x a)) =
        ∑ a : Fin N, μ.expect (fun σ => φ (σ x) a) * torusNegLaplacian D m N h x a := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold FinDist.expect
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hconst : ∀ x : TorusVertex D m,
      μ.expect (fun σ => φ (σ x) a) * torusNegLaplacian D m N h x a =
      μ.expect (fun σ => φ (σ (fun _ => ⟨0, by omega⟩)) a) * torusNegLaplacian D m N h x a := fun x => by
    rw [torusGibbsDist_expect_site_const D m N hm β ρ φ hρ hρ_pos x a]
  simp_rw [hconst, ← Finset.mul_sum, sum_torusNegLaplacian_eq_zero, mul_zero]

/-- **Unconditional `D`-Dimensional Vector FSS Infrared Variance Bound (Lemma 4.1)**:
    combining `fss76_mgf_bound_torus` (applied to `t • h`), `torusGibbsDist_expect_laplacian_eq_zero`,
    and `gaussian_domination_implies_var_bound` (from `ReflectionPositivity.lean`), we obtain
      `E_0[(⟨φ(σ), (-Δ) h⟩)²] ≤ (1 / β) * ∑_{j, x, a} (h x a - h (x + e_j) a)²`
    with zero axioms and zero unproved hypotheses. -/
theorem fss76_infrared_var_bound_torus {S : Type*} [Fintype S] (D m N : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ : S → ℝ) (φ : S → Fin N → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (h : TorusVertex D m → Fin N → ℝ) :
    (torusGibbsDist D m N β ρ φ hρ hρ_pos).expect
      (fun σ => (∑ x : TorusVertex D m, ∑ a : Fin N, φ (σ x) a * torusNegLaplacian D m N h x a) ^ 2) ≤
    (∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N, (h x a - h (torusNext j x) a) ^ 2) / β := by
  let μ := torusGibbsDist D m N β ρ φ hρ hρ_pos
  let X : (TorusVertex D m → S) → ℝ := fun σ =>
    ∑ x : TorusVertex D m, ∑ a : Fin N, φ (σ x) a * torusNegLaplacian D m N h x a
  let Q : ℝ := ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N, (h x a - h (torusNext j x) a) ^ 2
  have hmean : μ.expect X = 0 :=
    torusGibbsDist_expect_laplacian_eq_zero D m N hm β ρ φ hρ hρ_pos h
  have hgd : ∀ t : ℝ, μ.expect (fun σ => Real.exp (t * β * X σ)) ≤ Real.exp (t ^ 2 * β / 2 * Q) := by
    intro t
    have hmgf := fss76_mgf_bound_torus D m N hm hβ ρ φ hρ hρ_pos (fun x a => t * h x a)
    have hlhs :
        μ.expect (fun σ => Real.exp (β * ∑ x : TorusVertex D m, ∑ a : Fin N,
          φ (σ x) a * torusNegLaplacian D m N (fun y b => t * h y b) x a)) =
        μ.expect (fun σ => Real.exp (t * β * X σ)) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine congrArg (μ.p σ * ·) (congrArg Real.exp ?_)
      have hlap : ∀ x a, torusNegLaplacian D m N (fun y b => t * h y b) x a =
          t * torusNegLaplacian D m N h x a := by
        intro x a
        unfold torusNegLaplacian
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hlap]
      have hpull : (∑ x : TorusVertex D m, ∑ a : Fin N, φ (σ x) a * (t * torusNegLaplacian D m N h x a)) =
          t * X σ := by
        dsimp [X]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull]
      ring
    have hrhs :
        (β / 2) * ∑ j : Fin D, ∑ x : TorusVertex D m, ∑ a : Fin N,
          (t * h x a - t * h (torusNext j x) a) ^ 2 =
        t ^ 2 * β / 2 * Q := by
      dsimp [Q]
      have hsq : ∀ j x a, (t * h x a - t * h (torusNext j x) a) ^ 2 =
          t ^ 2 * (h x a - h (torusNext j x) a) ^ 2 := fun _ _ _ => by ring
      simp_rw [hsq, ← Finset.mul_sum]
      ring
    rw [hlhs, hrhs] at hmgf
    exact hmgf
  exact gaussian_domination_implies_var_bound μ X β Q hβ hmean hgd

end TorusInfraredBound

end SlabPercolation
