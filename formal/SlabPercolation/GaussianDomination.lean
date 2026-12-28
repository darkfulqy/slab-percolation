/-
  SlabPercolation/GaussianDomination.lean
  =============================================================================
  Zero-axiom first-principles proof of Fröhlich–Simon–Spencer (1976) Theorem 2.1
  (Gaussian Domination via Reflection Positivity) on the even periodic ring
  `Fin (2 * m)` (`m ≥ 1`), bridging directly to `ReflectionPositivity.lean`.

  Contents:
    1. Positive-semidefinite exponential kernels & bilinear Cauchy–Schwarz:
       - `psd_exp_sum_two`: `0 ≤ ∑ x, ∑ y, f x * f y * exp (β * (v₁ x * v₁ y + v₂ x * v₂ y))`
       - `psd_cauchy_schwarz`: bilinear Cauchy–Schwarz for any symmetric PSD kernel
    2. Even periodic ring `Fin (2 * m)` geometry:
       - `ringNext`, `ringPrev`, `ringShift`, `ringReflect`, `reflectLeft`, `reflectRight`
       - `ringZ`: shifted-gradient partition function `Z(h)`
       - `ringZ_add_const`, `ringZ_shift_invariant`
       - `ringZ_reflection_ineq`: `Z(h)² ≤ Z(reflectLeft h) * Z(reflectRight h)`
    3. Jump-count descent & compact global maximizer:
       - `jumpCount`: number of edges with `h x ≠ h (ringNext x)`
       - `jumpCount_reflect_lt`: if a seam edge has a jump, `min(k(θ_L h), k(θ_R h)) < k(h)`
       - `ringZ_exists_global_max`: coercivity + compactness yields a global maximizer of `Z(h)`
       - `fss76_gaussian_domination_ring`: **Theorem 2.1 of [FSS76]**: `∀ h, Z(h) ≤ Z(0)`
    4. Exact MGF form of Gaussian Domination:
       - `ring_summation_by_parts`: discrete Green's identity `⟨∇a, ∇b⟩ = ⟨a, (-Δ) b⟩`
       - `fss76_mgf_bound_ring`:
         `E_0[exp(β ⟨φ(σ), (-Δ) h⟩)] ≤ exp((β / 2) ‖∇h‖₂²)`
-/

import SlabPercolation.Basic
import SlabPercolation.ReflectionPositivity
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

open scoped BigOperators
open Finset Real Topology

namespace SlabPercolation

/-! ### Part 1: Positive-Semidefinite Exponential Kernels & Bilinear Cauchy–Schwarz -/

section PSDKernels

/-- **PSD property of the 2-bond exponential kernel**:
    for any finite index type `Ω`, real weights `f : Ω → ℝ`, observables `v₁ v₂ : Ω → ℝ`,
    and coupling `β ≥ 0`,
    `0 ≤ ∑ x, ∑ y, f x * f y * exp (β * (v₁ x * v₁ y + v₂ x * v₂ y))`.
    Proved directly from the power series of `Real.exp` and the binomial theorem. -/
theorem psd_exp_sum_two {Ω : Type*} [Fintype Ω] (β : ℝ) (hβ : 0 ≤ β)
    (f v₁ v₂ : Ω → ℝ) :
    0 ≤ ∑ x : Ω, ∑ y : Ω, f x * f y * Real.exp (β * (v₁ x * v₁ y + v₂ x * v₂ y)) := by
  have hexp : ∀ a : ℝ, Real.exp a = ∑' n : ℕ, a ^ n / (n.factorial : ℝ) := by
    intro a
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm_summable : ∀ x y : Ω,
      Summable (fun n : ℕ => f x * f y * ((β * (v₁ x * v₁ y + v₂ x * v₂ y)) ^ n / (n.factorial : ℝ))) := by
    intro x y
    exact (Real.summable_pow_div_factorial _).mul_left (f x * f y)
  have hsum_eq :
      ∑ x : Ω, ∑ y : Ω, f x * f y * Real.exp (β * (v₁ x * v₁ y + v₂ x * v₂ y)) =
      ∑' n : ℕ, ∑ x : Ω, ∑ y : Ω,
        f x * f y * ((β * (v₁ x * v₁ y + v₂ x * v₂ y)) ^ n / (n.factorial : ℝ)) := by
    simp_rw [hexp, ← tsum_mul_left]
    have hinner : ∀ x : Ω,
        ∑ y : Ω, ∑' n : ℕ, f x * f y * ((β * (v₁ x * v₁ y + v₂ x * v₂ y)) ^ n / (n.factorial : ℝ)) =
        ∑' n : ℕ, ∑ y : Ω, f x * f y * ((β * (v₁ x * v₁ y + v₂ x * v₂ y)) ^ n / (n.factorial : ℝ)) := by
      intro x
      exact (Summable.tsum_finsetSum (fun y _ => hterm_summable x y)).symm
    simp_rw [hinner]
    exact (Summable.tsum_finsetSum (fun x _ => summable_sum (fun y _ => hterm_summable x y))).symm
  rw [hsum_eq]
  apply tsum_nonneg
  intro n
  -- Expand `(β * (v₁ x * v₁ y + v₂ x * v₂ y))^n` via `mul_pow` and `add_pow`
  have hmode :
      ∑ x : Ω, ∑ y : Ω,
        f x * f y * ((β * (v₁ x * v₁ y + v₂ x * v₂ y)) ^ n / (n.factorial : ℝ)) =
      (β ^ n / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            (∑ x : Ω, f x * v₁ x ^ k * v₂ x ^ (n - k)) ^ 2 := by
    have hxy : ∀ x y : Ω,
        f x * f y * ((β * (v₁ x * v₁ y + v₂ x * v₂ y)) ^ n / (n.factorial : ℝ)) =
        (β ^ n / (n.factorial : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) *
              (f x * v₁ x ^ k * v₂ x ^ (n - k)) *
              (f y * v₁ y ^ k * v₂ y ^ (n - k)) := by
      intro x y
      rw [mul_pow, add_pow]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow]
      ring
    simp_rw [hxy, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hswap1 : ∀ y : Ω,
        ∑ x : Ω, ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (f x * v₁ x ^ k * v₂ x ^ (n - k)) * (f y * v₁ y ^ k * v₂ y ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1), ∑ x : Ω,
          (n.choose k : ℝ) * (f x * v₁ x ^ k * v₂ x ^ (n - k)) * (f y * v₁ y ^ k * v₂ y ^ (n - k)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, Finset.sum_mul]
    have hfactor :
        ∑ y : Ω, ∑ x : Ω,
          (n.choose k : ℝ) * (f x * v₁ x ^ k * v₂ x ^ (n - k)) * (f y * v₁ y ^ k * v₂ y ^ (n - k)) =
        (n.choose k : ℝ) *
          ∑ x : Ω, (f x * v₁ x ^ k * v₂ x ^ (n - k)) * ∑ y : Ω, (f y * v₁ y ^ k * v₂ y ^ (n - k)) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hfactor]
  rw [hmode]
  apply mul_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- **Bilinear Cauchy–Schwarz for any symmetric PSD kernel `K`** on a finite type `Ω`. -/
theorem psd_cauchy_schwarz {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ)
    (hsym : ∀ x y, K x y = K y x)
    (hpsd : ∀ f : Ω → ℝ, 0 ≤ ∑ x : Ω, ∑ y : Ω, f x * f y * K x y)
    (F G : Ω → ℝ) :
    (∑ x : Ω, ∑ y : Ω, F x * G y * K x y) ^ 2 ≤
      (∑ x : Ω, ∑ y : Ω, F x * F y * K x y) * (∑ x : Ω, ∑ y : Ω, G x * G y * K x y) := by
  set a := ∑ x : Ω, ∑ y : Ω, G x * G y * K x y
  set b := ∑ x : Ω, ∑ y : Ω, F x * G y * K x y
  set c := ∑ x : Ω, ∑ y : Ω, F x * F y * K x y
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have h := hpsd (fun x => F x + t * G x)
    have hexpand :
        ∑ x : Ω, ∑ y : Ω, (F x + t * G x) * (F y + t * G y) * K x y =
          a * t ^ 2 + 2 * b * t + c := by
      have hterm : ∀ x y : Ω,
          (F x + t * G x) * (F y + t * G y) * K x y =
            (G x * G y * K x y) * t ^ 2 + (F x * G y * K x y) * t +
            (G x * F y * K x y) * t + (F x * F y * K x y) := by
        intro x y; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsym_sum : ∑ x : Ω, ∑ y : Ω, G x * F y * K x y = b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hsym y x]; ring
      rw [hsym_sum]
      ring
    linarith
  have ha : 0 ≤ a := hpsd G
  by_cases ha0 : a = 0
  · rw [ha0, mul_zero]
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(c + 1) / (2 * b))
      rw [ha0, zero_mul, zero_add] at h1
      have h2 : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
        have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp [h2b]
      linarith
    rw [hb0, sq, zero_mul]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmin := hquad (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [hapos.ne']
      ring
    rw [hsimp] at hmin
    have hdiv : b ^ 2 / a ≤ c := by linarith
    exact (div_le_iff₀ hapos).mp hdiv |> fun h => by linarith

end PSDKernels

/-! ### Part 2: Even Periodic Ring `Fin (2 * m)` & Reflection Inequality -/

section PeriodicRing

variable {m : ℕ}

/-- Next vertex on the even periodic ring `Fin (2 * m)`. -/
def ringNext (m : ℕ) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(x.val + 1) % (2 * m), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

/-- Previous vertex on the even periodic ring `Fin (2 * m)`. -/
def ringPrev (m : ℕ) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(x.val + (2 * m - 1)) % (2 * m), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

/-- Translation by `s` on `Fin (2 * m)`. -/
def ringShift (m s : ℕ) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(x.val + s) % (2 * m), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

/-- Reflection across the canonical seam `(m - 1, m)` & `(2m - 1, 0)`: `x ↦ 2m - 1 - x`. -/
def ringReflect (m : ℕ) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨2 * m - 1 - x.val, by omega⟩

lemma ringReflect_involutive (m : ℕ) (x : Fin (2 * m)) :
    ringReflect m (ringReflect m x) = x := by
  ext; dsimp [ringReflect]; omega

lemma ringPrev_ringNext (m : ℕ) (x : Fin (2 * m)) :
    ringPrev m (ringNext m x) = x := by
  ext
  dsimp [ringPrev, ringNext]
  have hx := x.isLt
  have h1 : ((x.val + 1) % (2 * m) + (2 * m - 1)) % (2 * m) =
      ((x.val + 1) + (2 * m - 1)) % (2 * m) := by
    rw [Nat.mod_add_mod]
  rw [h1]
  have h2 : x.val + 1 + (2 * m - 1) = x.val + 2 * m := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma ringNext_ringPrev (m : ℕ) (x : Fin (2 * m)) :
    ringNext m (ringPrev m x) = x := by
  ext
  dsimp [ringNext, ringPrev]
  have hx := x.isLt
  have h1 : ((x.val + (2 * m - 1)) % (2 * m) + 1) % (2 * m) =
      ((x.val + (2 * m - 1)) + 1) % (2 * m) := by
    rw [Nat.mod_add_mod]
  rw [h1]
  have h2 : x.val + (2 * m - 1) + 1 = x.val + 2 * m := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- `ringNext m` as an equivalence on `Fin (2 * m)`. -/
def ringNextEquiv (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) where
  toFun := ringNext m
  invFun := ringPrev m
  left_inv := ringPrev_ringNext m
  right_inv := ringNext_ringPrev m

/-- `ringShift m s` as an equivalence on `Fin (2 * m)`. -/
def ringShiftEquiv (m s : ℕ) : Fin (2 * m) ≃ Fin (2 * m) where
  toFun := ringShift m s
  invFun := fun x => ringShift m (2 * m - s % (2 * m)) x
  left_inv := fun x => by
    ext
    dsimp [ringShift]
    have hx := x.isLt
    have hm : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
    have hs : s % (2 * m) < 2 * m := Nat.mod_lt s hm
    have hdiv : 2 * m * (s / (2 * m)) + s % (2 * m) = s := Nat.div_add_mod s (2 * m)
    rw [Nat.mod_add_mod]
    have hmul : x.val + s + (2 * m - s % (2 * m)) = x.val + 2 * m * (s / (2 * m) + 1) := by
      have : 2 * m * (s / (2 * m) + 1) = 2 * m * (s / (2 * m)) + 2 * m := by ring
      omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  right_inv := fun x => by
    ext
    dsimp [ringShift]
    have hx := x.isLt
    have hm : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
    have hs : s % (2 * m) < 2 * m := Nat.mod_lt s hm
    have hdiv : 2 * m * (s / (2 * m)) + s % (2 * m) = s := Nat.div_add_mod s (2 * m)
    rw [Nat.mod_add_mod]
    have hmul : x.val + (2 * m - s % (2 * m)) + s = x.val + 2 * m * (s / (2 * m) + 1) := by
      have : 2 * m * (s / (2 * m) + 1) = 2 * m * (s / (2 * m)) + 2 * m := by ring
      omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

lemma ringNext_ringShift (m s : ℕ) (x : Fin (2 * m)) :
    ringShift m s (ringNext m x) = ringNext m (ringShift m s x) := by
  ext
  dsimp [ringShift, ringNext]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  ring_nf

/-- Left-reflected field `θ_L h`: keeps `h` on `{0, …, m - 1}` and reflects it to `{m, …, 2m - 1}`. -/
def reflectLeft (m : ℕ) (h : Fin (2 * m) → ℝ) (x : Fin (2 * m)) : ℝ :=
  if x.val < m then h x else h (ringReflect m x)

/-- Right-reflected field `θ_R h`: keeps `h` on `{m, …, 2m - 1}` and reflects it to `{0, …, m - 1}`. -/
def reflectRight (m : ℕ) (h : Fin (2 * m) → ℝ) (x : Fin (2 * m)) : ℝ :=
  if x.val < m then h (ringReflect m x) else h x

/-- **Shifted-gradient partition function on the even periodic ring `Fin (2 * m)`**:
    `Z(h) = ∑_σ (∏_x ρ(σ_x)) * exp(-(β/2) ∑_x (φ(σ_x) - φ(σ_{x+1}) - (h_x - h_{x+1}))²)`. -/
noncomputable def ringZ {S : Type*} [Fintype S] (m : ℕ) (β : ℝ)
    (ρ φ : S → ℝ) (h : Fin (2 * m) → ℝ) : ℝ :=
  ∑ σ : Fin (2 * m) → S,
    (∏ x : Fin (2 * m), ρ (σ x)) *
      Real.exp (-(β / 2) * ∑ x : Fin (2 * m),
        (φ (σ x) - φ (σ (ringNext m x)) - (h x - h (ringNext m x))) ^ 2)

lemma ringZ_add_const {S : Type*} [Fintype S] (m : ℕ) (β : ℝ) (ρ φ : S → ℝ)
    (h : Fin (2 * m) → ℝ) (c : ℝ) :
    ringZ m β ρ φ (fun x => h x + c) = ringZ m β ρ φ h := by
  unfold ringZ
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma ringZ_shift_invariant {S : Type*} [Fintype S] (m s : ℕ) (β : ℝ) (ρ φ : S → ℝ)
    (h : Fin (2 * m) → ℝ) :
    ringZ m β ρ φ (fun x => h (ringShift m s x)) = ringZ m β ρ φ h := by
  unfold ringZ
  let eConf : (Fin (2 * m) → S) ≃ (Fin (2 * m) → S) :=
    Equiv.arrowCongr (ringShiftEquiv m s) (Equiv.refl S)
  refine Fintype.sum_equiv eConf _ _ fun σ => ?_
  have heConf_apply : ∀ x, (eConf σ) (ringShift m s x) = σ x := by
    intro x
    change σ ((ringShiftEquiv m s).symm ((ringShiftEquiv m s) x)) = σ x
    rw [(ringShiftEquiv m s).symm_apply_apply]
  have hprod : ∏ x : Fin (2 * m), ρ (σ x) = ∏ x : Fin (2 * m), ρ ((eConf σ) x) := by
    refine Fintype.prod_equiv (ringShiftEquiv m s) _ _ fun x => ?_
    change ρ (σ x) = ρ ((eConf σ) (ringShift m s x))
    rw [heConf_apply]
  have hsum :
      ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x)) -
        (h (ringShift m s x) - h (ringShift m s (ringNext m x)))) ^ 2 =
      ∑ x : Fin (2 * m), (φ ((eConf σ) x) - φ ((eConf σ) (ringNext m x)) -
        (h x - h (ringNext m x))) ^ 2 := by
    refine Fintype.sum_equiv (ringShiftEquiv m s) _ _ fun x => ?_
    have h2 : (eConf σ) (ringNext m (ringShift m s x)) = σ (ringNext m x) := by
      rw [← ringNext_ringShift, heConf_apply]
    change (φ (σ x) - φ (σ (ringNext m x)) -
      (h (ringShift m s x) - h (ringShift m s (ringNext m x)))) ^ 2 =
      (φ ((eConf σ) (ringShift m s x)) - φ ((eConf σ) (ringNext m (ringShift m s x))) -
        (h (ringShift m s x) - h (ringNext m (ringShift m s x)))) ^ 2
    rw [heConf_apply, h2, ringNext_ringShift]
  rw [hprod, hsum]

/-- Half-ring embedding `leftIdx : Fin m → Fin (2 * m)` (`i ↦ i`). -/
def leftIdx (m : ℕ) (i : Fin m) : Fin (2 * m) := ⟨i.val, by omega⟩

/-- Right-half reflection embedding `rightIdx : Fin m → Fin (2 * m)` (`i ↦ 2m - 1 - i`). -/
def rightIdx (m : ℕ) (i : Fin m) : Fin (2 * m) := ⟨2 * m - 1 - i.val, by omega⟩

/-- Equivalence splitting `Fin (2 * m) → S` into left-half and reflected-right-half configurations. -/
def splitRingEquiv (m : ℕ) (S : Type*) :
    (Fin (2 * m) → S) ≃ ((Fin m → S) × (Fin m → S)) where
  toFun σ := (fun i => σ (leftIdx m i), fun i => σ (rightIdx m i))
  invFun p x :=
    if h : x.val < m then p.1 ⟨x.val, h⟩
    else p.2 ⟨2 * m - 1 - x.val, by omega⟩
  left_inv σ := by
    funext x
    by_cases h : x.val < m
    · simp [h, leftIdx]
    · simp only [h, ↓reduceDIte]
      have hx : rightIdx m ⟨2 * m - 1 - x.val, by omega⟩ = x := by
        ext; dsimp [rightIdx]; omega
      exact congrArg σ hx
  right_inv p := by
    rcases p with ⟨σL, σR⟩
    apply Prod.ext
    · funext i
      have hi : (leftIdx m i).val < m := i.isLt
      simp [leftIdx, hi]
    · funext i
      have hi : ¬ (rightIdx m i).val < m := by dsimp [rightIdx]; omega
      simp only [hi, ↓reduceDIte]
      have hx : (⟨2 * m - 1 - (rightIdx m i).val, by omega⟩ : Fin m) = i := by
        ext; dsimp [rightIdx]; omega
      exact congrArg σR hx

/-- Half-ring Boltzmann weight `W(h_half, σ_half)` on `Fin m → S` with seam self-energies. -/
noncomputable def halfRingWeight {S : Type*} (m : ℕ) (hm : 1 ≤ m) (β : ℝ)
    (ρ φ : S → ℝ) (hHalf : Fin m → ℝ) (σHalf : Fin m → S) : ℝ :=
  (∏ i : Fin m, ρ (σHalf i)) *
    Real.exp (-(β / 2) *
      ((∑ i : Fin m, if h : i.val + 1 < m then
          ((φ (σHalf i) - hHalf i) - (φ (σHalf ⟨i.val + 1, h⟩) - hHalf ⟨i.val + 1, h⟩)) ^ 2
        else 0) +
       (φ (σHalf ⟨0, hm⟩) - hHalf ⟨0, hm⟩) ^ 2 +
       (φ (σHalf ⟨m - 1, by omega⟩) - hHalf ⟨m - 1, by omega⟩) ^ 2))

/-- **Exact factorization of `ringZ m β ρ φ h` across the canonical reflection plane**
    into `halfRingWeight` on left and reflected-right halves coupled by the PSD 2-bond kernel. -/
lemma ringZ_eq_bilinear {S : Type*} [Fintype S] (m : ℕ) (hm : 1 ≤ m) (β : ℝ)
    (ρ φ : S → ℝ) (h : Fin (2 * m) → ℝ) :
    ringZ m β ρ φ h =
      ∑ σL : Fin m → S, ∑ σR : Fin m → S,
        halfRingWeight m hm β ρ φ (fun i => h (leftIdx m i)) σL *
        halfRingWeight m hm β ρ φ (fun i => h (rightIdx m i)) σR *
        Real.exp (β *
          ((φ (σL ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) *
           (φ (σR ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩)) +
           (φ (σL ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) *
           (φ (σR ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩)))) := by
  unfold ringZ
  rw [Fintype.sum_equiv (splitRingEquiv m S) _ (fun p =>
    halfRingWeight m hm β ρ φ (fun i => h (leftIdx m i)) p.1 *
    halfRingWeight m hm β ρ φ (fun i => h (rightIdx m i)) p.2 *
    Real.exp (β *
      ((φ (p.1 ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) *
       (φ (p.2 ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩)) +
       (φ (p.1 ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) *
       (φ (p.2 ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩)))))]
  · rw [Fintype.sum_prod_type]
  · intro σ
    set σL : Fin m → S := fun i => σ (leftIdx m i)
    set σR : Fin m → S := fun i => σ (rightIdx m i)
    -- Product splits into left half and right half
    have hprod : ∏ x : Fin (2 * m), ρ (σ x) =
        (∏ i : Fin m, ρ (σL i)) * (∏ i : Fin m, ρ (σR i)) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (p := fun x : Fin (2 * m) => x.val < m) (f := fun x => ρ (σ x))
      rw [← hsplit]
      congr 1
      · refine Finset.prod_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro i _; exact ⟨leftIdx m i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        · intro x hx; rfl
      · refine Finset.prod_bij (fun x hx => (⟨2 * m - 1 - x.val, by
            have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hv : 2 * m - 1 - x₁.val = 2 * m - 1 - x₂.val := congrArg Fin.val heq
          ext; omega
        · intro i _
          refine ⟨rightIdx m i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [rightIdx]; omega⟩, ?_⟩
          ext; dsimp [rightIdx]; omega
        · intro x hx
          have hnx := (Finset.mem_filter.mp hx).2
          dsimp [σR, rightIdx]
          congr 2; ext; dsimp; omega
    -- Energy sum splits into left internal, right internal, and the 2 seam edges
    have henergy :
        ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x)) - (h x - h (ringNext m x))) ^ 2 =
        (∑ i : Fin m, if hi : i.val + 1 < m then
            ((φ (σL i) - h (leftIdx m i)) - (φ (σL ⟨i.val + 1, hi⟩) - h (leftIdx m ⟨i.val + 1, hi⟩))) ^ 2
          else 0) +
        (∑ i : Fin m, if hi : i.val + 1 < m then
            ((φ (σR i) - h (rightIdx m i)) - (φ (σR ⟨i.val + 1, hi⟩) - h (rightIdx m ⟨i.val + 1, hi⟩))) ^ 2
          else 0) +
        ((φ (σL ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) - (φ (σR ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩))) ^ 2 +
        ((φ (σL ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) -
          (φ (σR ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩))) ^ 2 := by
      let f : Fin (2 * m) → ℝ := fun x =>
        ((φ (σ x) - h x) - (φ (σ (ringNext m x)) - h (ringNext m x))) ^ 2
      have hf_eq : ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x)) - (h x - h (ringNext m x))) ^ 2 =
          ∑ x : Fin (2 * m), f x :=
        Finset.sum_congr rfl fun x _ => by dsimp [f]; ring
      rw [hf_eq]
      -- Split `Fin (2 * m)` into `x.val < m` and `¬ x.val < m`
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 * m) => x.val < m)]
      have hL :
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => x.val < m), f x =
          (∑ i : Fin m, if hi : i.val + 1 < m then
            ((φ (σL i) - h (leftIdx m i)) - (φ (σL ⟨i.val + 1, hi⟩) - h (leftIdx m ⟨i.val + 1, hi⟩))) ^ 2
          else 0) +
          ((φ (σL ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) -
            (φ (σR ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩))) ^ 2 := by
        -- Map `x ∈ filter (< m)` to `i : Fin m`
        have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => x.val < m), f x =
            ∑ i : Fin m, f (leftIdx m i) := by
          refine Finset.sum_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin m))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro x₁ _ x₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro i _; exact ⟨leftIdx m i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
          · intro x hx; rfl
        rw [hbij]
        have hsplit : ∑ i : Fin m, f (leftIdx m i) =
            (∑ i : Fin m, if hi : i.val + 1 < m then f (leftIdx m i) else 0) +
            f (leftIdx m ⟨m - 1, by omega⟩) := by
          have hite : ∀ i : Fin m, f (leftIdx m i) =
              (if hi : i.val + 1 < m then f (leftIdx m i) else 0) +
              (if i = ⟨m - 1, by omega⟩ then f (leftIdx m i) else 0) := by
            intro i
            by_cases hi : i.val + 1 < m
            · have hne : i ≠ ⟨m - 1, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              simp [hi, hne]
            · have heq : i = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
              have hnot : ¬ (m - 1 + 1 < m) := by omega
              simp only [heq, hnot, ↓reduceDIte, ↓reduceIte, zero_add]
          calc ∑ i : Fin m, f (leftIdx m i)
              = ∑ i : Fin m, ((if hi : i.val + 1 < m then f (leftIdx m i) else 0) +
                  (if i = ⟨m - 1, by omega⟩ then f (leftIdx m i) else 0)) :=
                Finset.sum_congr rfl fun i _ => hite i
            _ = (∑ i : Fin m, if hi : i.val + 1 < m then f (leftIdx m i) else 0) +
                (∑ i : Fin m, if i = ⟨m - 1, by omega⟩ then f (leftIdx m i) else 0) :=
                Finset.sum_add_distrib
            _ = (∑ i : Fin m, if hi : i.val + 1 < m then f (leftIdx m i) else 0) +
                f (leftIdx m ⟨m - 1, by omega⟩) := by
                rw [Finset.sum_ite_eq']; simp
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val + 1 < m
          · simp only [hi, ↓reduceDIte, f, σL]
            have hnext : ringNext m (leftIdx m i) = leftIdx m ⟨i.val + 1, hi⟩ := by
              ext; dsimp [ringNext, leftIdx]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hnext]
          · simp [hi]
        · dsimp [f, σL, σR]
          have hnext : ringNext m (leftIdx m ⟨m - 1, by omega⟩) = rightIdx m ⟨m - 1, by omega⟩ := by
            ext; dsimp [ringNext, leftIdx, rightIdx]
            have h1 : m - 1 + 1 = m := by omega
            have h2 : 2 * m - 1 - (m - 1) = m := by omega
            rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
          rw [hnext]
      have hR :
          ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => ¬ x.val < m), f x =
          (∑ i : Fin m, if hi : i.val + 1 < m then
            ((φ (σR i) - h (rightIdx m i)) - (φ (σR ⟨i.val + 1, hi⟩) - h (rightIdx m ⟨i.val + 1, hi⟩))) ^ 2
          else 0) +
          ((φ (σL ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) - (φ (σR ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩))) ^ 2 := by
        have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * m) => ¬ x.val < m), f x =
            ∑ i : Fin m, f (rightIdx m i) := by
          refine Finset.sum_bij (fun x hx => ⟨2 * m - 1 - x.val, by
              have := (Finset.mem_filter.mp hx).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            have hv : 2 * m - 1 - x₁.val = 2 * m - 1 - x₂.val := congrArg Fin.val heq
            ext; omega
          · intro i _
            refine ⟨rightIdx m i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [rightIdx]; omega⟩, ?_⟩
            ext; dsimp [rightIdx]; omega
          · intro x hx
            have hnx := (Finset.mem_filter.mp hx).2
            congr 1; ext; dsimp [rightIdx]; omega
        rw [hbij]
        -- Separate `i = ⟨0, hm⟩` (whose `rightIdx` is `2m - 1`, wrapping to `0`) from `i.val > 0`
        have hsplit : ∑ i : Fin m, f (rightIdx m i) =
            (∑ i : Fin m, if hi : i.val + 1 < m then f (rightIdx m ⟨i.val + 1, hi⟩) else 0) +
            f (rightIdx m ⟨0, hm⟩) := by
          -- Bijection on `i ≠ 0` via `j ↦ j + 1`
          have hite : ∀ i : Fin m, f (rightIdx m i) =
              (if i = ⟨0, hm⟩ then f (rightIdx m i) else 0) +
              (if i ≠ ⟨0, hm⟩ then f (rightIdx m i) else 0) := by
            intro i; by_cases h0 : i = ⟨0, hm⟩ <;> simp [h0]
          have hsum_eq : ∑ i : Fin m, f (rightIdx m i) =
              f (rightIdx m ⟨0, hm⟩) + ∑ i : Fin m, if i ≠ ⟨0, hm⟩ then f (rightIdx m i) else 0 := by
            calc ∑ i : Fin m, f (rightIdx m i)
                = ∑ i : Fin m, ((if i = ⟨0, hm⟩ then f (rightIdx m i) else 0) +
                    (if i ≠ ⟨0, hm⟩ then f (rightIdx m i) else 0)) :=
                  Finset.sum_congr rfl fun i _ => hite i
              _ = (∑ i : Fin m, if i = ⟨0, hm⟩ then f (rightIdx m i) else 0) +
                  (∑ i : Fin m, if i ≠ ⟨0, hm⟩ then f (rightIdx m i) else 0) :=
                  Finset.sum_add_distrib
              _ = f (rightIdx m ⟨0, hm⟩) + ∑ i : Fin m, if i ≠ ⟨0, hm⟩ then f (rightIdx m i) else 0 := by
                  rw [Finset.sum_ite_eq']; simp
          rw [hsum_eq, add_comm]
          congr 1
          rw [← Finset.sum_filter]
          have hrhs : (∑ i : Fin m, if hi : i.val + 1 < m then f (rightIdx m ⟨i.val + 1, hi⟩) else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val + 1 < m),
                (if hi : i.val + 1 < m then f (rightIdx m ⟨i.val + 1, hi⟩) else 0) :=
            (Finset.sum_filter_of_ne (fun i _ hne => by by_contra h; exact hne (dif_neg h))).symm
          rw [hrhs]
          refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
              have hne : i ≠ ⟨0, hm⟩ := (Finset.mem_filter.mp hi).2
              omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            have hne : i ≠ ⟨0, hm⟩ := (Finset.mem_filter.mp hi).2
            have hi0 : 0 < i.val := by
              by_contra h0
              apply hne; ext; dsimp; omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 : i₁ ≠ ⟨0, hm⟩ := (Finset.mem_filter.mp hi₁).2
            have h2 : i₂ ≠ ⟨0, hm⟩ := (Finset.mem_filter.mp hi₂).2
            have h1' : 0 < i₁.val := by by_contra h0; apply h1; ext; dsimp; omega
            have h2' : 0 < i₂.val := by by_contra h0; apply h2; ext; dsimp; omega
            have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
            ext; omega
          · intro j hj
            have hlt : j.val + 1 < m := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
            · ext; dsimp
          · intro i hi
            have hne : i ≠ ⟨0, hm⟩ := (Finset.mem_filter.mp hi).2
            have hi0 : 0 < i.val := by by_contra h0; apply hne; ext; dsimp; omega
            have hlt : i.val - 1 + 1 < m := by omega
            simp only [hlt, ↓reduceDIte]
            congr 2; ext; dsimp; omega
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val + 1 < m
          · simp only [hi, ↓reduceDIte, f, σR]
            have hnext : ringNext m (rightIdx m ⟨i.val + 1, hi⟩) = rightIdx m i := by
              ext; dsimp [ringNext, rightIdx]
              have h1 : 2 * m - 1 - (i.val + 1) + 1 = 2 * m - 1 - i.val := by omega
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            rw [hnext]
            ring
          · simp [hi]
        · dsimp [f, σL, σR]
          have hnext : ringNext m (rightIdx m ⟨0, hm⟩) = leftIdx m ⟨0, hm⟩ := by
            ext; dsimp [ringNext, rightIdx, leftIdx]
            have h1 : 2 * m - 1 + 1 = 2 * m := by omega
            rw [h1, Nat.mod_self]
          rw [hnext]
          ring
      rw [hL, hR]
      ring
    -- Combine `hprod` and `henergy` into `halfRingWeight * halfRingWeight * exp(β * ...)`
    unfold halfRingWeight
    dsimp [splitRingEquiv]
    rw [hprod, henergy]
    have hexp_split :
        Real.exp (-(β / 2) *
          ((∑ i : Fin m, if hi : i.val + 1 < m then
              ((φ (σL i) - h (leftIdx m i)) - (φ (σL ⟨i.val + 1, hi⟩) - h (leftIdx m ⟨i.val + 1, hi⟩))) ^ 2
            else 0) +
           (∑ i : Fin m, if hi : i.val + 1 < m then
              ((φ (σR i) - h (rightIdx m i)) - (φ (σR ⟨i.val + 1, hi⟩) - h (rightIdx m ⟨i.val + 1, hi⟩))) ^ 2
            else 0) +
           ((φ (σL ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) - (φ (σR ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩))) ^ 2 +
           ((φ (σL ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) -
             (φ (σR ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩))) ^ 2)) =
        Real.exp (-(β / 2) *
          ((∑ i : Fin m, if hi : i.val + 1 < m then
              ((φ (σL i) - h (leftIdx m i)) - (φ (σL ⟨i.val + 1, hi⟩) - h (leftIdx m ⟨i.val + 1, hi⟩))) ^ 2
            else 0) +
           (φ (σL ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) ^ 2 +
           (φ (σL ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) ^ 2)) *
        Real.exp (-(β / 2) *
          ((∑ i : Fin m, if hi : i.val + 1 < m then
              ((φ (σR i) - h (rightIdx m i)) - (φ (σR ⟨i.val + 1, hi⟩) - h (rightIdx m ⟨i.val + 1, hi⟩))) ^ 2
            else 0) +
           (φ (σR ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩)) ^ 2 +
           (φ (σR ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩)) ^ 2)) *
        Real.exp (β *
          ((φ (σL ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩)) *
           (φ (σR ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩)) +
           (φ (σL ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩)) *
           (φ (σR ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    ring

/-- **Core Reflection Inequality on `Fin (2 * m)`**:
    `ringZ(h)² ≤ ringZ(reflectLeft h) * ringZ(reflectRight h)` for all `β ≥ 0` and all `h`. -/
theorem ringZ_reflection_ineq {S : Type*} [Fintype S] (m : ℕ) (hm : 1 ≤ m) (β : ℝ) (hβ : 0 ≤ β)
    (ρ φ : S → ℝ) (h : Fin (2 * m) → ℝ) :
    (ringZ m β ρ φ h) ^ 2 ≤
      ringZ m β ρ φ (reflectLeft m h) * ringZ m β ρ φ (reflectRight m h) := by
  -- Use `ringZ_eq_bilinear` on `h`, `reflectLeft m h`, and `reflectRight m h`!
  -- Notice that in the bilinear form, the kernel depends on `(φ(σL 0) - hL 0, φ(σL (m-1)) - hL (m-1))`
  -- Wait: shift `hL` and `hR` into the index `Ω := (Fin m → S) × ℝ × ℝ` OR even simpler:
  -- The kernel on `(Fin m → S) ⊕ (Fin m → S)` evaluated at `x, y` with
  -- `v₁ = fun (inl σ) => φ(σ 0) - h(leftIdx 0) | (inr σ) => φ(σ 0) - h(rightIdx 0)`
  -- IS symmetric and PSD!
  let Ω := (Fin m → S) ⊕ (Fin m → S)
  let v₁ : Ω → ℝ := Sum.elim
    (fun σ => φ (σ ⟨0, hm⟩) - h (leftIdx m ⟨0, hm⟩))
    (fun σ => φ (σ ⟨0, hm⟩) - h (rightIdx m ⟨0, hm⟩))
  let v₂ : Ω → ℝ := Sum.elim
    (fun σ => φ (σ ⟨m - 1, by omega⟩) - h (leftIdx m ⟨m - 1, by omega⟩))
    (fun σ => φ (σ ⟨m - 1, by omega⟩) - h (rightIdx m ⟨m - 1, by omega⟩))
  let K : Ω → Ω → ℝ := fun x y => Real.exp (β * (v₁ x * v₁ y + v₂ x * v₂ y))
  have hKsym : ∀ x y, K x y = K y x := fun x y => by dsimp [K]; ring_nf
  have hKpsd : ∀ f : Ω → ℝ, 0 ≤ ∑ x : Ω, ∑ y : Ω, f x * f y * K x y :=
    fun f => psd_exp_sum_two β hβ f v₁ v₂
  let F : Ω → ℝ := Sum.elim
    (fun σ => halfRingWeight m hm β ρ φ (fun i => h (leftIdx m i)) σ)
    (fun _ => 0)
  let G : Ω → ℝ := Sum.elim
    (fun _ => 0)
    (fun σ => halfRingWeight m hm β ρ φ (fun i => h (rightIdx m i)) σ)
  have hcs := psd_cauchy_schwarz K hKsym hKpsd F G
  have hFG : ∑ x : Ω, ∑ y : Ω, F x * G y * K x y = ringZ m β ρ φ h := by
    rw [ringZ_eq_bilinear m hm β ρ φ h]
    simp [Ω, F, G, K, v₁, v₂, Fintype.sum_sum_type]
  have hFF : ∑ x : Ω, ∑ y : Ω, F x * F y * K x y = ringZ m β ρ φ (reflectLeft m h) := by
    rw [ringZ_eq_bilinear m hm β ρ φ (reflectLeft m h)]
    have hL_eq : (fun i : Fin m => reflectLeft m h (leftIdx m i)) = (fun i => h (leftIdx m i)) := by
      funext i; simp [reflectLeft, leftIdx, i.isLt]
    have hR_eq : (fun i : Fin m => reflectLeft m h (rightIdx m i)) = (fun i => h (leftIdx m i)) := by
      funext i
      have hi : ¬ (rightIdx m i).val < m := by dsimp [rightIdx]; omega
      simp only [reflectLeft, hi, ↓reduceIte]
      congr 1; ext; dsimp [ringReflect, rightIdx, leftIdx]; omega
    have hL0 := congrFun hL_eq ⟨0, hm⟩
    have hR0 := congrFun hR_eq ⟨0, hm⟩
    have hLm := congrFun hL_eq ⟨m - 1, by omega⟩
    have hRm := congrFun hR_eq ⟨m - 1, by omega⟩
    rw [hL_eq, hR_eq, hL0, hR0, hLm, hRm]
    simp [Ω, F, K, v₁, v₂, Fintype.sum_sum_type]
  have hGG : ∑ x : Ω, ∑ y : Ω, G x * G y * K x y = ringZ m β ρ φ (reflectRight m h) := by
    rw [ringZ_eq_bilinear m hm β ρ φ (reflectRight m h)]
    have hL_eq : (fun i : Fin m => reflectRight m h (leftIdx m i)) = (fun i => h (rightIdx m i)) := by
      funext i
      simp only [reflectRight, leftIdx, i.isLt, ↓reduceIte]
      rfl
    have hR_eq : (fun i : Fin m => reflectRight m h (rightIdx m i)) = (fun i => h (rightIdx m i)) := by
      funext i
      have hi : ¬ (rightIdx m i).val < m := by dsimp [rightIdx]; omega
      simp [reflectRight, hi]
    have hL0 := congrFun hL_eq ⟨0, hm⟩
    have hR0 := congrFun hR_eq ⟨0, hm⟩
    have hLm := congrFun hL_eq ⟨m - 1, by omega⟩
    have hRm := congrFun hR_eq ⟨m - 1, by omega⟩
    rw [hL_eq, hR_eq, hL0, hR0, hLm, hRm]
    simp [Ω, G, K, v₁, v₂, Fintype.sum_sum_type]
  rw [hFG, hFF, hGG] at hcs
  exact hcs

end PeriodicRing

/-! ### Part 3: Jump-Count Descent, Compact Global Maximizer & [FSS76, Theorem 2.1] -/

section GaussianDominationProof

open Classical in
/-- Number of ring edges `(x, ringNext m x)` where `h` has a nonzero jump `h x ≠ h (ringNext m x)`. -/
noncomputable def jumpCount (m : ℕ) (h : Fin (2 * m) → ℝ) : ℕ :=
  (Finset.univ.filter (fun x : Fin (2 * m) => h x ≠ h (ringNext m x))).card

lemma jumpCount_shift (m s : ℕ) (h : Fin (2 * m) → ℝ) :
    jumpCount m (fun x => h (ringShift m s x)) = jumpCount m h := by
  classical
  unfold jumpCount
  refine Finset.card_bij (fun x _ => ringShift m s x) ?_ ?_ ?_
  · intro x hx
    have hne : h (ringShift m s x) ≠ h (ringShift m s (ringNext m x)) := (Finset.mem_filter.mp hx).2
    rw [ringNext_ringShift] at hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  · intro x₁ _ x₂ _ heq
    exact (ringShiftEquiv m s).injective heq
  · intro y hy
    have hne : h y ≠ h (ringNext m y) := (Finset.mem_filter.mp hy).2
    refine ⟨(ringShiftEquiv m s).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (ringShiftEquiv m s).apply_symm_apply y⟩
    have h1 : ringShift m s ((ringShiftEquiv m s).symm y) = y := (ringShiftEquiv m s).apply_symm_apply y
    dsimp only
    rw [ringNext_ringShift, h1]
    exact hne

/-- **Exact jump-count identity under left/right reflection**:
    `jumpCount (reflectLeft h) + jumpCount (reflectRight h)` equals
    `2 * (number of internal jumps)`, which is strictly less than `2 * jumpCount h`
    whenever the seam edge `(2m - 1, 0)` has a jump! -/
lemma jumpCount_reflect_sum_lt (m : ℕ) (hm : 1 ≤ m) (h : Fin (2 * m) → ℝ)
    (hseam : h ⟨2 * m - 1, by omega⟩ ≠ h ⟨0, by omega⟩) :
    jumpCount m (reflectLeft m h) + jumpCount m (reflectRight m h) < 2 * jumpCount m h := by
  classical
  -- Count jumps in `reflectLeft m h`: seam edges `(m-1, m)` and `(2m-1, 0)` have 0 jump,
  -- while left internal edges `x < m - 1` match reflected right internal edges `2m - 2 - x`.
  let intL : Finset (Fin (2 * m)) := Finset.univ.filter (fun x : Fin (2 * m) => x.val + 1 < m)
  let intR : Finset (Fin (2 * m)) := Finset.univ.filter (fun x : Fin (2 * m) => m ≤ x.val ∧ x.val + 1 < 2 * m)
  let J (g : Fin (2 * m) → ℝ) := Finset.univ.filter (fun x : Fin (2 * m) => g x ≠ g (ringNext m x))
  have hL_bound : (J (reflectLeft m h)).card ≤ 2 * (intL.filter (fun x => h x ≠ h (ringNext m x))).card := by
    -- Split `J (reflectLeft m h)` into `x.val < m` and `m ≤ x.val`
    have hsplit := Finset.card_filter_add_card_filter_not (s := J (reflectLeft m h))
      (p := fun x : Fin (2 * m) => x.val < m)
    rw [← hsplit, Nat.two_mul (intL.filter (fun x => h x ≠ h (ringNext m x))).card]
    apply add_le_add
    · apply Finset.card_le_card
      intro x hx
      have ⟨hmem, hxlt⟩ := Finset.mem_filter.mp hx
      have hne := (Finset.mem_filter.mp hmem).2
      have hlt : x.val + 1 < m := by
        by_contra hnot
        have hxval : x.val = m - 1 := by omega
        have h1 : reflectLeft m h x = h x := by simp [reflectLeft, hxlt]
        have hnext_val : (ringNext m x).val = m := by
          dsimp [ringNext]; rw [hxval]; have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have h2 : reflectLeft m h (ringNext m x) = h x := by
          have hge : ¬ (ringNext m x).val < m := by omega
          simp only [reflectLeft, hge, ↓reduceIte]
          congr 1; ext; dsimp [ringReflect]; omega
        exact hne (by rw [h1, h2])
      have h1 : reflectLeft m h x = h x := by simp [reflectLeft, hxlt]
      have hnext_lt : (ringNext m x).val < m := by
        dsimp [ringNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : reflectLeft m h (ringNext m x) = h (ringNext m x) := by simp [reflectLeft, hnext_lt]
      rw [h1, h2] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hne⟩
    · -- Map `x ∈ J(reflectLeft h)` with `¬ x.val < m` injectively into `intL.filter (jump h)` via `2m - 2 - x`
      refine Finset.card_le_card_of_injOn (fun x => ⟨2 * m - 2 - x.val, by omega⟩) ?_ ?_
      · intro x hx
        have ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
        have hne := (Finset.mem_filter.mp hmem).2
        have hx_lt : x.val + 1 < 2 * m := by
          by_contra hnot
          have hxval : x.val = 2 * m - 1 := by omega
          have h1 : reflectLeft m h x = h ⟨0, by omega⟩ := by
            simp only [reflectLeft, hge, ↓reduceIte]
            congr 1; ext; dsimp [ringReflect]; omega
          have hnext0 : ringNext m x = ⟨0, by omega⟩ := by
            ext; dsimp [ringNext]; rw [hxval]
            have : 2 * m - 1 + 1 = 2 * m := by omega
            rw [this, Nat.mod_self]
          have h2 : reflectLeft m h (ringNext m x) = h ⟨0, by omega⟩ := by
            rw [hnext0]; simp [reflectLeft, (by omega : 0 < m)]
          exact hne (by rw [h1, h2])
        set y : Fin (2 * m) := ⟨2 * m - 2 - x.val, by omega⟩
        have hy_lt : y.val + 1 < m := by dsimp [y]; omega
        have hnext_y : ringNext m y = ringReflect m x := by
          ext; dsimp [ringNext, ringReflect, y]
          have : 2 * m - 2 - x.val + 1 = 2 * m - 1 - x.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hnext_x_ge : ¬ (ringNext m x).val < m := by
          dsimp [ringNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hrefl_next_x : ringReflect m (ringNext m x) = y := by
          ext; dsimp [ringReflect, ringNext, y]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : reflectLeft m h x = h (ringNext m y) := by
          simp only [reflectLeft, hge, ↓reduceIte, hnext_y]
        have h2 : reflectLeft m h (ringNext m x) = h y := by
          simp only [reflectLeft, hnext_x_ge, ↓reduceIte, hrefl_next_x]
        rw [h1, h2] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_lt⟩, Ne.symm hne⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
        have hne2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
        have hx1_lt : x₁.val + 1 < 2 * m := by
          by_contra hnot
          have hxval : x₁.val = 2 * m - 1 := by omega
          have ha : reflectLeft m h x₁ = h ⟨0, by omega⟩ := by
            simp only [reflectLeft, h1, ↓reduceIte]; congr 1; ext; dsimp [ringReflect]; omega
          have hb : ringNext m x₁ = ⟨0, by omega⟩ := by
            ext; dsimp [ringNext]; rw [hxval]; have : 2 * m - 1 + 1 = 2 * m := by omega
            rw [this, Nat.mod_self]
          exact hne1 (by rw [ha, hb]; simp [reflectLeft, (by omega : 0 < m)])
        have hx2_lt : x₂.val + 1 < 2 * m := by
          by_contra hnot
          have hxval : x₂.val = 2 * m - 1 := by omega
          have ha : reflectLeft m h x₂ = h ⟨0, by omega⟩ := by
            simp only [reflectLeft, h2, ↓reduceIte]; congr 1; ext; dsimp [ringReflect]; omega
          have hb : ringNext m x₂ = ⟨0, by omega⟩ := by
            ext; dsimp [ringNext]; rw [hxval]; have : 2 * m - 1 + 1 = 2 * m := by omega
            rw [this, Nat.mod_self]
          exact hne2 (by rw [ha, hb]; simp [reflectLeft, (by omega : 0 < m)])
        have hv : 2 * m - 2 - x₁.val = 2 * m - 2 - x₂.val := congrArg Fin.val heq
        ext; omega
  have hR_bound : (J (reflectRight m h)).card ≤ 2 * (intR.filter (fun x => h x ≠ h (ringNext m x))).card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := J (reflectRight m h))
      (p := fun x : Fin (2 * m) => x.val < m)
    rw [← hsplit, Nat.two_mul (intR.filter (fun x => h x ≠ h (ringNext m x))).card]
    apply add_le_add
    · -- Map `x ∈ J(reflectRight h)` with `x.val < m` injectively into `intR.filter (jump h)` via `2m - 2 - x`
      refine Finset.card_le_card_of_injOn (fun x => ⟨2 * m - 2 - x.val, by omega⟩) ?_ ?_
      · intro x hx
        have ⟨hmem, hxlt⟩ := Finset.mem_filter.mp hx
        have hne := (Finset.mem_filter.mp hmem).2
        have hlt : x.val + 1 < m := by
          by_contra hnot
          have hxval : x.val = m - 1 := by omega
          have hnext_val : (ringNext m x).val = m := by
            dsimp [ringNext]; rw [hxval]; have : m - 1 + 1 = m := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have h1 : reflectRight m h x = h (ringNext m x) := by
            simp only [reflectRight, hxlt, ↓reduceIte]
            congr 1; ext; dsimp [ringReflect]; omega
          have h2 : reflectRight m h (ringNext m x) = h (ringNext m x) := by
            have hge : ¬ (ringNext m x).val < m := by omega
            simp [reflectRight, hge]
          exact hne (by rw [h1, h2])
        set y : Fin (2 * m) := ⟨2 * m - 2 - x.val, by omega⟩
        have hy_intR : m ≤ y.val ∧ y.val + 1 < 2 * m := by dsimp [y]; omega
        have hnext_y : ringNext m y = ringReflect m x := by
          ext; dsimp [ringNext, ringReflect, y]
          have : 2 * m - 2 - x.val + 1 = 2 * m - 1 - x.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hnext_x_lt : (ringNext m x).val < m := by
          dsimp [ringNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hrefl_next_x : ringReflect m (ringNext m x) = y := by
          ext; dsimp [ringReflect, ringNext, y]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h1 : reflectRight m h x = h (ringNext m y) := by
          simp only [reflectRight, hxlt, ↓reduceIte, hnext_y]
        have h2 : reflectRight m h (ringNext m x) = h y := by
          simp only [reflectRight, hnext_x_lt, ↓reduceIte, hrefl_next_x]
        rw [h1, h2] at hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_intR⟩, Ne.symm hne⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hv : 2 * m - 2 - x₁.val = 2 * m - 2 - x₂.val := congrArg Fin.val heq
        ext; omega
    · apply Finset.card_le_card
      intro x hx
      have ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
      have hne := (Finset.mem_filter.mp hmem).2
      have hx_lt : x.val + 1 < 2 * m := by
        by_contra hnot
        have hxval : x.val = 2 * m - 1 := by omega
        have hnext0 : ringNext m x = ⟨0, by omega⟩ := by
          ext; dsimp [ringNext]; rw [hxval]; have : 2 * m - 1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self]
        have h1 : reflectRight m h x = h x := by simp [reflectRight, hge]
        have h2 : reflectRight m h (ringNext m x) = h x := by
          rw [hnext0]; simp only [reflectRight, (by omega : 0 < m), ↓reduceIte]
          congr 1; ext; dsimp [ringReflect]; omega
        exact hne (by rw [h1, h2])
      have h1 : reflectRight m h x = h x := by simp [reflectRight, hge]
      have hnext_ge : ¬ (ringNext m x).val < m := by
        dsimp [ringNext]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : reflectRight m h (ringNext m x) = h (ringNext m x) := by simp [reflectRight, hnext_ge]
      rw [h1, h2] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, hx_lt⟩⟩, hne⟩
  -- Meanwhile, `intL.filter (jump h)`, `intR.filter (jump h)`, and `{⟨2m-1, _⟩}` are pairwise disjoint subsets of `J h`!
  have hseam_mem : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∈ J h := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hnext : ringNext m ⟨2 * m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; dsimp [ringNext]; have : 2 * m - 1 + 1 = 2 * m := by omega
      rw [this, Nat.mod_self]
    rw [hnext]
    exact hseam
  have hdisjLR : Disjoint (intL.filter (fun x => h x ≠ h (ringNext m x)))
      (intR.filter (fun x => h x ≠ h (ringNext m x))) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxL).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxR).1).2
    omega
  have hnotmem : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∉
      intL.filter (fun x => h x ≠ h (ringNext m x)) ∪
      intR.filter (fun x => h x ≠ h (ringNext m x)) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hL | hR
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2; dsimp at this; omega
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2; dsimp at this; omega
  have hsub : insert (⟨2 * m - 1, by omega⟩ : Fin (2 * m))
      (intL.filter (fun x => h x ≠ h (ringNext m x)) ∪
       intR.filter (fun x => h x ≠ h (ringNext m x))) ⊆ J h := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hU
    · exact hseam_mem
    · rcases Finset.mem_union.mp hU with hL | hR
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩
  have hcard_le : (intL.filter (fun x => h x ≠ h (ringNext m x))).card +
      (intR.filter (fun x => h x ≠ h (ringNext m x))).card + 1 ≤ (J h).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisjLR] at h1
    omega
  change (J (reflectLeft m h)).card + (J (reflectRight m h)).card < 2 * (J h).card
  omega

/-- Continuity of `ringZ m β ρ φ : (Fin (2 * m) → ℝ) → ℝ`. -/
lemma continuous_ringZ {S : Type*} [Fintype S] (m : ℕ) (β : ℝ) (ρ φ : S → ℝ) :
    Continuous (ringZ m β ρ φ) := by
  unfold ringZ
  fun_prop

/-- **Existence of a global maximizer of `ringZ m β ρ φ`** on `Fin (2 * m) → ℝ`
    when `m ≥ 1`, `β > 0`, `ρ ≥ 0`, `∑ ρ > 0`. -/
theorem ringZ_exists_global_max {S : Type*} [Fintype S] (m : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ φ : S → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s) :
    ∃ hMax : Fin (2 * m) → ℝ, ∀ h : Fin (2 * m) → ℝ, ringZ m β ρ φ h ≤ ringZ m β ρ φ hMax := by
  haveI : Nonempty S := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp [Finset.univ_eq_empty] at hρ_pos
  -- Step 1: `ringZ 0 > 0`
  have hZ0_pos : 0 < ringZ m β ρ φ 0 := by
    unfold ringZ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
      by_contra h
      push_neg at h
      have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => h s)
      linarith
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
      ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
  -- Step 2: Uniform bound `Mφ` on `|φ s|` and `Mtot = ∑_σ ∏_x ρ(σ x) > 0`
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ (fun s : S => |φ s|) Finset.univ_nonempty
  set Mφ : ℝ := |φ smax|
  have hMφ : ∀ s : S, |φ s| ≤ Mφ := fun s => hsmax s (Finset.mem_univ s)
  set Mtot : ℝ := ∑ σ : Fin (2 * m) → S, ∏ x : Fin (2 * m), ρ (σ x)
  have hMtot_pos : 0 < Mtot := by
    have hprod_eq : Mtot = (∑ s : S, ρ s) ^ (2 * m) := by
      dsimp [Mtot]
      rw [← Fintype.prod_sum]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    exact pow_pos hρ_pos _
  -- Step 3: Choose edge-jump threshold `E > 0` such that `Mtot * exp(-(β/2) E²) ≤ Z(0)`
  set E : ℝ := Real.sqrt (2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β) + 1
  have hE_pos : 0 < E := by positivity
  have hE_sq : 2 * Real.log (Mtot / ringZ m β ρ φ 0) / β ≤ E ^ 2 := by
    have h1 : 0 ≤ 2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β := by positivity
    have hsq : Real.sqrt (2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β) ^ 2 =
        2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β := Real.sq_sqrt h1
    have hle : Real.sqrt (2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β) ≤ E := by
      dsimp [E]; linarith
    have hle2 : 2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β ≤ E ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β)]
    have hmax : Real.log (Mtot / ringZ m β ρ φ 0) ≤ max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) :=
      le_max_right _ _
    have h3 : 2 * Real.log (Mtot / ringZ m β ρ φ 0) / β ≤
        2 * max 0 (Real.log (Mtot / ringZ m β ρ φ 0)) / β := by
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    linarith
  have hdecay : Mtot * Real.exp (-(β / 2) * E ^ 2) ≤ ringZ m β ρ φ 0 := by
    have hexp_le : -(β / 2) * E ^ 2 ≤ -Real.log (Mtot / ringZ m β ρ φ 0) := by
      have h1 := (div_le_iff₀ hβ).mp hE_sq
      linarith
    calc Mtot * Real.exp (-(β / 2) * E ^ 2)
        ≤ Mtot * Real.exp (-Real.log (Mtot / ringZ m β ρ φ 0)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hMtot_pos.le
      _ = Mtot * (Mtot / ringZ m β ρ φ 0)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hMtot_pos hZ0_pos)]
      _ = ringZ m β ρ φ 0 := by field_simp [hMtot_pos.ne', hZ0_pos.ne']
  -- Step 4: Any `h` with some edge jump `|h x - h (ringNext m x)| ≥ 2 Mφ + E` has `Z(h) ≤ Z(0)`
  set R : ℝ := (2 * m : ℝ) * (2 * Mφ + E)
  have hR_nonneg : 0 ≤ R := by
    have hMφ0 : 0 ≤ Mφ := abs_nonneg _
    positivity
  -- Compact closed ball `K = Metric.closedBall (0 : Fin (2 * m) → ℝ) R`
  have hK_compact : IsCompact (Metric.closedBall (0 : Fin (2 * m) → ℝ) R) :=
    isCompact_closedBall 0 R
  have h0_mem : (0 : Fin (2 * m) → ℝ) ∈ Metric.closedBall (0 : Fin (2 * m) → ℝ) R :=
    Metric.mem_closedBall_self hR_nonneg
  obtain ⟨hMax, _, hMax_isMax⟩ :=
    hK_compact.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_ringZ m β ρ φ).continuousOn
  refine ⟨hMax, fun h => ?_⟩
  -- Shift `h` by `-h ⟨0, _⟩` so `h' ⟨0, _⟩ = 0`
  let h' : Fin (2 * m) → ℝ := fun x => h x + (-h ⟨0, by omega⟩)
  have hZ_eq : ringZ m β ρ φ h' = ringZ m β ρ φ h := ringZ_add_const m β ρ φ h _
  rw [← hZ_eq]
  by_cases hbig : ∃ x : Fin (2 * m), 2 * Mφ + E ≤ |h' x - h' (ringNext m x)|
  · rcases hbig with ⟨x₀, hx₀⟩
    have hZ_le_Z0 : ringZ m β ρ φ h' ≤ ringZ m β ρ φ 0 := by
      have hterm : ∀ σ : Fin (2 * m) → S,
          (∏ x : Fin (2 * m), ρ (σ x)) *
            Real.exp (-(β / 2) * ∑ x : Fin (2 * m),
              (φ (σ x) - φ (σ (ringNext m x)) - (h' x - h' (ringNext m x))) ^ 2) ≤
          (∏ x : Fin (2 * m), ρ (σ x)) * Real.exp (-(β / 2) * E ^ 2) := by
        intro σ
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => hρ _))
        apply Real.exp_le_exp.mpr
        have hsingle : E ^ 2 ≤ (φ (σ x₀) - φ (σ (ringNext m x₀)) - (h' x₀ - h' (ringNext m x₀))) ^ 2 := by
          have habs : E ≤ |φ (σ x₀) - φ (σ (ringNext m x₀)) - (h' x₀ - h' (ringNext m x₀))| := by
            have h1 : |φ (σ x₀) - φ (σ (ringNext m x₀))| ≤ 2 * Mφ := by
              calc |φ (σ x₀) - φ (σ (ringNext m x₀))|
                  ≤ |φ (σ x₀)| + |φ (σ (ringNext m x₀))| := abs_sub _ _
                _ ≤ Mφ + Mφ := add_le_add (hMφ _) (hMφ _)
                _ = 2 * Mφ := by ring
            have htri := abs_sub_abs_le_abs_sub (h' x₀ - h' (ringNext m x₀)) (φ (σ x₀) - φ (σ (ringNext m x₀)))
            rw [abs_sub_comm (h' x₀ - h' (ringNext m x₀)) (φ (σ x₀) - φ (σ (ringNext m x₀)))] at htri
            linarith
          nlinarith [sq_abs (φ (σ x₀) - φ (σ (ringNext m x₀)) - (h' x₀ - h' (ringNext m x₀)))]
        have hsum_ge : E ^ 2 ≤ ∑ x : Fin (2 * m),
            (φ (σ x) - φ (σ (ringNext m x)) - (h' x - h' (ringNext m x))) ^ 2 :=
          le_trans hsingle (Finset.single_le_sum (f := fun x =>
            (φ (σ x) - φ (σ (ringNext m x)) - (h' x - h' (ringNext m x))) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ x₀))
        exact mul_le_mul_of_nonpos_left hsum_ge (by linarith : -(β / 2) ≤ 0)
      calc ringZ m β ρ φ h'
          ≤ ∑ σ : Fin (2 * m) → S, (∏ x : Fin (2 * m), ρ (σ x)) * Real.exp (-(β / 2) * E ^ 2) :=
            Finset.sum_le_sum (fun σ _ => hterm σ)
        _ = Mtot * Real.exp (-(β / 2) * E ^ 2) := by rw [← Finset.sum_mul]
        _ ≤ ringZ m β ρ φ 0 := hdecay
    exact le_trans hZ_le_Z0 (hMax_isMax h0_mem)
  · push_neg at hbig
    -- Every edge jump is `< 2 Mφ + E`, and `h' 0 = 0`, so `|h' x| ≤ R` for all `x`!
    have hmem : h' ∈ Metric.closedBall (0 : Fin (2 * m) → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
      intro x
      rw [Real.norm_eq_abs]
      -- Induction on `n = x.val`
      suffices ∀ (n : ℕ) (hn : n < 2 * m), |h' ⟨n, hn⟩| ≤ (n : ℝ) * (2 * Mφ + E) by
        have h1 := this x.val x.isLt
        have h2 : (x.val : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast x.isLt.le
        have hMφ0 : 0 ≤ Mφ := abs_nonneg _
        calc |h' x| ≤ (x.val : ℝ) * (2 * Mφ + E) := h1
          _ ≤ (2 * m : ℝ) * (2 * Mφ + E) := mul_le_mul_of_nonneg_right h2 (by linarith)
      intro n
      induction n with
      | zero =>
        intro hn
        have h0 : h' ⟨0, hn⟩ = 0 := by simp [h']
        rw [h0, abs_zero]
        simp
      | succ n ih =>
        intro hn
        have hn' : n < 2 * m := by omega
        have hnext : ringNext m ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
          ext; dsimp [ringNext]; rw [Nat.mod_eq_of_lt hn]
        have hstep := (hbig ⟨n, hn'⟩).le
        rw [hnext] at hstep
        have hprev := ih hn'
        have htri : |h' ⟨n + 1, hn⟩| ≤ |h' ⟨n, hn'⟩| + |h' ⟨n, hn'⟩ - h' ⟨n + 1, hn⟩| := by
          have hrew : h' ⟨n + 1, hn⟩ = h' ⟨n, hn'⟩ - (h' ⟨n, hn'⟩ - h' ⟨n + 1, hn⟩) := by ring
          conv_lhs => rw [hrew]
          exact abs_sub (h' ⟨n, hn'⟩) (h' ⟨n, hn'⟩ - h' ⟨n + 1, hn⟩)
        push_cast
        linarith
    exact hMax_isMax hmem

/-- **Fröhlich–Simon–Spencer (1976) Theorem 2.1 (Gaussian Domination on the Even Ring)**:
    for every `m ≥ 1`, `β > 0`, nonnegative single-site weight `ρ` with `∑ ρ > 0`,
    any spin observable `φ : S → ℝ`, and ANY external source `h : Fin (2 * m) → ℝ`,
    `ringZ m β ρ φ h ≤ ringZ m β ρ φ 0`. -/
theorem fss76_gaussian_domination_ring {S : Type*} [Fintype S] (m : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ φ : S → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (h : Fin (2 * m) → ℝ) :
    ringZ m β ρ φ h ≤ ringZ m β ρ φ 0 := by
  classical
  -- Existence of a global maximizer `hMax`
  obtain ⟨hMax, hMax_glob⟩ := ringZ_exists_global_max m hm hβ ρ φ hρ hρ_pos
  set M := ringZ m β ρ φ hMax
  -- `M > 0` because `ringZ 0 > 0`
  have hZ0_pos : 0 < ringZ m β ρ φ 0 := by
    unfold ringZ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
      by_contra hall
      push_neg at hall
      have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
      linarith
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
      ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hZ0_pos (hMax_glob 0)
  -- Pick a global maximizer with minimal `jumpCount` via `Nat.find`
  have hex_k : ∃ k : ℕ, ∃ g : Fin (2 * m) → ℝ, ringZ m β ρ φ g = M ∧ jumpCount m g = k :=
    ⟨jumpCount m hMax, hMax, rfl, rfl⟩
  let kMin := Nat.find hex_k
  obtain ⟨g, hg_max, hg_k⟩ := Nat.find_spec hex_k
  -- Prove `kMin = 0` by contradiction using translation + reflection inequality!
  have hkMin_zero : kMin = 0 := by
    by_contra hkpos
    -- Since `jumpCount m g = kMin > 0`, some edge `x₀` has a jump `g x₀ ≠ g (ringNext m x₀)`
    have hnonempty : (Finset.univ.filter (fun x : Fin (2 * m) => g x ≠ g (ringNext m x))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have : jumpCount m g = 0 := by unfold jumpCount; rw [hempty, Finset.card_empty]
      omega
    rcases hnonempty with ⟨x₀, hx₀⟩
    have hx₀_ne : g x₀ ≠ g (ringNext m x₀) := (Finset.mem_filter.mp hx₀).2
    -- Translate `g` so the jump lands on `(2m - 1, 0)`!
    let s : ℕ := x₀.val + 1
    let g' : Fin (2 * m) → ℝ := fun x => g (ringShift m s x)
    have hg'_max : ringZ m β ρ φ g' = M := by
      rw [ringZ_shift_invariant, hg_max]
    have hg'_k : jumpCount m g' = kMin := by
      rw [jumpCount_shift, hg_k]
    have hseam : g' ⟨2 * m - 1, by omega⟩ ≠ g' ⟨0, by omega⟩ := by
      have h1 : ringShift m s ⟨2 * m - 1, by omega⟩ = x₀ := by
        ext; dsimp [ringShift, s]
        have hx := x₀.isLt
        have : 2 * m - 1 + (x₀.val + 1) = x₀.val + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      have h2 : ringShift m s ⟨0, by omega⟩ = ringNext m x₀ := by
        ext; dsimp [ringShift, ringNext, s]
        rw [Nat.zero_add]
      dsimp [g']
      rw [h1, h2]
      exact hx₀_ne
    -- Apply `ringZ_reflection_ineq` to `g'`: both `reflectLeft m g'` and `reflectRight m g'` must achieve `M`!
    have hrefl := ringZ_reflection_ineq m hm β hβ.le ρ φ g'
    rw [hg'_max] at hrefl
    have hL_le : ringZ m β ρ φ (reflectLeft m g') ≤ M := hMax_glob _
    have hR_le : ringZ m β ρ φ (reflectRight m g') ≤ M := hMax_glob _
    have hL_nonneg : 0 ≤ ringZ m β ρ φ (reflectLeft m g') := by
      unfold ringZ
      exact Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le
    have hR_nonneg : 0 ≤ ringZ m β ρ φ (reflectRight m g') := by
      unfold ringZ
      exact Finset.sum_nonneg fun σ _ =>
        mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le
    have hL_eq : ringZ m β ρ φ (reflectLeft m g') = M := by nlinarith
    have hR_eq : ringZ m β ρ φ (reflectRight m g') = M := by nlinarith
    -- By `jumpCount_reflect_sum_lt`, one of `reflectLeft m g'` or `reflectRight m g'` has `jumpCount < kMin`!
    have hlt := jumpCount_reflect_sum_lt m hm g' hseam
    rw [hg'_k] at hlt
    have hmin_lt : jumpCount m (reflectLeft m g') < kMin ∨ jumpCount m (reflectRight m g') < kMin := by
      omega
    rcases hmin_lt with hL_lt | hR_lt
    · exact Nat.find_min hex_k hL_lt ⟨reflectLeft m g', hL_eq, rfl⟩
    · exact Nat.find_min hex_k hR_lt ⟨reflectRight m g', hR_eq, rfl⟩
  -- Since `jumpCount m g = 0`, `g` is constant (`g x = g 0`), so `ringZ g = ringZ 0`!
  have hg_const : ∀ x : Fin (2 * m), g x = g ⟨0, by omega⟩ := by
    have hzero : jumpCount m g = 0 := by rw [hg_k]; exact hkMin_zero
    have hnojump : ∀ x : Fin (2 * m), g x = g (ringNext m x) := by
      intro x
      by_contra hne
      have hmem : x ∈ Finset.univ.filter (fun y : Fin (2 * m) => g y ≠ g (ringNext m y)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos : 0 < jumpCount m g := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    suffices ∀ (n : ℕ) (hn : n < 2 * m), g ⟨n, hn⟩ = g ⟨0, by omega⟩ by
      intro x; exact this x.val x.isLt
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < 2 * m := by omega
      have hstep := hnojump ⟨n, hn'⟩
      have hnext : ringNext m ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
        ext; dsimp [ringNext]; rw [Nat.mod_eq_of_lt hn]
      rw [hnext] at hstep
      rw [← hstep, ih hn']
  have hZg_eq_Z0 : ringZ m β ρ φ g = ringZ m β ρ φ 0 := by
    have hfun : g = fun x => (0 : Fin (2 * m) → ℝ) x + g ⟨0, by omega⟩ := by
      funext x; simp [hg_const x]
    rw [hfun]
    exact ringZ_add_const m β ρ φ 0 (g ⟨0, by omega⟩)
  calc ringZ m β ρ φ h ≤ M := hMax_glob h
    _ = ringZ m β ρ φ g := hg_max.symm
    _ = ringZ m β ρ φ 0 := hZg_eq_Z0

end GaussianDominationProof

/-! ### Part 4: Discrete Green's Identity & Exact MGF Form of [FSS76, Theorem 2.1] -/

section MGFInfraredForm

/-- Discrete ring Laplacian `(-Δ h)(x) = 2 h(x) - h(x + 1) - h(x - 1)` on `Fin (2 * m)`. -/
def ringNegLaplacian (m : ℕ) (h : Fin (2 * m) → ℝ) (x : Fin (2 * m)) : ℝ :=
  2 * h x - h (ringNext m x) - h (ringPrev m x)

/-- **Discrete summation by parts on `Fin (2 * m)`**:
    `∑ x, (a x - a (x+1)) * (b x - b (x+1)) = ∑ x, a x * (-Δ b) x`. -/
theorem ring_summation_by_parts (m : ℕ) (a b : Fin (2 * m) → ℝ) :
    ∑ x : Fin (2 * m), (a x - a (ringNext m x)) * (b x - b (ringNext m x)) =
      ∑ x : Fin (2 * m), a x * ringNegLaplacian m b x := by
  have hexpand : ∀ x : Fin (2 * m),
      (a x - a (ringNext m x)) * (b x - b (ringNext m x)) =
      (a x * b x - a x * b (ringNext m x)) +
      (a (ringNext m x) * b (ringNext m x) - a (ringNext m x) * b x) := by
    intro x; ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hshift :
      ∑ x : Fin (2 * m), (a (ringNext m x) * b (ringNext m x) - a (ringNext m x) * b x) =
      ∑ x : Fin (2 * m), (a x * b x - a x * b (ringPrev m x)) := by
    refine Fintype.sum_equiv (ringNextEquiv m) _ _ fun x => ?_
    change a (ringNext m x) * b (ringNext m x) - a (ringNext m x) * b x =
      a (ringNext m x) * b (ringNext m x) - a (ringNext m x) * b (ringPrev m (ringNext m x))
    rw [ringPrev_ringNext]
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ringNegLaplacian
  ring

/-- **Exact MGF Form of [FSS76, Theorem 2.1] (Gaussian Domination)**:
    `∑_σ P_0(σ) * exp(β * ∑_x φ(σ_x) * (-Δ h)_x) ≤ exp((β / 2) * ∑_x (h_x - h_{x+1})²)`. -/
theorem fss76_mgf_bound_ring {S : Type*} [Fintype S] (m : ℕ) (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 < β) (ρ φ : S → ℝ)
    (hρ : ∀ s, 0 ≤ ρ s) (hρ_pos : 0 < ∑ s : S, ρ s)
    (h : Fin (2 * m) → ℝ) :
    (∑ σ : Fin (2 * m) → S,
      ((∏ x : Fin (2 * m), ρ (σ x)) *
        Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x))) ^ 2) /
        ringZ m β ρ φ 0) *
      Real.exp (β * ∑ x : Fin (2 * m), φ (σ x) * ringNegLaplacian m h x)) ≤
    Real.exp ((β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2) := by
  have hdom := fss76_gaussian_domination_ring m hm hβ ρ φ hρ hρ_pos h
  have hZ0_pos : 0 < ringZ m β ρ φ 0 := by
    unfold ringZ
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < ρ s₀ := by
      by_contra hall
      push_neg at hall
      have : ∑ s : S, ρ s ≤ 0 := Finset.sum_nonpos (fun s _ => hall s)
      linarith
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ _)) (Real.exp_pos _).le)
      ⟨fun _ => s₀, Finset.mem_univ _, mul_pos (Finset.prod_pos (fun _ _ => hs₀)) (Real.exp_pos _)⟩
  -- Rewrite `ringZ h` as `exp(-(β/2) ‖∇h‖²) * ∑_σ w_0(σ) * exp(β ⟨φ(σ), (-Δ) h⟩)`
  have hfactor :
      ringZ m β ρ φ h =
      Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2) *
        ∑ σ : Fin (2 * m) → S,
          ((∏ x : Fin (2 * m), ρ (σ x)) *
            Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x))) ^ 2)) *
          Real.exp (β * ∑ x : Fin (2 * m), φ (σ x) * ringNegLaplacian m h x) := by
    unfold ringZ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hexp_eq :
        Real.exp (-(β / 2) * ∑ x : Fin (2 * m),
          (φ (σ x) - φ (σ (ringNext m x)) - (h x - h (ringNext m x))) ^ 2) =
        Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2) *
        Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x))) ^ 2) *
        Real.exp (β * ∑ x : Fin (2 * m), φ (σ x) * ringNegLaplacian m h x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsq : ∀ x : Fin (2 * m),
          (φ (σ x) - φ (σ (ringNext m x)) - (h x - h (ringNext m x))) ^ 2 =
          (φ (σ x) - φ (σ (ringNext m x))) ^ 2 -
          2 * ((φ (σ x) - φ (σ (ringNext m x))) * (h x - h (ringNext m x))) +
          (h x - h (ringNext m x)) ^ 2 := by
        intro x; ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [ring_summation_by_parts m (fun x => φ (σ x)) h]
      ring
    rw [hexp_eq]
    ring
  rw [hfactor] at hdom
  have hdiv_sum :
      (∑ σ : Fin (2 * m) → S,
        ((∏ x : Fin (2 * m), ρ (σ x)) *
          Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x))) ^ 2) /
          ringZ m β ρ φ 0) *
        Real.exp (β * ∑ x : Fin (2 * m), φ (σ x) * ringNegLaplacian m h x)) =
      (∑ σ : Fin (2 * m) → S,
        ((∏ x : Fin (2 * m), ρ (σ x)) *
          Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (φ (σ x) - φ (σ (ringNext m x))) ^ 2)) *
        Real.exp (β * ∑ x : Fin (2 * m), φ (σ x) * ringNegLaplacian m h x)) /
      ringZ m β ρ φ 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hdiv_sum, div_le_iff₀ hZ0_pos]
  have hexp_pos : 0 < Real.exp ((β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2) :=
    Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hdom hexp_pos.le
  have hcancel :
      Real.exp ((β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2) *
      Real.exp (-(β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2) = 1 := by
    rw [← Real.exp_add]
    have : (β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2 +
        -(β / 2) * ∑ x : Fin (2 * m), (h x - h (ringNext m x)) ^ 2 = 0 := by ring
    rw [this, Real.exp_zero]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith

end MGFInfraredForm

end SlabPercolation
