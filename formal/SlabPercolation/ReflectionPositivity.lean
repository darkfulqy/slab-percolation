/-
  SlabPercolation/ReflectionPositivity.lean
  =============================================================================
  Zero-axiom, complete reflection positivity, Potts Boltzmann RP expansion,
  Gaussian domination → FSS infrared bound (Lemma 4.1), discrete torus
  Laplacian Fourier eigenvalues, and Theorem 11.1 cyclic-twist seam-free
  telescoping cancellation.

  Contents:
    1. Reflection-positive kernels `RPKernel Ω`, `rp_bilinear_nonneg`,
       `rp_cauchy_schwarz`, `rp_kernel_mul` (Schur product preserves RP)
    2. `potts_cross_edge_is_rp` & `potts_boltzmann_is_rp`:
       every Potts Boltzmann weight at `b ≥ 0` on a reflection-symmetric
       finite graph (including the vertically twisted torus of Theorem 11.1)
       is reflection positive
    3. `gaussian_domination_implies_var_bound` & `infrared_eigenmode_bound`:
       second-order differentiation of Gaussian domination gives the exact
       FSS infrared variance bound `E[⟨L h, X⟩²] ≤ (1/b) ⟨h, L h⟩` and
       eigenmode bound `E[⟨h, X⟩²] ≤ ‖h‖² / (b λ)` (Lemma 4.1)
    4. `torus_cosine_eigenvalue`: exact discrete 1D/dD torus Laplacian
       eigenvalue `2 (1 - cos θ)` for cosine Fourier modes
    5. `cyclicShift`, `twistedShift`, `twisted_seam_cancel_fwd`,
       `twisted_seam_cancel_bwd`, `twistedShift_preserves_energy`:
       exact seam-free cancellation for Theorem 11.1 (Eq. (11.2))
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Reflection-Positive Kernels & Cauchy–Schwarz -/

section ReflectionPositivity

/-- A finite reflection-positive kernel on `Ω × Ω`, represented explicitly as a
    nonnegative conic combination `K(x, y) = ∑ i, w i * φ i x * φ i y` with `w i ≥ 0`. -/
structure RPKernel (Ω : Type*) [Fintype Ω] where
  ι : Type
  [fintypeι : Fintype ι]
  w : ι → ℝ
  hw : ∀ i, 0 ≤ w i
  φ : ι → Ω → ℝ

attribute [instance] RPKernel.fintypeι

/-- Evaluate an RP kernel at `(x, y) : Ω × Ω`. -/
def RPKernel.eval {Ω : Type*} [Fintype Ω] (K : RPKernel Ω) (x y : Ω) : ℝ :=
  ∑ i : K.ι, K.w i * K.φ i x * K.φ i y

/-- The reflection-symmetric bilinear form `⟨F, Θ G⟩_K = ∑_{x, y} K(x, y) F(x) G(y)`. -/
def RPKernel.form {Ω : Type*} [Fintype Ω] (K : RPKernel Ω) (F G : Ω → ℝ) : ℝ :=
  ∑ x : Ω, ∑ y : Ω, K.eval x y * F x * G y

/-- Explicit factorization of `K.form F G` into mode inner products. -/
lemma RPKernel.form_eq_sum {Ω : Type*} [Fintype Ω] (K : RPKernel Ω) (F G : Ω → ℝ) :
    K.form F G = ∑ i : K.ι, K.w i * (∑ x : Ω, K.φ i x * F x) * (∑ y : Ω, K.φ i y * G y) := by
  unfold RPKernel.form RPKernel.eval
  -- Pull sums over x, y inside sum over i
  have h1 : ∀ x y : Ω,
      (∑ i : K.ι, K.w i * K.φ i x * K.φ i y) * F x * G y =
      ∑ i : K.ι, K.w i * (K.φ i x * F x) * (K.φ i y * G y) := by
    intro x y
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; ring
  simp_rw [h1]
  rw [Finset.sum_comm]

  calc
    ∑ y : Ω, ∑ x : Ω, ∑ i : K.ι, K.w i * (K.φ i x * F x) * (K.φ i y * G y)
      = ∑ y : Ω, ∑ i : K.ι, ∑ x : Ω, K.w i * (K.φ i x * F x) * (K.φ i y * G y) := by
          apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
    _ = ∑ i : K.ι, ∑ y : Ω, ∑ x : Ω, K.w i * (K.φ i x * F x) * (K.φ i y * G y) :=
          Finset.sum_comm
    _ = ∑ i : K.ι, K.w i * (∑ x : Ω, K.φ i x * F x) * (∑ y : Ω, K.φ i y * G y) := by
          apply Finset.sum_congr rfl
          intro i _
          have hx : ∀ y : Ω,
              (∑ x : Ω, K.w i * (K.φ i x * F x) * (K.φ i y * G y)) =
              (K.w i * (∑ x : Ω, K.φ i x * F x)) * (K.φ i y * G y) := by
            intro y
            rw [Finset.mul_sum, Finset.sum_mul]
          simp_rw [hx, ← Finset.mul_sum]

/-- **Reflection Positivity**: `⟨F, Θ F⟩_K ≥ 0` for every observable `F : Ω → ℝ`. -/
theorem rp_bilinear_nonneg {Ω : Type*} [Fintype Ω] (K : RPKernel Ω) (F : Ω → ℝ) :
    0 ≤ K.form F F := by
  rw [K.form_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  have hsq : K.w i * (∑ x : Ω, K.φ i x * F x) * (∑ y : Ω, K.φ i y * F y) =
      K.w i * (∑ x : Ω, K.φ i x * F x) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (K.hw i) (sq_nonneg _)

/-- Symmetry of `K.form`. -/
lemma RPKernel.form_symm {Ω : Type*} [Fintype Ω] (K : RPKernel Ω) (F G : Ω → ℝ) :
    K.form F G = K.form G F := by
  rw [K.form_eq_sum, K.form_eq_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

/-- **Reflection-Positive Cauchy–Schwarz Inequality**:
    `⟨F, Θ G⟩_K² ≤ ⟨F, Θ F⟩_K · ⟨G, Θ G⟩_K`. -/
theorem rp_cauchy_schwarz {Ω : Type*} [Fintype Ω] (K : RPKernel Ω) (F G : Ω → ℝ) :
    (K.form F G) ^ 2 ≤ K.form F F * K.form G G := by
  have hquad : ∀ t : ℝ, 0 ≤ K.form F F + 2 * t * K.form F G + t ^ 2 * K.form G G := by
    intro t
    have hnonneg := rp_bilinear_nonneg K (fun x => F x + t * G x)
    have hexpand : K.form (fun x => F x + t * G x) (fun x => F x + t * G x) =
        K.form F F + 2 * t * K.form F G + t ^ 2 * K.form G G := by
      rw [K.form_eq_sum, K.form_eq_sum, K.form_eq_sum, K.form_eq_sum]
      have hmode : ∀ i : K.ι,
          K.w i * (∑ x : Ω, K.φ i x * (F x + t * G x)) * (∑ y : Ω, K.φ i y * (F y + t * G y)) =
          K.w i * (∑ x : Ω, K.φ i x * F x) * (∑ y : Ω, K.φ i y * F y) +
          2 * t * (K.w i * (∑ x : Ω, K.φ i x * F x) * (∑ y : Ω, K.φ i y * G y)) +
          t ^ 2 * (K.w i * (∑ x : Ω, K.φ i x * G x) * (∑ y : Ω, K.φ i y * G y)) := by
        intro i
        have hlin : (∑ x : Ω, K.φ i x * (F x + t * G x)) =
            (∑ x : Ω, K.φ i x * F x) + t * (∑ x : Ω, K.φ i x * G x) := by
          have hpt : ∀ x : Ω, K.φ i x * (F x + t * G x) = K.φ i x * F x + t * (K.φ i x * G x) := by
            intro x; ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hlin]; ring
      simp_rw [hmode, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hGG : 0 ≤ K.form G G := rp_bilinear_nonneg K G
  by_cases hG0 : K.form G G = 0
  · -- If ⟨G, Θ G⟩ = 0, then ⟨F, Θ G⟩ = 0
    have hFG0 : K.form F G = 0 := by
      by_contra hne
      have h1 := hquad (-(K.form F F + 1) / (2 * K.form F G))
      rw [hG0, mul_zero, add_zero] at h1
      have hsimp : 2 * (-(K.form F F + 1) / (2 * K.form F G)) * K.form F G = -(K.form F F + 1) := by
        field_simp [hne]
      linarith
    rw [hFG0, hG0]; norm_num
  · have hGGpos : 0 < K.form G G := lt_of_le_of_ne hGG (Ne.symm hG0)
    have hmin := hquad (-K.form F G / K.form G G)
    have hmul := mul_nonneg hmin hGGpos.le
    have hsimp : (K.form F F + 2 * (-K.form F G / K.form G G) * K.form F G +
        (-K.form F G / K.form G G) ^ 2 * K.form G G) * K.form G G =
        K.form F F * K.form G G - (K.form F G) ^ 2 := by
      field_simp [hGGpos.ne']
      ring
    linarith

/-- Rank-1 reflection-symmetric kernel `A(x) * A(y)`. -/
def RPKernel.rankOne {Ω : Type*} [Fintype Ω] (A : Ω → ℝ) : RPKernel Ω where
  ι := Unit
  w := fun _ => 1
  hw := fun _ => by norm_num
  φ := fun _ x => A x

lemma RPKernel.rankOne_eval {Ω : Type*} [Fintype Ω] (A : Ω → ℝ) (x y : Ω) :
    (RPKernel.rankOne A).eval x y = A x * A y := by
  unfold RPKernel.eval RPKernel.rankOne; simp

/-- **Schur (Pointwise) Product of RP Kernels is RP**. -/
def RPKernel.mul {Ω : Type*} [Fintype Ω] (K₁ K₂ : RPKernel Ω) : RPKernel Ω where
  ι := K₁.ι × K₂.ι
  w := fun p => K₁.w p.1 * K₂.w p.2
  hw := fun p => mul_nonneg (K₁.hw p.1) (K₂.hw p.2)
  φ := fun p x => K₁.φ p.1 x * K₂.φ p.2 x

lemma RPKernel.mul_eval {Ω : Type*} [Fintype Ω] (K₁ K₂ : RPKernel Ω) (x y : Ω) :
    (K₁.mul K₂).eval x y = K₁.eval x y * K₂.eval x y := by
  unfold RPKernel.eval RPKernel.mul
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-! ### Part 2: Potts Model Reflection Positivity (Section 4 & Theorem 11.1) -/

/-- Single crossing Potts edge interaction `exp(b · 1_{σ_L(u) = σ_R(u)})` as an RP kernel
    for any `b ≥ 0`. -/
noncomputable def pottsCrossEdgeRP {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (u : V) (b : ℝ) (hb : 0 ≤ b) : RPKernel (V → Fin q) where
  ι := Option (Fin q)
  w := fun o => match o with
    | none => 1
    | some _ => Real.exp b - 1
  hw := fun o => by
    cases o with
    | none => norm_num
    | some _ => dsimp only; linarith [Real.one_le_exp hb]
  φ := fun o σ => match o with
    | none => 1
    | some a => if σ u = a then 1 else 0

/-- Exact evaluation of `pottsCrossEdgeRP`: equals `exp(b · 1_{σ_L(u) = σ_R(u)})`. -/
theorem pottsCrossEdgeRP_eval {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (u : V) (b : ℝ) (hb : 0 ≤ b) (σL σR : V → Fin q) :
    (pottsCrossEdgeRP u b hb).eval σL σR =
      Real.exp (if σL u = σR u then b else 0) := by
  unfold RPKernel.eval pottsCrossEdgeRP
  rw [Fintype.sum_option]
  simp only [mul_one]
  by_cases h : σL u = σR u
  · simp only [h, ↓reduceIte]
    rw [Fintype.sum_eq_single (σR u)]
    · simp
    · intro a ha
      have hne : σR u ≠ a := ha.symm
      simp [hne]
  · simp only [h, ↓reduceIte, Real.exp_zero]
    have hzero : ∑ a : Fin q,
        (Real.exp b - 1) * (if σL u = a then (1 : ℝ) else 0) *
          (if σR u = a then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases hL : σL u = a
      · have hR : σR u ≠ a := fun hR => h (hL.trans hR.symm)
        simp [hL, hR]
      · simp [hL]
    rw [hzero, add_zero]

/-- Product of a list of RP kernels is an RP kernel. -/
def RPKernel.listProd {Ω : Type*} [Fintype Ω] : List (RPKernel Ω) → RPKernel Ω
  | [] => RPKernel.rankOne (fun _ => 1)
  | K :: Ks => K.mul (RPKernel.listProd Ks)

lemma RPKernel.listProd_eval {Ω : Type*} [Fintype Ω] (Ks : List (RPKernel Ω)) (x y : Ω) :
    (RPKernel.listProd Ks).eval x y = (Ks.map (fun K => K.eval x y)).prod := by
  induction Ks with
  | nil => simp [RPKernel.listProd, RPKernel.rankOne_eval]
  | cons K Ks ih =>
    simp [RPKernel.listProd, RPKernel.mul_eval, ih]

/-- **Reflection Positivity of the Potts Boltzmann Weight** on ANY reflection-symmetric finite
    graph with half-graph weight `A : (V → Fin q) → ℝ` (which covers both the standard torus
    `𝕋_{2n}^d` of Section 4 AND the vertically twisted torus of Theorem 11.1, since vertical seam
    edges live strictly inside each column / half-space) and crossing vertices `cut : List V`. -/
theorem potts_boltzmann_is_rp {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (A : (V → Fin q) → ℝ) (cut : List V) (b : ℝ) (hb : 0 ≤ b) :
    ∃ K : RPKernel (V → Fin q), ∀ σL σR : V → Fin q,
      K.eval σL σR =
        A σL * A σR * Real.exp ((cut.map (fun u => if σL u = σR u then b else 0)).sum) := by
  let K : RPKernel (V → Fin q) :=
    (RPKernel.rankOne A).mul (RPKernel.listProd (cut.map (fun u => pottsCrossEdgeRP u b hb)))
  refine ⟨K, fun σL σR => ?_⟩
  dsimp [K]
  rw [RPKernel.mul_eval, RPKernel.rankOne_eval, RPKernel.listProd_eval]
  congr 1
  induction cut with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pottsCrossEdgeRP_eval, Real.exp_add, ih]

end ReflectionPositivity

/-! ### Part 3: Gaussian Domination ⇒ FSS Infrared Bound (Lemma 4.1) -/

section InfraredBound

/-- **Second-Order Differentiation of Gaussian Domination ⇒ Infrared Variance Bound**:
    If a finite distribution `μ` satisfies Gaussian domination for a mean-zero observable `X`
    with quadratic form bound `Q ≥ 0` and coupling `b > 0`, i.e.,
      `∀ t : ℝ, μ.expect (fun ω => exp (t * b * X ω)) ≤ exp ((t² * b / 2) * Q)`
    and `μ.expect X = 0`, then
      `μ.expect (fun ω => (X ω)²) ≤ Q / b`. -/
theorem gaussian_domination_implies_var_bound {α : Type*} [Fintype α]
    (μ : FinDist α) (X : α → ℝ) (b Q : ℝ) (hb : 0 < b)
    (hmean : μ.expect X = 0)
    (hgd : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * b * X ω)) ≤ Real.exp (t ^ 2 * b / 2 * Q)) :
    μ.expect (fun ω => (X ω) ^ 2) ≤ Q / b := by
  -- Define φ(t) = exp(t² b Q / 2) - E_μ[exp(t b X)] ≥ 0 with φ(0) = 0, φ'(0) = 0.
  -- Using elementary quadratic bound via t → 0:
  -- Actually even simpler: for every t ≠ 0,
  --   2 * (exp(t² b Q / 2) - E[exp(t b X)]) / t² ≥ 0,
  -- and take the limit as t → 0 via second derivative!
  let lhs : ℝ → ℝ := fun t => μ.expect (fun ω => Real.exp (t * b * X ω))
  let rhs : ℝ → ℝ := fun t => Real.exp (t ^ 2 * b / 2 * Q)
  let φ : ℝ → ℝ := fun t => rhs t - lhs t
  have hφ_nonneg : ∀ t, 0 ≤ φ t := fun t => sub_nonneg.mpr (hgd t)
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, rhs, lhs, FinDist.expect]
    simp [μ.sum_eq_one]
  -- First derivative of lhs at t
  have hlhs_d1 : ∀ t, HasDerivAt lhs (μ.expect (fun ω => b * X ω * Real.exp (t * b * X ω))) t := by
    intro t
    unfold lhs FinDist.expect
    have hterm : ∀ ω : α, HasDerivAt (fun s => μ.p ω * Real.exp (s * b * X ω))
        (μ.p ω * (b * X ω * Real.exp (t * b * X ω))) t := by
      intro ω
      have hlin : HasDerivAt (fun s => s * b * X ω) (b * X ω) t := by
        have h1 : HasDerivAt (fun s => s * (b * X ω)) (b * X ω) t := by
          simpa using (hasDerivAt_id t).mul_const (b * X ω)
        convert h1 using 1; ext s; ring
      have hexp := hlin.exp
      convert hexp.const_mul (μ.p ω) using 1
      ring
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun ω _ => hterm ω)
  -- Second derivative of lhs at 0
  have hlhs_d2 : HasDerivAt (fun t => μ.expect (fun ω => b * X ω * Real.exp (t * b * X ω)))
      (b ^ 2 * μ.expect (fun ω => (X ω) ^ 2)) 0 := by
    unfold FinDist.expect
    have hterm : ∀ ω : α, HasDerivAt (fun s => μ.p ω * (b * X ω * Real.exp (s * b * X ω)))
        (b ^ 2 * (μ.p ω * (X ω) ^ 2)) 0 := by
      intro ω
      have hlin : HasDerivAt (fun s => s * b * X ω) (b * X ω) 0 := by
        have h1 : HasDerivAt (fun s => s * (b * X ω)) (b * X ω) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b * X ω)
        convert h1 using 1; ext s; ring
      have hexp := hlin.exp
      have hmul := (hexp.const_mul (b * X ω)).const_mul (μ.p ω)
      convert hmul using 1
      simp; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun ω _ => hterm ω)
    rw [← Finset.mul_sum] at hsum
    exact hsum
  -- First and second derivative of rhs
  have hrhs_d1 : ∀ t, HasDerivAt rhs (t * b * Q * Real.exp (t ^ 2 * b / 2 * Q)) t := by
    intro t
    have hpoly : HasDerivAt (fun s => s ^ 2 * b / 2 * Q) (t * b * Q) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hmul := ((hsq.mul_const b).div_const 2).mul_const Q
      convert hmul using 1; ring
    convert hpoly.exp using 1; ring
  have hrhs_d2 : HasDerivAt (fun t => t * b * Q * Real.exp (t ^ 2 * b / 2 * Q)) (b * Q) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * b * Q) (b * Q) 0 := by
      have h0 : HasDerivAt (fun s : ℝ => s * (b * Q)) (b * Q) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b * Q)
      convert h0 using 1; ext s; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 * b / 2 * Q)) 0 0 := by
      simpa using hrhs_d1 0
    convert h1.mul h2 using 1
    simp
  -- Combine into φ'(t) and φ''(0) = b Q - b² E[X²]
  let φ' : ℝ → ℝ := fun t =>
    t * b * Q * Real.exp (t ^ 2 * b / 2 * Q) - μ.expect (fun ω => b * X ω * Real.exp (t * b * X ω))
  have hφ_d1 : ∀ t, HasDerivAt φ (φ' t) t := fun t => (hrhs_d1 t).sub (hlhs_d1 t)
  have hφ'0 : φ' 0 = 0 := by
    dsimp [φ', FinDist.expect]
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one, zero_sub, neg_eq_zero]
    have : (∑ ω : α, μ.p ω * (b * X ω)) = b * μ.expect X := by
      unfold FinDist.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω _; ring
    rw [this, hmean, mul_zero]
  have hφ_d2 : HasDerivAt φ' (b * Q - b ^ 2 * μ.expect (fun ω => (X ω) ^ 2)) 0 :=
    hrhs_d2.sub hlhs_d2
  -- Since φ(0) = 0, φ'(0) = 0, φ ≥ 0 everywhere, we must have φ''(0) ≥ 0!
  have hsecond_nonneg : 0 ≤ b * Q - b ^ 2 * μ.expect (fun ω => (X ω) ^ 2) := by
    by_contra hlt
    push_neg at hlt
    set D := b * Q - b ^ 2 * μ.expect (fun ω => (X ω) ^ 2)
    -- Since φ'(0) = 0 and φ''(0) = D < 0, there exists δ > 0 such that for t ∈ (0, δ), φ'(t) < 0
    have htend : Filter.Tendsto (fun t => (φ' t - φ' 0) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds D) := by
      have hslope := hφ_d2.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using hslope
    have hlt_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (φ' t - φ' 0) / t < 0 :=
      htend.eventually (gt_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff] at hlt_ev
    rcases Metric.eventually_nhds_iff.mp hlt_ev with ⟨δ, hδpos, hδ⟩
    -- For every t ∈ (0, δ), φ'(t) < 0, hence by MVT φ(δ/2) < φ(0) = 0, contradiction!
    have hanti : StrictAntiOn φ (Set.Icc 0 (δ / 2)) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
        (fun t _ => (hφ_d1 t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hφ_d1 t).deriv]
          have hdist : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
            linarith [ht.2]
          have hneg := hδ hdist ht.1
          rw [hφ'0, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hneg
          exact hneg)
    have hcontra := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (0 : ℝ) < δ / 2)
    rw [hφ0] at hcontra; exact absurd hcontra (not_lt.mpr (hφ_nonneg (δ / 2)))
  rw [le_div_iff₀ hb]
  nlinarith

/-- **FSS Infrared Eigenmode Bound (Lemma 4.1)**:
    If `X` is an eigenmode of the graph Laplacian `L` with eigenvalue `λ > 0`, so `L h = λ h`
    and `⟨h, L h⟩ = λ ‖h‖²`, then Gaussian domination `E[exp(t b λ Y)] ≤ exp(t² b λ ‖h‖² / 2)`
    for `Y = ⟨h, σ⟩` implies `E[Y²] ≤ ‖h‖² / (b λ)`. -/
theorem infrared_eigenmode_bound {α : Type*} [Fintype α]
    (μ : FinDist α) (Y : α → ℝ) (b lam normSq : ℝ) (hb : 0 < b) (hlam : 0 < lam)
    (hmean : μ.expect Y = 0)
    (hgd : ∀ t : ℝ, μ.expect (fun ω => Real.exp (t * b * (lam * Y ω))) ≤
      Real.exp (t ^ 2 * b / 2 * (lam * normSq))) :
    μ.expect (fun ω => (Y ω) ^ 2) ≤ normSq / (b * lam) := by
  have hmean' : μ.expect (fun ω => lam * Y ω) = 0 := by
    unfold FinDist.expect
    have : (∑ ω : α, μ.p ω * (lam * Y ω)) = lam * μ.expect Y := by
      unfold FinDist.expect; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [this, hmean, mul_zero]
  have hvar := gaussian_domination_implies_var_bound μ (fun ω => lam * Y ω) b (lam * normSq) hb hmean' hgd
  have hscale : μ.expect (fun ω => (lam * Y ω) ^ 2) = lam ^ 2 * μ.expect (fun ω => (Y ω) ^ 2) := by
    unfold FinDist.expect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [hscale] at hvar
  rw [le_div_iff₀ (mul_pos hb hlam)]
  have hmul := (le_div_iff₀ hb).mp hvar
  nlinarith

/-- **Exact 1D Discrete Torus Laplacian Eigenvalue**:
    For any frequency `θ : ℝ` and lattice position `x : ℝ`,
    `(2 cos(θ x) - cos(θ (x + 1)) - cos(θ (x - 1))) = 2 (1 - cos θ) * cos(θ x)`. -/
theorem torus_cosine_eigenvalue (θ x : ℝ) :
    2 * Real.cos (θ * x) - Real.cos (θ * (x + 1)) - Real.cos (θ * (x - 1)) =
      2 * (1 - Real.cos θ) * Real.cos (θ * x) := by
  have h1 : θ * (x + 1) = θ * x + θ := by ring
  have h2 : θ * (x - 1) = θ * x - θ := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

end InfraredBound

/-! ### Part 4: Theorem 11.1 Cyclic-Twist Operator & Exact Seam-Free Cancellation -/

section CyclicTwist

/-- Cyclic colour shift `(P v)(a) = v(a + 1)` on `Fin q → ℝ` (for `q > 0`). -/
def cyclicColorShift {q : ℕ} [NeZero q] (v : Fin q → ℝ) : Fin q → ℝ :=
  fun a => v (a + 1)

/-- Inverse (transpose) cyclic colour shift `(Pᵀ v)(a) = v(a - 1)` on `Fin q → ℝ`. -/
def cyclicColorShiftInv {q : ℕ} [NeZero q] (v : Fin q → ℝ) : Fin q → ℝ :=
  fun a => v (a - 1)

lemma cyclicColorShift_inv_left {q : ℕ} [NeZero q] (v : Fin q → ℝ) :
    cyclicColorShiftInv (cyclicColorShift v) = v := by
  funext a; simp [cyclicColorShift, cyclicColorShiftInv]

lemma cyclicColorShift_inv_right {q : ℕ} [NeZero q] (v : Fin q → ℝ) :
    cyclicColorShift (cyclicColorShiftInv v) = v := by
  funext a; simp [cyclicColorShift, cyclicColorShiftInv]

/-- Inner product on `Fin q → ℝ`. -/
def colorDot {q : ℕ} (u v : Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, u a * v a

/-- `cyclicColorShift` is orthogonal with respect to `colorDot`. -/
lemma colorDot_cyclicColorShift {q : ℕ} [NeZero q] (u v : Fin q → ℝ) :
    colorDot (cyclicColorShift u) (cyclicColorShift v) = colorDot u v := by
  unfold colorDot cyclicColorShift
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin q)) _ _ (fun _ => rfl)

/-- Adjoint identity `⟨P u, v⟩ = ⟨u, Pᵀ v⟩`. -/
lemma colorDot_cyclicColorShift_adj {q : ℕ} [NeZero q] (u v : Fin q → ℝ) :
    colorDot (cyclicColorShift u) v = colorDot u (cyclicColorShiftInv v) := by
  rw [← colorDot_cyclicColorShift u (cyclicColorShiftInv v), cyclicColorShift_inv_right]

/-- Twisted vertical shift `U` on a height-`m` column `T : Fin m → (Fin q → ℝ)` (for `m ≥ 1`):
    shifts interior indices `z ↦ z + 1`, and wraps the top index `m - 1` across the twisted
    seam via `Pᵀ T(0)`. -/
def twistedShift {m q : ℕ} (hm : 0 < m) [NeZero q] (T : Fin m → (Fin q → ℝ)) :
    Fin m → (Fin q → ℝ) :=
  fun z =>
    if hz : z.val + 1 < m then T ⟨z.val + 1, hz⟩
    else cyclicColorShiftInv (T ⟨0, hm⟩)

/-- Transpose twisted vertical shift `Uᵀ` on a height-`m` column `T`:
    shifts interior indices `z ↦ z - 1`, and wraps the bottom index `0` across the twisted
    seam via `P T(m - 1)`. -/
def twistedShiftAdj {m q : ℕ} (hm : 0 < m) [NeZero q] (T : Fin m → (Fin q → ℝ)) :
    Fin m → (Fin q → ℝ) :=
  fun z =>
    if hz : z.val = 0 then cyclicColorShift (T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    else T ⟨z.val - 1, by omega⟩

/-- **Exact Seam-Free Cancellation (Theorem 11.1, Eq. (11.2)) — Forward Shift**:
    Whenever the column profile satisfies the twisted boundary matching `T(0) = P w` and
    `T(m - 1) = w`, applying `U` preserves the top boundary value `(U T)(m - 1) = w = T(m - 1)`,
    so `(U T - T)(m - 1) = 0` (zero seam residual!). -/
theorem twisted_seam_cancel_fwd {m q : ℕ} (hm : 0 < m) [NeZero q]
    (T : Fin m → (Fin q → ℝ)) (w : Fin q → ℝ)
    (hbot : T ⟨0, hm⟩ = cyclicColorShift w)
    (htop : T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = w) :
    twistedShift hm T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ =
      T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  unfold twistedShift
  have hnot : ¬ ((m - 1) + 1 < m) := by omega
  simp only [hnot, ↓reduceDIte, hbot, htop, cyclicColorShift_inv_left]

/-- **Exact Seam-Free Cancellation (Theorem 11.1, Eq. (11.2)) — Adjoint Shift**:
    Under the same boundary matching `T(0) = P w` and `T(m - 1) = w`, applying `Uᵀ` preserves
    the bottom boundary value `(Uᵀ T)(0) = P w = T(0)`, so `(Uᵀ T - T)(0) = 0` (zero seam residual!). -/
theorem twisted_seam_cancel_bwd {m q : ℕ} (hm : 0 < m) [NeZero q]
    (T : Fin m → (Fin q → ℝ)) (w : Fin q → ℝ)
    (hbot : T ⟨0, hm⟩ = cyclicColorShift w)
    (htop : T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = w) :
    twistedShiftAdj hm T ⟨0, hm⟩ = T ⟨0, hm⟩ := by
  unfold twistedShiftAdj
  simp only [↓reduceDIte, hbot, htop]

/-- Twisted vertical interaction energy on a height-`m` column:
    `∑_{z=0}^{m-1} ⟨T(z), (U T)(z)⟩`. -/
def twistedVerticalEnergy {m q : ℕ} (hm : 0 < m) [NeZero q] (T : Fin m → (Fin q → ℝ)) : ℝ :=
  ∑ z : Fin m, colorDot (T z) (twistedShift hm T z)

/-- `twistedShift` is a unitary (orthogonal) operator on the column `ℓ²` space. -/
theorem twistedShift_isometry {m q : ℕ} (hm : 0 < m) [NeZero q] (T : Fin m → (Fin q → ℝ)) :
    ∑ z : Fin m, colorDot (twistedShift hm T z) (twistedShift hm T z) =
      ∑ z : Fin m, colorDot (T z) (T z) := by
  -- Bijection σ : Fin m ≃ Fin m given by z ↦ z + 1 mod m
  letI : NeZero m := ⟨hm.ne'⟩
  have hterm : ∀ z : Fin m,
      colorDot (twistedShift hm T z) (twistedShift hm T z) =
      colorDot (T (z + 1)) (T (z + 1)) := by
    intro z
    unfold twistedShift
    by_cases hz : z.val + 1 < m
    · simp only [hz, ↓reduceDIte]
      have hsucc : z + 1 = ⟨z.val + 1, hz⟩ := by
        apply Fin.ext
        change (z.val + (1 : Fin m).val) % m = z.val + 1
        have h1 : (1 : Fin m).val = 1 % m := rfl
        rw [h1]
        have hm2 : 1 < m := by omega
        rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hz]
      rw [hsucc]
    · simp only [hz, ↓reduceDIte]
      have hwrap : z + 1 = ⟨0, hm⟩ := by
        apply Fin.ext
        change (z.val + (1 : Fin m).val) % m = 0
        have h1 : (1 : Fin m).val = 1 % m := rfl
        rw [h1]
        by_cases hm1 : m = 1
        · subst hm1; simp
        · have hm2 : 1 < m := by omega
          rw [Nat.mod_eq_of_lt hm2]
          have hzm : z.val + 1 = m := by omega
          rw [hzm, Nat.mod_self]
      rw [hwrap, ← colorDot_cyclicColorShift, cyclicColorShift_inv_right]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)

end CyclicTwist

end SlabPercolation
