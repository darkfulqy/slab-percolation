module

public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Finite inequalities used in the manuscript.
This file does not formalize the Gibbs limits, infrared estimate,
random-cluster domain comparison, or the percolation theorem.
-/

public section

open Finset Real

namespace Slab

/-- The cluster reward is supermultiplicative at nonnegative field. -/
theorem reward (q x y : ℝ) (hq : 1 ≤ q) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ((x + q - 1) / q) * ((y + q - 1) / q) ≤ (x*y + q - 1) / q := by
  have hp : 0 < q := by linarith
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hx))
    (sub_nonneg.mpr hy)
  field_simp
  linarith

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Jensen in the exact direction used when the column is recoloured. -/
theorem expMean (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    exp (∑ i, w i * x i) ≤ ∑ i, w i * exp (x i) := by
  let m := ∑ i, w i * x i
  have point (i : ι) :
      w i * (x i - m + 1) * exp m ≤ w i * exp (x i) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    calc
      _ ≤ exp (x i - m) * exp m :=
        mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
      _ = exp (x i) := by rw [← exp_add, sub_add_cancel]
  have sum1 : (∑ i, w i * (x i - m + 1)) = 1 := by
    simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, hs, one_mul]
    change m - m + 1 = 1
    ring
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← sum_mul, sum1, one_mul] at h
  exact h

/-- Entropy inequality for two strictly positive probability densities.
The reference exponential moment has been normalized to be at most one. -/
theorem entropyMoment (P Q f : ι → ℝ) (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i)
    (hs : ∑ i, Q i = 1) (hm : ∑ i, P i * exp (f i) ≤ 1) :
    (∑ i, Q i * f i) ≤ ∑ i, Q i * log (Q i / P i) := by
  have point (i : ι) :
      Q i * f i - Q i * log (Q i / P i) ≤ P i * exp (f i) - Q i := by
    have pi := hp i
    have qi := hq i
    have e := exp_pos (f i)
    have h := log_le_sub_one_of_pos (div_pos (mul_pos pi e) qi)
    rw [log_div (mul_pos pi e).ne' qi.ne', log_mul pi.ne' e.ne', log_exp] at h
    have hh := mul_le_mul_of_nonneg_left h qi.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ qi.ne', mul_one] at hh
    rw [log_div qi.ne' pi.ne']
    linarith
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [sum_sub_distrib, sum_sub_distrib, hs] at h
  linarith

/-- The two-scale step on finite sets. P is the reference bond law, Q the
tilted bond law, w the *reference* conditional law of the colours, and
A the spin observable. No independence under Q is required. -/
theorem columnTransfer (P Q : ι → ℝ) (w A : ι → κ → ℝ) (u t δ : ℝ)
    (hp : ∀ i, 0 < P i) (hq : ∀ i, 0 < Q i) (hs : ∑ i, Q i = 1)
    (hw : ∀ i j, 0 ≤ w i j) (hsw : ∀ i, ∑ j, w i j = 1)
    (hu : 0 < u)
    (he : ∑ i, Q i * log (Q i / P i) ≤ δ)
    (hm : ∑ i, P i * (∑ j, w i j * exp (u * (t - A i j))) ≤ 1) :
    t - δ / u ≤ ∑ i, Q i * (∑ j, w i j * A i j) := by
  let B := fun i => ∑ j, w i j * A i j
  have hc (i : ι) :
      u * (t - B i) = ∑ j, w i j * (u * (t - A i j)) := by
    calc
      _ = u * (t * (∑ j, w i j) - B i) := by rw [hsw, mul_one]
      _ = _ := by
        dsimp [B]
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
  have hmoment : ∑ i, P i * exp (u * (t - B i)) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) hm
    intro i _
    rw [hc]
    exact mul_le_mul_of_nonneg_left
      (expMean (w i) (fun j => u * (t - A i j)) (hw i) (hsw i)) (hp i).le
  have h := le_trans (entropyMoment P Q (fun i => u * (t - B i)) hp hq hs hmoment) he
  have eq : (∑ i, Q i * (u * (t - B i))) = u * (t - ∑ i, Q i * B i) := by
    calc
      _ = u * (t * (∑ i, Q i) - ∑ i, Q i * B i) := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hs, mul_one]
  rw [eq] at h
  change t - δ / u ≤ ∑ i, Q i * B i
  rw [sub_le_comm, le_div_iff₀ hu, mul_comm]
  exact h

/-- Vertex selection for a probability vector with large squared norm. -/
theorem simplex (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (δ : ℝ) (h : 1 - δ ≤ ∑ i, (v i)^2) :
    ∃ i, 1 - δ ≤ v i := by
  classical
  have nonempty : (univ : Finset ι).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc, sum_empty] at hs
    norm_num at hs
  obtain ⟨i, _, hi⟩ := exists_max_image univ v nonempty
  refine ⟨i, h.trans ?_⟩
  calc
    _ ≤ ∑ j, v j * v i := by
      apply sum_le_sum
      intro j hj
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hi j hj) (hv j)
    _ = _ := by rw [← sum_mul, hs, one_mul]

end Finite


section Extra
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Conditional second moment for cluster colouring. The input is the
conditional centred two-site moment for every pair of sites. -/
theorem averagePairs (w : ι → ℝ) (n q : ℝ) (B : κ → κ → ℝ)
    (c : ι → κ → κ → ℝ)
    (hc : ∀ x y, ∑ i, w i * c i x y = q * B x y) :
    (∑ i, w i * (n * ∑ x, ∑ y, c i x y)) =
      q * (n * ∑ x, ∑ y, B x y) := by
  calc
    _ = n * ∑ i, ∑ x, ∑ y, w i * c i x y := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm, mul_sum]
      simp only [mul_sum]
    _ = n * ∑ x, ∑ y, q * B x y := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl (fun y _ => hc x y)
    _ = _ := by simp only [← mul_sum]; ring

/-- If a long connected pair fails to reach both short radii only with
small probability, then two distinct large clusters have small mass. -/
theorem exceptionalPairs (p E D : ι → ℝ) (lo gap : ℝ)
    (he : lo ≤ ∑ i, p i * E i)
    (hd : ∑ i, p i * D i ≤ lo + gap)
    (hf : ∑ i, p i * (E i * (1-D i)) ≤ gap) :
    (∑ i, p i * (D i * (1-E i))) ≤ 2 * gap := by
  have hi :
      (∑ i, p i * (D i * (1-E i))) =
        (∑ i, p i * D i) - (∑ i, p i * E i) + (∑ i, p i * (E i * (1-D i))) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

/-- A component coordinate is near the top of the simplex when the
squared distance from the centre reaches its maximal value. -/
theorem centredSimplex (v : ι → ℝ) (γ θ q δ : ℝ)
    (hq : (Fintype.card ι : ℝ) = q)
    (ht : 0 < θ) (hv : ∀ i, γ ≤ v i) (hs : ∑ i, v i = 1)
    (hg : q*γ + θ = 1)
    (hl : θ^2 - θ*δ ≤ ∑ i, (v i - γ)^2) :
    ∃ i, γ + θ - δ ≤ v i := by
  let w := fun i => (v i - γ) / θ
  have hw (i : ι) : 0 ≤ w i := div_nonneg (sub_nonneg.mpr (hv i)) ht.le
  have hh : (∑ i, w i) = 1 := by
    dsimp [w]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul, hq]
    apply (div_eq_iff ht.ne').2
    linarith
  have h2 : 1 - δ/θ ≤ ∑ i, (w i)^2 := by
    dsimp [w]
    simp only [div_pow]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [le_div_iff₀ (sq_pos_of_pos ht)]
    refine le_trans ?_ hl
    field_simp
    linarith
  obtain ⟨i, hi⟩ := simplex w hw hh _ h2
  refine ⟨i, ?_⟩
  dsimp [w] at hi
  field_simp at hi
  linarith

/-- Sign and size of the two-field pressure deficit, including all
errors. Values are log partition functions divided by area. -/
theorem pressureGap (one both cost h α γ ε : ℝ) (hh : 0 ≤ h)
    (hs : h * (α - ε) ≤ one)
    (hd : both ≤ h * (α + γ + ε))
    (hf : 2 * one - both ≤ cost) (he : 6 * ε ≤ α - γ) :
    h * (α - γ) / 2 ≤ cost := by
  linarith [mul_le_mul_of_nonneg_left he hh]

/-- Distinct dominant coordinates cannot be adjacent when the window
moves by less than the separation of the phases. -/
theorem samePhase {τ : Type*} (x y : τ → ℝ) (a b : τ)
    (α γ ε : ℝ) (sep : 3 * ε < α - γ)
    (xa : α - ε ≤ x a) (yb : ∀ i, i ≠ b → y i ≤ γ + ε)
    (near : ∀ i, x i - y i ≤ ε) : a = b := by
  by_contra h
  linarith [yb a h, near a]

/-- If a count at least two always halves, the terminal count is at most
one once the number of rounds exceeds the binary logarithm. -/
theorem mergeRounds (n : ℕ → ℕ) (J : ℕ)
    (start : n 0 < 2^J)
    (step : ∀ i, i < J → n (i+1) ≤ 1 ∨ 2 * n (i+1) ≤ n i) :
    n J ≤ 1 := by
  have aux : ∀ i, i ≤ J → 1 < n i → 2^i * n i ≤ n 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi hlarge
      have bound := (step i hi).resolve_left (by omega)
      have prev := ih (by omega) (by omega)
      rw [pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ bound).trans prev
  by_contra hc
  have p := aux J le_rfl (by omega)
  have p' : 2^J ≤ 2^J * n J := Nat.le_mul_of_pos_right _ (by omega)
  omega

end Extra


section Tilt
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Convexity at a nearby potential, proved by Jensen under its tilted
probabilities. The observable A is penalized with strength u. -/
theorem negativeTilt (w A V : ι → ℝ) (u ρ s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hu : 0 < u)
    (hv : ∀ i, |V i + u * A i| ≤ s)
    (hm : ρ * (∑ i, w i * exp (V i)) ≤ ∑ i, w i * exp (V i) * A i) :
    (∑ i, w i * exp (-(u * A i))) ≤ exp (2*s - u*ρ) := by
  let Z := ∑ i, w i * exp (V i)
  have hZ : 0 < Z := by
    have hn := sum_pos' (s := univ) (f := fun i => w i * exp (V i))
    have hx : ∃ i, 0 < w i := by
      by_contra! h
      have hh : (∑ i, w i) ≤ 0 := sum_nonpos (fun i _ => h i)
      linarith
    obtain ⟨i, hiw⟩ := hx
    exact hn (fun j _ => mul_nonneg (hw j) (exp_pos _).le) ⟨i, mem_univ i, mul_pos hiw (exp_pos _)⟩
  let t := fun i => Z⁻¹ * (w i * exp (V i))
  have ht (i : ι) : 0 ≤ t i :=
    mul_nonneg (inv_pos.mpr hZ).le (mul_nonneg (hw i) (exp_pos _).le)
  have hts : ∑ i, t i = 1 := by
    dsimp [t]
    rw [← mul_sum]
    exact inv_mul_cancel₀ hZ.ne'
  have ha : ρ ≤ ∑ i, t i * A i := by
    dsimp [t]
    simp only [mul_assoc, ← mul_sum]
    rw [le_inv_mul_iff₀ hZ]
    change Z * ρ ≤ _
    rw [mul_comm Z]
    simpa only [Z, mul_assoc] using hm
  have hx : u*ρ - s ≤ ∑ i, t i * (-V i) := by
    calc
      _ ≤ u * (∑ i, t i * A i) - s * (∑ i, t i) := by
        rw [hts, mul_one]
        linarith [mul_le_mul_of_nonneg_left ha hu.le]
      _ ≤ _ := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_left (abs_le.mp (hv i)).2 (ht i)
        linarith
  have hj := (exp_le_exp.mpr hx).trans (expMean t (fun i => -V i) ht hts)
  have hc : exp (u*ρ - s) ≤ Z⁻¹ := by
    calc
      _ ≤ _ := hj
      _ = ∑ i, Z⁻¹ * w i := by
        apply sum_congr rfl
        intro i _
        dsimp [t]
        rw [mul_assoc, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ = _ := by rw [← mul_sum, hs, mul_one]
  have hz : Z ≤ exp (s - u*ρ) := by
    rw [show s - u*ρ = -(u*ρ - s) by ring, exp_neg]
    exact (le_inv_comm₀ hZ (exp_pos _)).mpr hc
  calc
    _ ≤ ∑ i, exp s * (w i * exp (V i)) := by
      apply sum_le_sum
      intro i _
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [(abs_le.mp (hv i)).1])) (hw i)
    _ = exp s * Z := by rw [← mul_sum]
    _ ≤ exp s * exp (s - u*ρ) := mul_le_mul_of_nonneg_left hz (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end Tilt


section Combined
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite transfer with distinct state spaces for the reference spin
experiment and the target bond experiment. The hypothesis hdom is the
moment comparison supplied in the manuscript by restriction to disjoint
tiles and conditional Jensen. Here A and B include all scale factors. -/
theorem twoScale (w A V : ι → ℝ) (P Q B : κ → ℝ) (u ρ s δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ j, 0 < P j) (hq : ∀ j, 0 < Q j) (hn : ∑ j, Q j = 1)
    (hu : 0 < u)
    (hv : ∀ i, |V i + u * A i| ≤ s)
    (hm : ρ * (∑ i, w i * exp (V i)) ≤ ∑ i, w i * exp (V i) * A i)
    (hdom : (∑ j, P j * exp (-(u * B j))) ≤ ∑ i, w i * exp (-(u * A i)))
    (he : ∑ j, Q j * log (Q j / P j) ≤ δ) :
    ρ - (2*s + δ)/u ≤ ∑ j, Q j * B j := by
  have hh := hdom.trans (negativeTilt w A V u ρ s hw hs hu hv hm)
  let c := -(2*s - u*ρ)
  have hx : (∑ j, P j * exp (c - u * B j)) ≤ 1 := by
    calc
      _ = exp c * (∑ j, P j * exp (-(u * B j))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [sub_eq_add_neg, exp_add, mul_left_comm]
      _ ≤ exp c * exp (2*s - u*ρ) := mul_le_mul_of_nonneg_left hh (exp_pos c).le
      _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hk := (entropyMoment P Q (fun j => c - u * B j) hp hq hn hx).trans he
  have heq : (∑ j, Q j * (c - u * B j)) = c - u * (∑ j, Q j * B j) := by
    calc
      _ = (∑ j, Q j * c) - (∑ j, u * (Q j * B j)) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← sum_mul, hn, one_mul, ← mul_sum]
  rw [heq] at hk
  dsimp [c] at hk
  rw [sub_le_comm, le_div_iff₀ hu]
  linarith

end Combined

end Slab

#print axioms Slab.reward
#print axioms Slab.expMean
#print axioms Slab.entropyMoment
#print axioms Slab.columnTransfer
#print axioms Slab.simplex
#print axioms Slab.averagePairs
#print axioms Slab.exceptionalPairs
#print axioms Slab.centredSimplex
#print axioms Slab.pressureGap
#print axioms Slab.samePhase
#print axioms Slab.mergeRounds
#print axioms Slab.negativeTilt
#print axioms Slab.twoScale
