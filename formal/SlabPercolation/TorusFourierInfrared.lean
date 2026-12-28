/-
  SlabPercolation/TorusFourierInfrared.lean
  =============================================================================
  Zero-axiom, zero-sorry Discrete Fourier Diagonalization of the Concrete Torus
  FK Infrared Bound (`TorusPottsFKBridge.torus_fk_infrared_bound_div`) on
  `𝕋_{2m}^D = (Fin D → Fin (2 * m))`.

  Main Results:
    1. Real plane-wave eigenfunctions `torusCos D m k x`, `torusSin D m k x`
       and discrete Laplacian eigenvalue
       `torusLapEigenvalue D m k = 2 * ∑ j, (1 - cos (π * k j / m))`:
       - `torusFKNegLaplacian_torusCos`: `(-Δ c_k)(x) = λ_k * c_k(x)`
       - `torusFKNegLaplacian_torusSin`: `(-Δ s_k)(x) = λ_k * s_k(x)`
       - `torusLapEigenvalue_pos`: `k ≠ 0 → 0 < λ_k`
    2. Exact Fourier-mode infrared bound for the concrete torus FK model:
       - `torusFKFourierAvg`:
         `φ̂_avg(k) = (1 / |𝕋_{2m}^D|) * ∑ x, ∑ y, cos(θ_k(x) - θ_k(y)) * ϕ_TorusFK(x ↔ y)`
       - `torus_fk_fourier_infrared_bound`: for `k ≠ 0`, `q ≥ 2`, `0 < p < 1`,
         `φ̂_avg(k) ≤ (q² / (q - 1)) / ((-Real.log (1 - p)) * λ_k)`
    3. Exact discrete Fourier orthogonality & FSS76 Long-Range Order lower bound:
       - `sum_torusCos_sub_eq`: `∑ k, cos(θ_k(x) - θ_k(y)) = if x = y then (2m)^D else 0`
       - `torus_fk_long_range_order_lb`:
         `1 - (q² / ((q - 1) * (-Real.log (1 - p)))) * ((1 / (2m)^D) * ∑ k ≠ 0, 1 / λ_k)`
         `  ≤ (1 / (2m)^(2D)) * ∑ x, ∑ y, ϕ_TorusFK(x ↔ y)`.
-/

import SlabPercolation.TorusPottsFKBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ## Section 1: Real Plane Waves & Discrete Laplacian Eigenfunctions on `𝕋_{2m}^D` -/

section TorusFourierModes

/-- Real Fourier phase `θ_k(x) = (π / m) * ∑ j, (k j : ℝ) * (x j : ℝ)` on `𝕋_{2m}^D`. -/
noncomputable def torusPhase (D m : ℕ) (k x : TorusVertex D m) : ℝ :=
  (Real.pi / (m : ℝ)) * ∑ j : Fin D, ((k j).val : ℝ) * ((x j).val : ℝ)

/-- Real cosine plane wave `c_k(x) = cos(θ_k(x))`. -/
noncomputable def torusCos (D m : ℕ) (k x : TorusVertex D m) : ℝ :=
  Real.cos (torusPhase D m k x)

/-- Real sine plane wave `s_k(x) = sin(θ_k(x))`. -/
noncomputable def torusSin (D m : ℕ) (k x : TorusVertex D m) : ℝ :=
  Real.sin (torusPhase D m k x)

/-- Discrete negative Laplacian eigenvalue `λ_k = 2 * ∑ j, (1 - cos (π * k j / m))` on `𝕋_{2m}^D`. -/
noncomputable def torusLapEigenvalue (D m : ℕ) (k : TorusVertex D m) : ℝ :=
  ∑ j : Fin D, 2 * (1 - Real.cos (Real.pi * ((k j).val : ℝ) / (m : ℝ)))

lemma ringNext_val_real {m : ℕ} (_hm : 1 ≤ m) (r : Fin (2 * m)) :
    ((ringNext m r).val : ℝ) = (r.val : ℝ) + 1 ∨
    ((ringNext m r).val : ℝ) = (r.val : ℝ) + 1 - (2 * m : ℝ) := by
  unfold ringNext
  dsimp only
  by_cases h : r.val + 1 < 2 * m
  · left
    rw [Nat.mod_eq_of_lt h]
    push_cast; ring
  · right
    have hr : r.val + 1 = 2 * m := by omega
    rw [hr, Nat.mod_self]
    push_cast
    have hr' : (r.val : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hr
    linarith

lemma ringPrev_val_real {m : ℕ} (hm : 1 ≤ m) (r : Fin (2 * m)) :
    ((ringPrev m r).val : ℝ) = (r.val : ℝ) - 1 ∨
    ((ringPrev m r).val : ℝ) = (r.val : ℝ) - 1 + (2 * m : ℝ) := by
  unfold ringPrev
  dsimp only
  by_cases h : r.val = 0
  · right
    rw [h, zero_add, Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    have h1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have hm2 : 1 ≤ 2 * m := by omega
      rw [Nat.cast_sub hm2]; push_cast; ring
    rw [h1]; push_cast; ring
  · left
    have hge : 2 * m ≤ r.val + (2 * m - 1) := by omega
    have hsub : r.val + (2 * m - 1) = (r.val - 1) + 2 * m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < 2 * m)]
    rw [Nat.cast_sub (by omega : 1 ≤ r.val)]; push_cast; ring

/-- Phase shift under `torusNext j`: equals `θ_k(x) + π k_j / m` up to an integer multiple of `2π`. -/
lemma torusPhase_torusNext {D m : ℕ} (hm : 1 ≤ m) (j : Fin D) (k x : TorusVertex D m) :
    ∃ n : ℤ, torusPhase D m k (torusNext j x) =
      torusPhase D m k x + Real.pi * ((k j).val : ℝ) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdiff :
      (∑ i : Fin D, ((k i).val : ℝ) * (((torusNext j x) i).val : ℝ)) -
      (∑ i : Fin D, ((k i).val : ℝ) * ((x i).val : ℝ)) =
      ((k j).val : ℝ) * ((((ringNext m (x j)).val : ℝ) - ((x j).val : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin D,
        ((k i).val : ℝ) * (((torusNext j x) i).val : ℝ) - ((k i).val : ℝ) * ((x i).val : ℝ) =
        if i = j then ((k j).val : ℝ) * (((ringNext m (x j)).val : ℝ) - ((x j).val : ℝ)) else 0 := by
      intro i; split_ifs with hi
      · subst hi; simp [torusNext]; ring
      · simp [torusNext, Function.update_of_ne hi]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases ringNext_val_real hm (x j) with h1 | h2
  · refine ⟨0, ?_⟩
    unfold torusPhase
    have hsum : ∑ i : Fin D, ((k i).val : ℝ) * (((torusNext j x) i).val : ℝ) =
        (∑ i : Fin D, ((k i).val : ℝ) * ((x i).val : ℝ)) + ((k j).val : ℝ) := by
      rw [h1] at hdiff; linarith
    rw [hsum]; push_cast; ring
  · refine ⟨-((k j).val : ℤ), ?_⟩
    unfold torusPhase
    have hsum : ∑ i : Fin D, ((k i).val : ℝ) * (((torusNext j x) i).val : ℝ) =
        (∑ i : Fin D, ((k i).val : ℝ) * ((x i).val : ℝ)) +
        ((k j).val : ℝ) * (1 - 2 * (m : ℝ)) := by
      rw [h2] at hdiff; linarith
    rw [hsum]; push_cast; field_simp [hm_ne]; ring

/-- Phase shift under `torusPrev j`: equals `θ_k(x) - π k_j / m` up to an integer multiple of `2π`. -/
lemma torusPhase_torusPrev {D m : ℕ} (hm : 1 ≤ m) (j : Fin D) (k x : TorusVertex D m) :
    ∃ n : ℤ, torusPhase D m k (torusPrev j x) =
      torusPhase D m k x - Real.pi * ((k j).val : ℝ) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdiff :
      (∑ i : Fin D, ((k i).val : ℝ) * (((torusPrev j x) i).val : ℝ)) -
      (∑ i : Fin D, ((k i).val : ℝ) * ((x i).val : ℝ)) =
      ((k j).val : ℝ) * ((((ringPrev m (x j)).val : ℝ) - ((x j).val : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin D,
        ((k i).val : ℝ) * (((torusPrev j x) i).val : ℝ) - ((k i).val : ℝ) * ((x i).val : ℝ) =
        if i = j then ((k j).val : ℝ) * (((ringPrev m (x j)).val : ℝ) - ((x j).val : ℝ)) else 0 := by
      intro i; split_ifs with hi
      · subst hi; simp [torusPrev]; ring
      · simp [torusPrev, Function.update_of_ne hi]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases ringPrev_val_real hm (x j) with h1 | h2
  · refine ⟨0, ?_⟩
    unfold torusPhase
    have hsum : ∑ i : Fin D, ((k i).val : ℝ) * (((torusPrev j x) i).val : ℝ) =
        (∑ i : Fin D, ((k i).val : ℝ) * ((x i).val : ℝ)) - ((k j).val : ℝ) := by
      rw [h1] at hdiff; linarith
    rw [hsum]; push_cast; ring
  · refine ⟨((k j).val : ℤ), ?_⟩
    unfold torusPhase
    have hsum : ∑ i : Fin D, ((k i).val : ℝ) * (((torusPrev j x) i).val : ℝ) =
        (∑ i : Fin D, ((k i).val : ℝ) * ((x i).val : ℝ)) +
        ((k j).val : ℝ) * (2 * (m : ℝ) - 1) := by
      rw [h2] at hdiff; linarith
    rw [hsum]; push_cast; field_simp [hm_ne]; ring

lemma torusCos_torusNext {D m : ℕ} (hm : 1 ≤ m) (j : Fin D) (k x : TorusVertex D m) :
    torusCos D m k (torusNext j x) =
      Real.cos (torusPhase D m k x + Real.pi * ((k j).val : ℝ) / (m : ℝ)) := by
  rcases torusPhase_torusNext hm j k x with ⟨n, hn⟩
  unfold torusCos
  rw [hn, Real.cos_add_int_mul_two_pi]

lemma torusCos_torusPrev {D m : ℕ} (hm : 1 ≤ m) (j : Fin D) (k x : TorusVertex D m) :
    torusCos D m k (torusPrev j x) =
      Real.cos (torusPhase D m k x - Real.pi * ((k j).val : ℝ) / (m : ℝ)) := by
  rcases torusPhase_torusPrev hm j k x with ⟨n, hn⟩
  unfold torusCos
  rw [hn, Real.cos_add_int_mul_two_pi]

lemma torusSin_torusNext {D m : ℕ} (hm : 1 ≤ m) (j : Fin D) (k x : TorusVertex D m) :
    torusSin D m k (torusNext j x) =
      Real.sin (torusPhase D m k x + Real.pi * ((k j).val : ℝ) / (m : ℝ)) := by
  rcases torusPhase_torusNext hm j k x with ⟨n, hn⟩
  unfold torusSin
  rw [hn, Real.sin_add_int_mul_two_pi]

lemma torusSin_torusPrev {D m : ℕ} (hm : 1 ≤ m) (j : Fin D) (k x : TorusVertex D m) :
    torusSin D m k (torusPrev j x) =
      Real.sin (torusPhase D m k x - Real.pi * ((k j).val : ℝ) / (m : ℝ)) := by
  rcases torusPhase_torusPrev hm j k x with ⟨n, hn⟩
  unfold torusSin
  rw [hn, Real.sin_add_int_mul_two_pi]

/-- Exact eigenfunction identity: `(-Δ c_k)(x) = λ_k * c_k(x)`. -/
theorem torusFKNegLaplacian_torusCos {D m : ℕ} (hm : 1 ≤ m) (k x : TorusVertex D m) :
    torusFKNegLaplacian D m (torusCos D m k) x =
      torusLapEigenvalue D m k * torusCos D m k x := by
  unfold torusFKNegLaplacian torusLapEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [torusCos_torusNext hm j k x, torusCos_torusPrev hm j k x]
  unfold torusCos
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- Exact eigenfunction identity: `(-Δ s_k)(x) = λ_k * s_k(x)`. -/
theorem torusFKNegLaplacian_torusSin {D m : ℕ} (hm : 1 ≤ m) (k x : TorusVertex D m) :
    torusFKNegLaplacian D m (torusSin D m k) x =
      torusLapEigenvalue D m k * torusSin D m k x := by
  unfold torusFKNegLaplacian torusLapEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [torusSin_torusNext hm j k x, torusSin_torusPrev hm j k x]
  unfold torusSin
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Nonnegativity of `λ_k = 2 * ∑ j, (1 - cos (π k_j / m))`. -/
lemma torusLapEigenvalue_nonneg {D m : ℕ} (k : TorusVertex D m) :
    0 ≤ torusLapEigenvalue D m k := by
  unfold torusLapEigenvalue
  apply Finset.sum_nonneg; intro j _
  have hle : Real.cos (Real.pi * ((k j).val : ℝ) / (m : ℝ)) ≤ 1 := Real.cos_le_one _
  linarith

/-- Strict positivity of `λ_k` for every nonzero Fourier mode `k ≠ 0` on `𝕋_{2m}^D` (`m ≥ 1`). -/
theorem torusLapEigenvalue_pos {D m : ℕ} (hm : 1 ≤ m) {k : TorusVertex D m}
    (hk : k ≠ fun _ => ⟨0, by omega⟩) :
    0 < torusLapEigenvalue D m k := by
  have hex : ∃ j : Fin D, (k j).val ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk
    funext j
    exact Fin.ext (hall j)
  rcases hex with ⟨j₀, hj₀⟩
  unfold torusLapEigenvalue
  have hterm_pos : 0 < 2 * (1 - Real.cos (Real.pi * ((k j₀).val : ℝ) / (m : ℝ))) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlt_2m : (k j₀).val < 2 * m := (k j₀).isLt
    have hval_pos : (0 : ℝ) < ((k j₀).val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj₀)
    have hval_lt : ((k j₀).val : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hlt_2m
    have hθ_pos : 0 < Real.pi * ((k j₀).val : ℝ) / (m : ℝ) := by positivity
    have hθ_lt : Real.pi * ((k j₀).val : ℝ) / (m : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hcos_lt : Real.cos (Real.pi * ((k j₀).val : ℝ) / (m : ℝ)) < 1 := by
      have hle : Real.cos (Real.pi * ((k j₀).val : ℝ) / (m : ℝ)) ≤ 1 := Real.cos_le_one _
      refine lt_of_le_of_ne hle ?_
      intro heq
      rw [Real.cos_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith
      have hn1 : (n : ℝ) < 1 := by nlinarith
      have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
      have hn1' : n < (1 : ℤ) := by exact_mod_cast hn1
      omega
    linarith
  have hsplit : ∑ j : Fin D, 2 * (1 - Real.cos (Real.pi * ((k j).val : ℝ) / (m : ℝ))) =
      2 * (1 - Real.cos (Real.pi * ((k j₀).val : ℝ) / (m : ℝ))) +
      ∑ j ∈ Finset.univ.erase j₀, 2 * (1 - Real.cos (Real.pi * ((k j).val : ℝ) / (m : ℝ))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  rw [hsplit]
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀,
      2 * (1 - Real.cos (Real.pi * ((k j).val : ℝ) / (m : ℝ))) := by
    apply Finset.sum_nonneg; intro j _
    linarith [Real.cos_le_one (Real.pi * ((k j).val : ℝ) / (m : ℝ))]
  linarith

/-- Scalar summation by parts on `𝕋_{2m}^D`:
    `∑ j, ∑ x, (f x - f (x + e_j))² = ∑ x, f x * (-Δ f)(x)`. -/
lemma torus_scalar_dirichlet_eq (D m : ℕ) (f : TorusVertex D m → ℝ) :
    ∑ j : Fin D, ∑ x : TorusVertex D m, (f x - f (torusNext j x)) ^ 2 =
      ∑ x : TorusVertex D m, f x * torusFKNegLaplacian D m f x := by
  have h := torus_summation_by_parts D m 1 (fun x _ => f x) (fun x _ => f x)
  simpa [sq, torusFKNegLaplacian, torusNegLaplacian] using h

end TorusFourierModes

/-! ## Section 2: Concrete Torus FK Fourier Infrared Bound -/

section TorusFKFourierBound

/-- The zero Fourier mode on `𝕋_{2m}^D` (`m ≥ 1`). -/
def torusZeroMode (D m : ℕ) (hm : 1 ≤ m) : TorusVertex D m :=
  fun _ => ⟨0, by omega⟩

/-- Volume-normalized Fourier transform (power spectrum) of the torus FK connectivity:
    `φ̂_avg(k) = (1 / |𝕋_{2m}^D|) * ∑ x, ∑ y, cos(θ_k(x) - θ_k(y)) * ϕ_TorusFK(x ↔ y)`. -/
noncomputable def torusFKFourierAvg (D m q : ℕ) (hq : 1 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : TorusVertex D m) : ℝ :=
  (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
    Real.cos (torusPhase D m k x - torusPhase D m k y) *
      torusFKConnProb D m q hq hp0 hp1 x y) /
  (Fintype.card (TorusVertex D m) : ℝ)

lemma card_torusVertex_eq (D m : ℕ) :
    Fintype.card (TorusVertex D m) = (2 * m) ^ D := by
  simp [TorusVertex]

/-- **Concrete Torus FK Fourier Infrared Bound (FSS76 → Edwards–Sokal → Fourier)**:
    For every `D`, `m ≥ 1`, integer cluster weight `q ≥ 2`, `0 < p < 1`, and every nonzero
    Fourier mode `k ≠ 0` on `𝕋_{2m}^D`:
    `torusFKFourierAvg D m q k ≤ (q² / (q - 1)) / ((-Real.log (1 - p)) * λ_k)`. -/
theorem torus_fk_fourier_infrared_bound (D m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : TorusVertex D m}
    (hk : k ≠ torusZeroMode D m hm) :
    torusFKFourierAvg D m q (by omega) hp0 hp1 k ≤
      ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) /
        ((-Real.log (1 - p)) * torusLapEigenvalue D m k) := by
  have hcos := torus_fk_infrared_bound_div D m q hm hq hp0 hp1 (torusCos D m k)
  have hsin := torus_fk_infrared_bound_div D m q hm hq hp0 hp1 (torusSin D m k)
  have hadd := add_le_add hcos hsin
  set lam := torusLapEigenvalue D m k
  have hlam_pos : 0 < lam := torusLapEigenvalue_pos hm hk
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [card_torusVertex_eq]
    have h2m : (0 : ℝ) < (2 * m : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    exact_mod_cast pow_pos (by omega : 0 < 2 * m) D
  have hβ_pos : 0 < -Real.log (1 - p) := by
    exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))
  -- Simplify LHS sum of cosine and sine quadratic forms.
  have hlhs :
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        torusFKNegLaplacian D m (torusCos D m k) x *
          torusFKNegLaplacian D m (torusCos D m k) y *
          torusFKConnProb D m q (by omega) hp0 hp1 x y) +
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        torusFKNegLaplacian D m (torusSin D m k) x *
          torusFKNegLaplacian D m (torusSin D m k) y *
          torusFKConnProb D m q (by omega) hp0 hp1 x y) =
      lam ^ 2 * ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        Real.cos (torusPhase D m k x - torusPhase D m k y) *
          torusFKConnProb D m q (by omega) hp0 hp1 x y := by
    simp_rw [torusFKNegLaplacian_torusCos hm, torusFKNegLaplacian_torusSin hm]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [Real.cos_sub]
    unfold torusCos torusSin
    ring
  -- Simplify RHS sum of cosine and sine Dirichlet energies via Green's identity.
  have hrhs_dir :
      (∑ j : Fin D, ∑ x : TorusVertex D m, (torusCos D m k x - torusCos D m k (torusNext j x)) ^ 2) +
      (∑ j : Fin D, ∑ x : TorusVertex D m, (torusSin D m k x - torusSin D m k (torusNext j x)) ^ 2) =
      lam * (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [torus_scalar_dirichlet_eq, torus_scalar_dirichlet_eq]
    simp_rw [torusFKNegLaplacian_torusCos hm, torusFKNegLaplacian_torusSin hm]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : TorusVertex D m,
        torusCos D m k x * (torusLapEigenvalue D m k * torusCos D m k x) +
        torusSin D m k x * (torusLapEigenvalue D m k * torusSin D m k x) = lam := by
      intro x
      unfold torusCos torusSin
      have hcs := Real.cos_sq_add_sin_sq (torusPhase D m k x)
      nlinarith
    simp only [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hrhs :
      ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
        ((∑ j : Fin D, ∑ x : TorusVertex D m,
            (torusCos D m k x - torusCos D m k (torusNext j x)) ^ 2) / (-Real.log (1 - p))) +
      ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
        ((∑ j : Fin D, ∑ x : TorusVertex D m,
            (torusSin D m k x - torusSin D m k (torusNext j x)) ^ 2) / (-Real.log (1 - p))) =
      ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
        ((lam * (Fintype.card (TorusVertex D m) : ℝ)) / (-Real.log (1 - p))) := by
    rw [← mul_add, ← add_div, hrhs_dir]
  rw [hlhs, hrhs] at hadd
  unfold torusFKFourierAvg
  -- Divide `hadd` by `lam ^ 2 * card > 0`.
  have hden_pos : 0 < lam ^ 2 * (Fintype.card (TorusVertex D m) : ℝ) := by positivity
  have hdiv :
      (lam ^ 2 * ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        Real.cos (torusPhase D m k x - torusPhase D m k y) *
          torusFKConnProb D m q (by omega) hp0 hp1 x y) /
        (lam ^ 2 * (Fintype.card (TorusVertex D m) : ℝ)) ≤
      (((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
        ((lam * (Fintype.card (TorusVertex D m) : ℝ)) / (-Real.log (1 - p)))) /
        (lam ^ 2 * (Fintype.card (TorusVertex D m) : ℝ)) :=
    div_le_div_of_nonneg_right hadd hden_pos.le
  have hlhs_simp :
      (lam ^ 2 * ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        Real.cos (torusPhase D m k x - torusPhase D m k y) *
          torusFKConnProb D m q (by omega) hp0 hp1 x y) /
        (lam ^ 2 * (Fintype.card (TorusVertex D m) : ℝ)) =
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        Real.cos (torusPhase D m k x - torusPhase D m k y) *
          torusFKConnProb D m q (by omega) hp0 hp1 x y) /
        (Fintype.card (TorusVertex D m) : ℝ) := by
    field_simp [hlam_pos.ne', hcard_pos.ne']
  have hrhs_simp :
      (((q : ℝ) ^ 2 / ((q : ℝ) - 1)) *
        ((lam * (Fintype.card (TorusVertex D m) : ℝ)) / (-Real.log (1 - p)))) /
        (lam ^ 2 * (Fintype.card (TorusVertex D m) : ℝ)) =
      ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) / ((-Real.log (1 - p)) * lam) := by
    have hq_sub : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    field_simp [hlam_pos.ne', hcard_pos.ne', hβ_pos.ne', hq_sub]
  rw [hlhs_simp, hrhs_simp] at hdiv
  exact hdiv

end TorusFKFourierBound

/-! ## Section 3: Exact Discrete Fourier Orthogonality & FSS76 Long-Range Order Lower Bound -/

section TorusLongRangeOrder

/-- 1D geometric root-of-unity sum over `Fin (2 * m)`:
    `∑ r : Fin (2 * m), exp (i * π * r * (a - b) / m) = if a = b then 2 * m else 0`. -/
lemma sum_cexp_fin_2m {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m)) :
    (∑ r : Fin (2 * m),
      Complex.exp (Complex.I * ((Real.pi * ((r.val : ℝ) * (((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ))) : ℝ) : ℂ))) =
    if a = b then ((2 * m : ℕ) : ℂ) else 0 := by
  let z : ℂ := Complex.exp (Complex.I * ((Real.pi * (((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ)) : ℝ) : ℂ))
  have hpow : ∀ r : Fin (2 * m),
      Complex.exp (Complex.I * ((Real.pi * ((r.val : ℝ) * (((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ))) : ℝ) : ℂ)) =
      z ^ r.val := by
    intro r
    dsimp [z]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => z ^ r)]
  split_ifs with hab
  · subst hab
    have hz1 : z = 1 := by
      dsimp [z]
      simp
    simp [hz1]
  · have hzne : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨n, hn⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hreal : (Real.pi * (((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ))) = (n : ℝ) * (2 * Real.pi) := by
        have h1 : Complex.I * ((Real.pi * (((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ)) : ℝ) : ℂ) =
            Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [hn]; push_cast; ring
        have h2 := mul_left_cancel₀ hI h1
        exact_mod_cast h2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hab_eq : (a.val : ℝ) - (b.val : ℝ) = (n : ℝ) * (2 * (m : ℝ)) := by
        have hdiv : ((a.val : ℝ) - (b.val : ℝ)) / (m : ℝ) = (n : ℝ) * 2 := by
          apply mul_left_cancel₀ hpi_ne
          linarith
        rw [div_eq_iff hm_pos.ne'] at hdiv
        linarith
      have ha_lt : (a.val : ℝ) < 2 * (m : ℝ) := by exact_mod_cast a.isLt
      have hb_lt : (b.val : ℝ) < 2 * (m : ℝ) := by exact_mod_cast b.isLt
      have ha_nn : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      have hb_nn : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
      have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
      have hn_lt : (n : ℝ) < 1 := by nlinarith
      have hn_gt' : (-1 : ℤ) < n := by exact_mod_cast hn_gt
      have hn_lt' : n < (1 : ℤ) := by exact_mod_cast hn_lt
      have hn0 : n = 0 := by omega
      rw [hn0] at hab_eq
      simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hab_eq
      have hab_nat : a.val = b.val := by exact_mod_cast hab_eq
      exact hab (Fin.ext hab_nat)
    rw [geom_sum_eq hzne]
    have hzpow : z ^ (2 * m) = 1 := by
      dsimp [z]
      rw [← Complex.exp_natCast_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨(a.val : ℤ) - (b.val : ℤ), ?_⟩
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast
      field_simp [hm_ne]
    rw [hzpow, sub_self, zero_div]

/-- Exact `D`-dimensional discrete Fourier orthogonality on `𝕋_{2m}^D`:
    `∑ k, cos(θ_k(x) - θ_k(y)) = if x = y then (2 * m) ^ D else 0`. -/
theorem sum_torusCos_sub_eq {D m : ℕ} (hm : 1 ≤ m) (x y : TorusVertex D m) :
    ∑ k : TorusVertex D m, Real.cos (torusPhase D m k x - torusPhase D m k y) =
      if x = y then (Fintype.card (TorusVertex D m) : ℝ) else 0 := by
  have hre : ∀ k : TorusVertex D m,
      Real.cos (torusPhase D m k x - torusPhase D m k y) =
      (∏ j : Fin D, Complex.exp (Complex.I *
        ((Real.pi * (((k j).val : ℝ) * ((((x j).val : ℝ) - ((y j).val : ℝ)) / (m : ℝ))) : ℝ) : ℂ))).re := by
    intro k
    rw [← Complex.exp_sum]
    have harg :
        (∑ j : Fin D, Complex.I *
          ((Real.pi * (((k j).val : ℝ) * ((((x j).val : ℝ) - ((y j).val : ℝ)) / (m : ℝ))) : ℝ) : ℂ)) =
        ((torusPhase D m k x - torusPhase D m k y : ℝ) : ℂ) * Complex.I := by
      unfold torusPhase
      rw [← Finset.mul_sum]
      have hreal :
          (Real.pi / (m : ℝ)) * ∑ j : Fin D, ((k j).val : ℝ) * ((x j).val : ℝ) -
          (Real.pi / (m : ℝ)) * ∑ j : Fin D, ((k j).val : ℝ) * ((y j).val : ℝ) =
          ∑ j : Fin D, Real.pi * (((k j).val : ℝ) * ((((x j).val : ℝ) - ((y j).val : ℝ)) / (m : ℝ))) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hreal]
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre]
  rw [← Complex.re_sum]
  have hprod_sum :
      (∑ k : TorusVertex D m, ∏ j : Fin D, Complex.exp (Complex.I *
        ((Real.pi * (((k j).val : ℝ) * ((((x j).val : ℝ) - ((y j).val : ℝ)) / (m : ℝ))) : ℝ) : ℂ))) =
      ∏ j : Fin D, ∑ r : Fin (2 * m), Complex.exp (Complex.I *
        ((Real.pi * ((r.val : ℝ) * ((((x j).val : ℝ) - ((y j).val : ℝ)) / (m : ℝ))) : ℝ) : ℂ)) := by
    exact (Fintype.prod_sum (fun (j : Fin D) (r : Fin (2 * m)) =>
      Complex.exp (Complex.I *
        ((Real.pi * ((r.val : ℝ) * ((((x j).val : ℝ) - ((y j).val : ℝ)) / (m : ℝ))) : ℝ) : ℂ)))).symm
  rw [hprod_sum]
  simp_rw [sum_cexp_fin_2m hm]
  split_ifs with hxy
  · subst hxy
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_pow, Complex.natCast_re, card_torusVertex_eq]
  · have hex : ∃ j : Fin D, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hzero : (∏ j : Fin D, if x j = y j then ((2 * m : ℕ) : ℂ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      simp [hj₀]
    rw [hzero, Complex.zero_re]

/-- Self-connectivity on the torus equals `1`: `ϕ_TorusFK(x ↔ x) = 1`. -/
lemma torusFKConnProb_self (D m q : ℕ) (hq : 1 ≤ q) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x : TorusVertex D m) :
    torusFKConnProb D m q hq hp0 hp1 x x = 1 := by
  unfold torusFKConnProb FinDist.expect
  have hreach : ∀ ω : TorusEdge D m → Bool,
      (@ite ℝ ((openGraph (torusEdgeEnds D m) ω).Reachable x x) (Classical.propDecidable _) 1 0) = 1 := by
    intro ω
    split_ifs with h
    · rfl
    · exact (h SimpleGraph.Reachable.rfl).elim
  simp_rw [hreach, mul_one]
  exact (fkDist (torusEdgeEnds D m) p (q : ℝ) hp0 hp1 (by exact_mod_cast (by omega : 0 < q))).sum_eq_one

/-- Exact Parseval / Fourier-inversion identity at the diagonal:
    `(1 / |𝕋_{2m}^D|) * ∑ k, φ̂_avg(k) = 1`. -/
theorem torus_fk_fourier_sum_eq_one (D m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ k : TorusVertex D m, torusFKFourierAvg D m q hq hp0 hp1 k) /
      (Fintype.card (TorusVertex D m) : ℝ) = 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [card_torusVertex_eq]
    exact_mod_cast pow_pos (by omega : 0 < 2 * m) D
  unfold torusFKFourierAvg
  rw [← Finset.sum_div]
  have hswap :
      (∑ k : TorusVertex D m, ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        Real.cos (torusPhase D m k x - torusPhase D m k y) *
          torusFKConnProb D m q hq hp0 hp1 x y) =
      ∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        (∑ k : TorusVertex D m, Real.cos (torusPhase D m k x - torusPhase D m k y)) *
          torusFKConnProb D m q hq hp0 hp1 x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_torusCos_sub_eq hm]
  have hdiag :
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        (if x = y then (Fintype.card (TorusVertex D m) : ℝ) else 0) *
          torusFKConnProb D m q hq hp0 hp1 x y) =
      (Fintype.card (TorusVertex D m) : ℝ) ^ 2 := by
    have hinner : ∀ x : TorusVertex D m,
        (∑ y : TorusVertex D m,
          (if x = y then (Fintype.card (TorusVertex D m) : ℝ) else 0) *
            torusFKConnProb D m q hq hp0 hp1 x y) =
        (Fintype.card (TorusVertex D m) : ℝ) := by
      intro x
      have hterm : ∀ y : TorusVertex D m,
          (if x = y then (Fintype.card (TorusVertex D m) : ℝ) else 0) *
            torusFKConnProb D m q hq hp0 hp1 x y =
          if y = x then (Fintype.card (TorusVertex D m) : ℝ) else 0 := by
        intro y
        by_cases h : y = x
        · subst h; simp [torusFKConnProb_self]
        · have h' : x ≠ y := Ne.symm h
          simp [h, h']
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  rw [hdiag]
  field_simp [hcard_pos.ne']

/-- **Finite-Volume `D`-Dimensional Lattice Green's Function (Watson Integral)** on `𝕋_{2m}^D`:
    `I_{D, m} = (1 / |𝕋_{2m}^D|) * ∑_{k ≠ 0} (1 / λ_k)`. -/
noncomputable def torusWatsonIntegral (D m : ℕ) (hm : 1 ≤ m) : ℝ :=
  (∑ k ∈ Finset.univ.erase (torusZeroMode D m hm), (1 / torusLapEigenvalue D m k)) /
    (Fintype.card (TorusVertex D m) : ℝ)

/-- **Concrete FSS76 Long-Range Order (Spontaneous Connectivity) Lower Bound for Torus FK**:
    For every dimension `D`, torus half-length `m ≥ 1`, integer cluster weight `q ≥ 2`, and
    `0 < p < 1`, the torus-averaged FK two-point connectivity satisfies:
    `1 - (q² / ((q - 1) * (-Real.log (1 - p)))) * torusWatsonIntegral D m hm`
    `  ≤ (1 / |𝕋_{2m}^D|²) * ∑ x, ∑ y, ϕ_TorusFK(x ↔ y)`. -/
theorem torus_fk_long_range_order_lb (D m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 - ((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p)))) * torusWatsonIntegral D m hm ≤
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        torusFKConnProb D m q (by omega) hp0 hp1 x y) /
      ((Fintype.card (TorusVertex D m) : ℝ) ^ 2) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (TorusVertex D m) : ℝ) := by
    rw [card_torusVertex_eq]
    exact_mod_cast pow_pos (by omega : 0 < 2 * m) D
  have hparseval := torus_fk_fourier_sum_eq_one D m q hm (by omega) hp0 hp1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (torusZeroMode D m hm)), add_div] at hparseval
  -- Zero mode term equals `(1 / |𝕋|²) * ∑ x, ∑ y, ϕ(x ↔ y)`.
  have hzero_mode :
      torusFKFourierAvg D m q (by omega) hp0 hp1 (torusZeroMode D m hm) /
        (Fintype.card (TorusVertex D m) : ℝ) =
      (∑ x : TorusVertex D m, ∑ y : TorusVertex D m,
        torusFKConnProb D m q (by omega) hp0 hp1 x y) /
      ((Fintype.card (TorusVertex D m) : ℝ) ^ 2) := by
    unfold torusFKFourierAvg
    have hphase0 : ∀ x : TorusVertex D m, torusPhase D m (torusZeroMode D m hm) x = 0 := by
      intro x; simp [torusPhase, torusZeroMode]
    simp_rw [hphase0, sub_self, Real.cos_zero, one_mul, div_div, sq]
  -- Nonzero modes are bounded termwise by `torus_fk_fourier_infrared_bound`.
  have hnonzero_ub :
      (∑ k ∈ Finset.univ.erase (torusZeroMode D m hm),
        torusFKFourierAvg D m q (by omega) hp0 hp1 k) /
        (Fintype.card (TorusVertex D m) : ℝ) ≤
      ((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p)))) * torusWatsonIntegral D m hm := by
    unfold torusWatsonIntegral
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hcard_pos.le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkne : k ≠ torusZeroMode D m hm := (Finset.mem_erase.mp hk).1
    have hfb := torus_fk_fourier_infrared_bound D m q hm hq hp0 hp1 hkne
    have hrew :
        ((q : ℝ) ^ 2 / ((q : ℝ) - 1)) / ((-Real.log (1 - p)) * torusLapEigenvalue D m k) =
        ((q : ℝ) ^ 2 / (((q : ℝ) - 1) * (-Real.log (1 - p)))) *
          (1 / torusLapEigenvalue D m k) := by
      rw [div_div, mul_one_div, div_div, mul_assoc]
    linarith [hfb, hrew]
  rw [hzero_mode] at hparseval
  linarith

end TorusLongRangeOrder

end SlabPercolation
