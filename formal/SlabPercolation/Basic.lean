import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-- A finite simple graph with vertex type `V` and edge set `E`. -/
structure FiniteGraph (V : Type*) [Fintype V] [DecidableEq V] where
  edges : Finset (V × V)
  irrefl : ∀ e ∈ edges, e.1 ≠ e.2

/-- A finite bond configuration `ω : E → Bool`. -/
abbrev BondConfig {V : Type*} [Fintype V] [DecidableEq V] (G : FiniteGraph V) :=
  { e // e ∈ G.edges } → Bool

/-- A Potts spin configuration `σ : V → Fin q`. -/
abbrev SpinConfig (V : Type*) (q : ℕ) := V → Fin q

/-- Finite-volume Potts Hamiltonian weight with coupling `b > 0` and field `H : V → Fin q → ℝ`. -/
noncomputable def pottsWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteGraph V) (q : ℕ) (b : ℝ) (H : V → Fin q → ℝ)
    (σ : SpinConfig V q) : ℝ :=
  Real.exp
    (b * (∑ e ∈ G.edges, if σ e.1 = σ e.2 then (1 : ℝ) else 0) +
      ∑ v : V, H v (σ v))

/-- Finite-volume relative entropy (KL divergence) between two distributions on a finite type `α`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (Q P : α → ℝ) : ℝ :=
  ∑ x : α, if Q x = 0 then 0 else Q x * Real.log (Q x / P x)

/-- Positivity of Potts weights. -/
theorem pottsWeight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteGraph V) (q : ℕ) (b : ℝ) (H : V → Fin q → ℝ) (σ : SpinConfig V q) :
    0 < pottsWeight G q b H σ :=
  Real.exp_pos _

/-- Finite-volume Potts partition function `Z(H) = ∑_σ pottsWeight G q b H σ`. -/
noncomputable def pottsZ {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteGraph V) (q : ℕ) (b : ℝ) (H : V → Fin q → ℝ) : ℝ :=
  ∑ σ : SpinConfig V q, pottsWeight G q b H σ

theorem pottsZ_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteGraph V) (q : ℕ) [NeZero q] (b : ℝ) (H : V → Fin q → ℝ) :
    0 < pottsZ G q b H := by
  unfold pottsZ
  apply Finset.sum_pos
  · intro σ _; exact pottsWeight_pos G q b H σ
  · exact Finset.univ_nonempty

/-- Atomic external statistical-mechanics parameters for a nearest-neighbour
    random-cluster model on `ℤ^d` with integer weight `q ≥ 2`. -/
structure RCMParams where
  d : ℕ
  q : ℕ
  hd : 3 ≤ d
  hq : 2 ≤ q
  p_c : ℝ
  p_hat_c : ℝ
  hp_c_mem : 0 < p_c ∧ p_c < 1

end SlabPercolation
