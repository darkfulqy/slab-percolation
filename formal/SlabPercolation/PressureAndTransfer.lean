/-
  SlabPercolation/PressureAndTransfer.lean
  =============================================================================
  Zero-axiom formalization of Sections 4–7 (Pressure Convexity, Simplex
  Geometry & Quantitative Bulk Colour Selection, Pressure Slopes & Patched
  Eq. (5.3) liminf Cut Bound, Lemma 6.1 Two-Arm Exponent Decay, Lemma 7.1
  Edwards–Sokal Second-Moment & Conditional Jensen Column Penalty, Lemma 7.2
  Patched Eq. (7.2) Asymptotic Scale Separations, and Proposition 7.3
  Supermultiplicativity of the Window-Distributed Reward `g_h`).

  Contents:
    1. Finite-volume log-partition pressure `logPartition`, exact convexity
       (supporting hyperplane) via Jensen's inequality for `exp`, 1-Lipschitz
       sup-norm stability, and zero-field Jensen lower bound (`≥ h² / q`).
    2. Ordered colour simplex geometry (Prop. 4.2 & Prop. 6.2):
       - `mVec`, `vVec`, pairwise sup distance `= θ`
       - Unique squared-norm maximizer on the simplex (`simplex_vertex_stability`)
       - Consecutive window mean continuity (`consecutive_window_same_colour`)
       - Linear functional vertex maximizer (`simplex_linear_maximizer`)
    3. Section 5: Lemma 5.1 lower-slope colour forcing (`lemma_5_1_lower_slope_forcing`)
       and Patched Eq. (5.3) `Filter.liminf` cutting-step bound (`prop_5_2_liminf_cut_bound`).
    4. Section 6: Lemma 6.1 neighbour two-arm inequality (`lemma_6_1_neighbour_two_arm`)
       and arbitrary-small-exponent path-step bound (`lemma_6_1_exponent_arbitrarily_small`),
       plus Eq. (6.5) finite-box zero-mode averaging existence (`prop_6_2_zero_mode_exists`).
    5. Section 7:
       - Centred spin inner product `centredSpinDot` and Edwards–Sokal
         conditional second-moment identity `es_conditional_second_moment_eq`
         (`E[|Y_x(W)|^2 | ω] = c_q * B_x(W)`)
       - Conditional Jensen inequality `lemma_7_1_conditional_jensen`
         (`exp(-u c_q ∑ B_x) ≤ E[exp(-u ∑ |Y_x|^2) | ω]`)
       - Patched Eq. (7.2) scale separations:
         * `eq_7_2_h_div_u_tendsto_zero`: `h(m) / u(m) ≤ 2 (log m)^{-1/8} → 0`
         * `eq_7_2_logL_div_k_tendsto_zero`: `log(3 m³) / k(m) → 0`
         * `prop_7_3_m_inv_sq_log_tendsto_zero`: `m⁻² * log m → 0`
       - Proposition 7.3 window-distributed reward supermultiplicativity:
         `prop_7_3_gh_supermultiplicative` (`g_h(x + y) ≥ g_h(x) * g_h(y)` for all `x, y ≥ 0`).
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy
import SlabPercolation.BlockRenormalization
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
open Finset Real Filter Topology

namespace SlabPercolation

/-! ### Part 1: Finite-Volume Log-Partition Pressure, Convexity & Lipschitz Bounds -/

section FiniteVolumePressure

variable {Ω : Type*} [Fintype Ω]

/-- Unnormalized partition function `Z(w, V) = ∑ ω, w ω * exp (V ω)`. -/
noncomputable def partFn (w V : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * Real.exp (V ω)

/-- Log-partition pressure `P(w, V) = log (∑ ω, w ω * exp (V ω))`. -/
noncomputable def logPartition (w V : Ω → ℝ) : ℝ :=
  Real.log (partFn w V)

/-- Gibbs probability weight at potential `V`. -/
noncomputable def gibbsProb (w V : Ω → ℝ) (ω : Ω) : ℝ :=
  w ω * Real.exp (V ω) / partFn w V

lemma partFn_pos {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < ∑ ω, w ω) (V : Ω → ℝ) :
    0 < partFn w V := by
  have hex : ∃ ω₀ : Ω, 0 < w ω₀ := by
    by_contra h
    push_neg at h
    have hzero : ∑ ω : Ω, w ω ≤ 0 := Finset.sum_nonpos (fun ω _ => h ω)
    linarith
  rcases hex with ⟨ω₀, hω₀⟩
  unfold partFn
  exact Finset.sum_pos' (fun ω _ => mul_nonneg (hw ω) (Real.exp_pos _).le)
    ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (Real.exp_pos _)⟩

lemma gibbsProb_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < ∑ ω, w ω)
    (V : Ω → ℝ) (ω : Ω) : 0 ≤ gibbsProb w V ω :=
  div_nonneg (mul_nonneg (hw ω) (Real.exp_pos _).le) (partFn_pos hw hw_pos V).le

lemma gibbsProb_sum_one {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < ∑ ω, w ω)
    (V : Ω → ℝ) : ∑ ω : Ω, gibbsProb w V ω = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  exact div_self (partFn_pos hw hw_pos V).ne'

/-- **Supporting-hyperplane / convexity inequality for finite-volume log-partition**:
    `logPartition w V' - logPartition w V ≥ ∑ ω, gibbsProb w V ω * (V' ω - V ω)`.
    Proved directly via Jensen's inequality for `Real.exp` with zero calculus. -/
theorem logPartition_supporting_plane {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < ∑ ω, w ω)
    (V V' : Ω → ℝ) :
    ∑ ω : Ω, gibbsProb w V ω * (V' ω - V ω) ≤ logPartition w V' - logPartition w V := by
  have hZV : 0 < partFn w V := partFn_pos hw hw_pos V
  have hZV' : 0 < partFn w V' := partFn_pos hw hw_pos V'
  have hratio : partFn w V' / partFn w V =
      ∑ ω : Ω, gibbsProb w V ω * Real.exp (V' ω - V ω) := by
    have hlhs : partFn w V' / partFn w V =
        ∑ ω : Ω, w ω * Real.exp (V' ω) / partFn w V := by
      rw [← Finset.sum_div]; rfl
    rw [hlhs]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold gibbsProb
    rw [Real.exp_sub]
    field_simp [hZV.ne', (Real.exp_pos (V ω)).ne']
  have hjensen :
      Real.exp (∑ ω : Ω, gibbsProb w V ω * (V' ω - V ω)) ≤
        ∑ ω : Ω, gibbsProb w V ω * Real.exp (V' ω - V ω) := by
    simpa [smul_eq_mul] using
      convexOn_exp.map_sum_le
        (t := Finset.univ)
        (w := fun ω => gibbsProb w V ω)
        (p := fun ω => V' ω - V ω)
        (fun ω _ => gibbsProb_nonneg hw hw_pos V ω)
        (gibbsProb_sum_one hw hw_pos V)
        (fun _ _ => Set.mem_univ _)
  rw [← hratio] at hjensen
  have hlog : ∑ ω : Ω, gibbsProb w V ω * (V' ω - V ω) ≤ Real.log (partFn w V' / partFn w V) := by
    rw [← Real.log_exp (∑ ω : Ω, gibbsProb w V ω * (V' ω - V ω))]
    exact Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_div hZV'.ne' hZV.ne'] at hlog
  exact hlog

/-- **Sup-norm 1-Lipschitz bound for `logPartition`** (used in Lemma 5.1, Lemma 7.1, Prop. 7.3):
    if `|V' ω - V ω| ≤ δ` for all `ω`, then `|logPartition w V' - logPartition w V| ≤ δ`. -/
theorem logPartition_lipschitz {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < ∑ ω, w ω)
    (V V' : Ω → ℝ) (δ : ℝ) (hdiff : ∀ ω, |V' ω - V ω| ≤ δ) :
    |logPartition w V' - logPartition w V| ≤ δ := by
  have h1 : logPartition w V' - logPartition w V ≤ δ := by
    have hsup := logPartition_supporting_plane hw hw_pos V' V
    have hbd : -δ ≤ ∑ ω : Ω, gibbsProb w V' ω * (V ω - V' ω) := by
      have hterm : ∀ ω : Ω, gibbsProb w V' ω * (-δ) ≤ gibbsProb w V' ω * (V ω - V' ω) := by
        intro ω
        apply mul_le_mul_of_nonneg_left _ (gibbsProb_nonneg hw hw_pos V' ω)
        have := (abs_le.mp (hdiff ω)).2
        linarith
      calc -δ = (∑ ω : Ω, gibbsProb w V' ω) * (-δ) := by
                rw [gibbsProb_sum_one hw hw_pos V', one_mul]
           _ = ∑ ω : Ω, gibbsProb w V' ω * (-δ) := by rw [Finset.sum_mul]
           _ ≤ ∑ ω : Ω, gibbsProb w V' ω * (V ω - V' ω) := Finset.sum_le_sum (fun ω _ => hterm ω)
    linarith
  have h2 : -(logPartition w V' - logPartition w V) ≤ δ := by
    have hsup := logPartition_supporting_plane hw hw_pos V V'
    have hbd : -δ ≤ ∑ ω : Ω, gibbsProb w V ω * (V' ω - V ω) := by
      have hterm : ∀ ω : Ω, gibbsProb w V ω * (-δ) ≤ gibbsProb w V ω * (V' ω - V ω) := by
        intro ω
        apply mul_le_mul_of_nonneg_left _ (gibbsProb_nonneg hw hw_pos V ω)
        exact (abs_le.mp (hdiff ω)).1
      calc -δ = (∑ ω : Ω, gibbsProb w V ω) * (-δ) := by
                rw [gibbsProb_sum_one hw hw_pos V, one_mul]
           _ = ∑ ω : Ω, gibbsProb w V ω * (-δ) := by rw [Finset.sum_mul]
           _ ≤ ∑ ω : Ω, gibbsProb w V ω * (V' ω - V ω) := Finset.sum_le_sum (fun ω _ => hterm ω)
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Zero-field Jensen lower bound** (Lemma 5.1 & Proposition 7.3):
    if `E_0[U] = 1/q`, then `logPartition w (h² · U) - logPartition w 0 ≥ h² / q`. -/
theorem logPartition_zero_field_jensen {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw_pos : 0 < ∑ ω, w ω)
    (U : Ω → ℝ) (q : ℕ) (h : ℝ)
    (hsym : ∑ ω : Ω, gibbsProb w 0 ω * U ω = (q : ℝ)⁻¹) :
    h ^ 2 / (q : ℝ) ≤ logPartition w (fun ω => h ^ 2 * U ω) - logPartition w 0 := by
  have hsup := logPartition_supporting_plane hw hw_pos 0 (fun ω => h ^ 2 * U ω)
  have hsimp : ∑ ω : Ω, gibbsProb w 0 ω * (h ^ 2 * U ω - (0 : Ω → ℝ) ω) =
      h ^ 2 * (∑ ω : Ω, gibbsProb w 0 ω * U ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Pi.zero_apply, sub_zero]
    ring
  rw [hsimp, hsym, ← div_eq_mul_inv] at hsup
  exact hsup

end FiniteVolumePressure

/-! ### Part 2: Ordered Colour Simplex Geometry (Propositions 4.2 & 6.2) -/

section SimplexGeometry

/-- Ordered pure-phase colour probability vector `m^a = γ 1 + θ e_a`,
    where `γ = (1 - θ) / q`. -/
noncomputable def mVec (q : ℕ) (θ : ℝ) (a c : Fin q) : ℝ :=
  (1 - θ) / (q : ℝ) + θ * (if c = a then 1 else 0)

/-- Centred ordered vertex `v_a = θ (e_a - q⁻¹ 1) = m^a - q⁻¹ 1`. -/
noncomputable def vVec (q : ℕ) (θ : ℝ) (a c : Fin q) : ℝ :=
  θ * ((if c = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹)

lemma mVec_sub_unif (q : ℕ) (hq : 0 < q) (θ : ℝ) (a c : Fin q) :
    mVec q θ a c - (q : ℝ)⁻¹ = vVec q θ a c := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold mVec vVec
  split_ifs
  · field_simp [hqne]; ring
  · field_simp [hqne]; ring

lemma mVec_sum_one (q : ℕ) (hq : 0 < q) (θ : ℝ) (a : Fin q) :
    ∑ c : Fin q, mVec q θ a c = 1 := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold mVec
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  field_simp [hqne]; ring

/-- **Section 4 pairwise sup distance**: for distinct colours `a ≠ b` and `θ ≥ 0`,
    `|m^a(a) - m^b(a)| = θ` and `|m^a(c) - m^b(c)| ≤ θ` for all `c`. -/
theorem mVec_pairwise_sup_dist (q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) {a b : Fin q} (hab : a ≠ b) :
    |mVec q θ a a - mVec q θ b a| = θ ∧ ∀ c : Fin q, |mVec q θ a c - mVec q θ b c| ≤ θ := by
  constructor
  · unfold mVec
    simp only [↓reduceIte, hab, mul_one, mul_zero, add_zero]
    have : (1 - θ) / (q : ℝ) + θ - (1 - θ) / (q : ℝ) = θ := by ring
    rw [this, abs_of_nonneg hθ]
  · intro c
    unfold mVec
    by_cases hca : c = a
    · subst hca
      simp only [↓reduceIte, hab, mul_one, mul_zero, add_zero]
      have : (1 - θ) / (q : ℝ) + θ - (1 - θ) / (q : ℝ) = θ := by ring
      rw [this, abs_of_nonneg hθ]
    · by_cases hcb : c = b
      · subst hcb
        simp only [hca, ↓reduceIte, mul_one, mul_zero, add_zero]
        have : (1 - θ) / (q : ℝ) - ((1 - θ) / (q : ℝ) + θ) = -θ := by ring
        rw [this, abs_neg, abs_of_nonneg hθ]
      · simp only [hca, hcb, ↓reduceIte, mul_zero, add_zero, sub_self, abs_zero]
        exact hθ

/-- **Proposition 6.2 quantitative simplex vertex stability**:
    if `t : Fin q → ℝ` is a probability vector (`t c ≥ 0`, `∑ t = 1`) whose
    squared centred norm is within `ε` of `ρ = (1 - 1/q) θ²`, then some
    coordinate `a` satisfies `t a ≥ 1 - ε / θ²`. -/
theorem simplex_vertex_stability {q : ℕ} (hq : 0 < q) {θ ε : ℝ} (hθ : 0 < θ)
    (t : Fin q → ℝ) (ht_nonneg : ∀ c, 0 ≤ t c) (ht_sum : ∑ c : Fin q, t c = 1)
    (hnorm : (1 - (q : ℝ)⁻¹) * θ ^ 2 - ε ≤ ∑ c : Fin q, (θ * (t c - (q : ℝ)⁻¹)) ^ 2) :
    ∃ a : Fin q, 1 - ε / θ ^ 2 ≤ t a := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  refine ⟨a, ?_⟩
  have hsq_le : ∑ c : Fin q, (t c) ^ 2 ≤ t a := by
    calc ∑ c : Fin q, (t c) ^ 2
        = ∑ c : Fin q, t c * t c := by simp_rw [sq]
      _ ≤ ∑ c : Fin q, t c * t a :=
          Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (ha_max c (Finset.mem_univ c)) (ht_nonneg c))
      _ = (∑ c : Fin q, t c) * t a := by rw [← Finset.sum_mul]
      _ = t a := by rw [ht_sum, one_mul]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hid :
      (1 - (q : ℝ)⁻¹) * θ ^ 2 - ∑ c : Fin q, (θ * (t c - (q : ℝ)⁻¹)) ^ 2 =
        θ ^ 2 * (1 - ∑ c : Fin q, (t c) ^ 2) := by
    have hsum :
        ∑ c : Fin q, (θ * (t c - (q : ℝ)⁻¹)) ^ 2 =
          θ ^ 2 * (∑ c : Fin q, (t c) ^ 2 - 2 * (q : ℝ)⁻¹ * (∑ c : Fin q, t c) +
            ∑ _c : Fin q, ((q : ℝ)⁻¹) ^ 2) := by
      have hterm : ∀ c : Fin q,
          (θ * (t c - (q : ℝ)⁻¹)) ^ 2 =
            θ ^ 2 * ((t c) ^ 2 - 2 * (q : ℝ)⁻¹ * t c + ((q : ℝ)⁻¹) ^ 2) := by
        intro c; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
               ← Finset.mul_sum]
    rw [hsum, ht_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hqne]; ring
  have hgap : θ ^ 2 * (1 - t a) ≤ ε := by
    have h1 : θ ^ 2 * (1 - ∑ c : Fin q, (t c) ^ 2) ≤ ε := by linarith
    have h2 : θ ^ 2 * (1 - t a) ≤ θ ^ 2 * (1 - ∑ c : Fin q, (t c) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
    linarith
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
  have hdiv : 1 - t a ≤ ε / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]
    linarith
  linarith

/-- **Consecutive window colour locking** (Props. 4.2, 6.2 & 7.3):
    if a sequence of vectors `u : ℕ → Fin q → ℝ` satisfies
    (i) consecutive steps `|u(j+1) c - u(j) c| ≤ δ_step`,
    (ii) every step is within `δ_vtx` of some ordered vertex `mVec q θ (lab j)`, and
    (iii) `2 * δ_vtx + δ_step < θ`,
    then all indices `j` select the exact same bulk colour `lab 0`. -/
theorem consecutive_window_same_colour {q : ℕ} {θ δ_vtx δ_step : ℝ}
    (hθ : 0 ≤ θ) (hsep : 2 * δ_vtx + δ_step < θ)
    (u : ℕ → Fin q → ℝ) (lab : ℕ → Fin q)
    (hstep : ∀ j c, |u (j + 1) c - u j c| ≤ δ_step)
    (hnear : ∀ j c, |u j c - mVec q θ (lab j) c| ≤ δ_vtx) :
    ∀ j, lab j = lab 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    by_contra hne
    have hne' : lab (j + 1) ≠ lab j := by rwa [ih]
    have hdist := (mVec_pairwise_sup_dist q hθ hne').1
    set a := lab (j + 1)
    have htri : |mVec q θ a a - mVec q θ (lab j) a| ≤
        |u (j + 1) a - mVec q θ a a| + |u (j + 1) a - u j a| + |u j a - mVec q θ (lab j) a| := by
      have hdecomp : mVec q θ a a - mVec q θ (lab j) a =
          -(u (j + 1) a - mVec q θ a a) + (u (j + 1) a - u j a) + (u j a - mVec q θ (lab j) a) := by
        ring
      rw [hdecomp]
      calc |-(u (j + 1) a - mVec q θ a a) + (u (j + 1) a - u j a) + (u j a - mVec q θ (lab j) a)|
          ≤ |-(u (j + 1) a - mVec q θ a a) + (u (j + 1) a - u j a)| + |u j a - mVec q θ (lab j) a| :=
            abs_add_le _ _
        _ ≤ |-(u (j + 1) a - mVec q θ a a)| + |u (j + 1) a - u j a| + |u j a - mVec q θ (lab j) a| := by
            linarith [abs_add_le (-(u (j + 1) a - mVec q θ a a)) (u (j + 1) a - u j a)]
        _ = |u (j + 1) a - mVec q θ a a| + |u (j + 1) a - u j a| + |u j a - mVec q θ (lab j) a| := by
            rw [abs_neg]
    have h1 := hnear (j + 1) a
    have h2 := hstep j a
    have h3 := hnear j a
    linarith

/-- **Proposition 6.2 linear functional maximizer on the simplex**:
    for `w = ∑_b t_b v_b` (`∑ t = 1`) and any vertex `v_a`,
    `v_a · v_a - w · v_a = θ² (1 - t_a)`. Hence `w · v_a ≥ (1 - 1/q)θ² - ε`
    forces `t_a ≥ 1 - ε / θ²`. -/
theorem simplex_linear_maximizer {q : ℕ} (hq : 0 < q) {θ : ℝ} (a : Fin q)
    (t : Fin q → ℝ) (ht_sum : ∑ b : Fin q, t b = 1) :
    (1 - (q : ℝ)⁻¹) * θ ^ 2 -
      ∑ c : Fin q, (∑ b : Fin q, t b * vVec q θ b c) * vVec q θ a c =
      θ ^ 2 * (1 - t a) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdot : ∀ b : Fin q,
      ∑ c : Fin q, vVec q θ b c * vVec q θ a c =
        θ ^ 2 * ((if b = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹) := by
    intro b
    unfold vVec
    have hterm : ∀ c : Fin q,
        θ * ((if c = b then (1 : ℝ) else 0) - (q : ℝ)⁻¹) *
        (θ * ((if c = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) =
        θ ^ 2 * ((if c = b ∧ c = a then (1 : ℝ) else 0)
          - (q : ℝ)⁻¹ * (if c = b then (1 : ℝ) else 0)
          - (q : ℝ)⁻¹ * (if c = a then (1 : ℝ) else 0)
          + ((q : ℝ)⁻¹) ^ 2) := by
      intro c
      split_ifs <;> first | tauto | ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
             ← Finset.mul_sum]
    have h1 : ∑ c : Fin q, (if c = b ∧ c = a then (1 : ℝ) else 0) =
        if b = a then 1 else 0 := by
      by_cases hba : b = a
      · subst hba
        simp only [and_self, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [hba, ↓reduceIte]
        exact Finset.sum_eq_zero fun c _ => by
          rw [if_neg]
          rintro ⟨rfl, rfl⟩
          exact hba rfl
    rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
               Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hqne]; ring
  have hswap :
      ∑ c : Fin q, (∑ b : Fin q, t b * vVec q θ b c) * vVec q θ a c =
        ∑ b : Fin q, t b * (∑ c : Fin q, vVec q θ b c * vVec q θ a c) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hswap]
  simp_rw [hdot]
  have hlin : ∑ b : Fin q, t b * (θ ^ 2 * ((if b = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) =
      θ ^ 2 * (t a - (q : ℝ)⁻¹) := by
    have hterm : ∀ b : Fin q,
        t b * (θ ^ 2 * ((if b = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) =
          θ ^ 2 * ((if b = a then t b else 0) - (q : ℝ)⁻¹ * t b) := by
      intro b; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ht_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  rw [hlin]
  ring

end SimplexGeometry

/-! ### Part 3: Section 5 — Lemma 5.1 Colour Forcing & Patched Eq. (5.3) `liminf` Cut Bound -/

section Section5SlopesAndCut

/-- **Lemma 5.1 / Proposition 7.3 lower-slope colour forcing**:
    given `γ = (1 - θ) / q` and `α = γ + θ` with `θ > 0`, `q ≥ 2`, if a scalar
    slope `g` satisfies both `g ≥ 1/q - δ` and either `|g - α| ≤ ε` or `|g - γ| ≤ ε`,
    where `δ + ε < θ / q`, then `g` is forced to be near `α` (i.e. `g ≥ α - ε`). -/
theorem lemma_5_1_lower_slope_forcing {q : ℕ} (hq : 0 < q) {θ δ ε g : ℝ}
    (hgap : δ + ε < θ / (q : ℝ))
    (hlow : (q : ℝ)⁻¹ - δ ≤ g)
    (hcases : |g - ((1 - θ) / (q : ℝ) + θ)| ≤ ε ∨ |g - (1 - θ) / (q : ℝ)| ≤ ε) :
    (1 - θ) / (q : ℝ) + θ - ε ≤ g := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rcases hcases with hα | hγ
  · exact (abs_sub_le_iff.mp hα).2 |> fun h => by linarith
  · have hγ_upper : g ≤ (1 - θ) / (q : ℝ) + ε := by
      have := (abs_sub_le_iff.mp hγ).1
      linarith
    have hdiff : (q : ℝ)⁻¹ - (1 - θ) / (q : ℝ) = θ / (q : ℝ) := by
      field_simp [hqne]; ring
    linarith

/-- **Patched Eq. (5.3) `Filter.liminf` cutting-step bound (Proposition 5.2)**:
    Suppose `φ_k > 0` satisfies the tiling lower bound
    `φ_k ≥ (1 - p)^{D (6m + 1) (k s)^D / s} * d_sm^{k^D}` for all `k ≥ 1`,
    with `0 < 1 - p`, `0 < d_sm`, `s > 0`, and
    `∀ᶠ k in atTop, lam - ε ≤ -(k s)^{-D} * log φ_k` (i.e. `liminf ≥ lam`).
    Then `-s^{-D} * log d_sm ≥ lam - (-log(1 - p)) * D * (6m + 1) / s`. -/
theorem prop_5_2_liminf_cut_bound (D : ℕ) (m s p d_sm lam : ℝ)
    (hs : 0 < s) (h1p : 0 < 1 - p) (hd : 0 < d_sm)
    (φ : ℕ → ℝ) (_hφ_pos : ∀ k, 0 < φ k)
    (htile : ∀ k : ℕ, 1 ≤ k →
      (1 - p) ^ ((D : ℝ) * (6 * m + 1) * ((k : ℝ) * s) ^ D / s) * d_sm ^ (k ^ D) ≤ φ k)
    (hliminf : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      lam - ε ≤ -(((k : ℝ) * s) ^ D)⁻¹ * Real.log (φ k)) :
    lam - (-Real.log (1 - p)) * (D : ℝ) * (6 * m + 1) / s ≤ -(s ^ D)⁻¹ * Real.log d_sm := by
  suffices hε : ∀ ε > 0,
      lam - (-Real.log (1 - p)) * (D : ℝ) * (6 * m + 1) / s - ε ≤ -(s ^ D)⁻¹ * Real.log d_sm by
    by_contra hlt
    push_neg at hlt
    have hεpos : 0 < (lam - (-Real.log (1 - p)) * (D : ℝ) * (6 * m + 1) / s -
        (-(s ^ D)⁻¹ * Real.log d_sm)) / 2 := by linarith
    have hbound := hε _ hεpos
    linarith
  intro ε hεpos
  have hev := (hliminf ε hεpos).and (Filter.eventually_ge_atTop (1 : ℕ))
  rcases hev.exists with ⟨k, hk_lim, hk1⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hks_pos : 0 < ((k : ℝ) * s) ^ D := pow_pos (mul_pos hk_pos hs) D
  have h1p_pow_pos : 0 < (1 - p) ^ ((D : ℝ) * (6 * m + 1) * ((k : ℝ) * s) ^ D / s) :=
    Real.rpow_pos_of_pos h1p _
  have hd_pow_pos : 0 < d_sm ^ (k ^ D) := pow_pos hd _
  have hlog : Real.log ((1 - p) ^ ((D : ℝ) * (6 * m + 1) * ((k : ℝ) * s) ^ D / s) * d_sm ^ (k ^ D)) ≤
      Real.log (φ k) :=
    Real.log_le_log (mul_pos h1p_pow_pos hd_pow_pos) (htile k hk1)
  rw [Real.log_mul h1p_pow_pos.ne' hd_pow_pos.ne', Real.log_rpow h1p, Real.log_pow] at hlog
  have hneg : -(((k : ℝ) * s) ^ D)⁻¹ * Real.log (φ k) ≤
      -(((k : ℝ) * s) ^ D)⁻¹ *
        ((D : ℝ) * (6 * m + 1) * ((k : ℝ) * s) ^ D / s * Real.log (1 - p) +
          ((k ^ D : ℕ) : ℝ) * Real.log d_sm) := by
    have hinv_nonneg : 0 ≤ (((k : ℝ) * s) ^ D)⁻¹ := (inv_pos.mpr hks_pos).le
    nlinarith
  have hsimp :
      -(((k : ℝ) * s) ^ D)⁻¹ *
        ((D : ℝ) * (6 * m + 1) * ((k : ℝ) * s) ^ D / s * Real.log (1 - p) +
          ((k ^ D : ℕ) : ℝ) * Real.log d_sm) =
        (-Real.log (1 - p)) * (D : ℝ) * (6 * m + 1) / s + (-(s ^ D)⁻¹ * Real.log d_sm) := by
    have hsD_ne : s ^ D ≠ 0 := (pow_pos hs D).ne'
    have hkD_ne : (k : ℝ) ^ D ≠ 0 := (pow_pos hk_pos D).ne'
    have hpow_cast : ((k ^ D : ℕ) : ℝ) = (k : ℝ) ^ D := by push_cast; rfl
    rw [hpow_cast, mul_pow]
    field_simp [hkD_ne, hsD_ne, hs.ne']
    ring
  rw [hsimp] at hneg
  linarith

end Section5SlopesAndCut

/-! ### Part 4: Section 6 — Lemma 6.1 Two-Arm Bound & Eq. (6.5) Zero-Mode Averaging -/

section Section6TwoArmAndZeroMode

/-- **Lemma 6.1 neighbour two-arm bound**:
    for `0 < p < 1`, `q > 1`, `r_p = p / (p + q (1 - p))`, we have `0 < p - r_p`,
    so `(p - r_p) * P_ξ(T_R) ≤ P_w(ω_e) - P_f(ω_e)` yields
    `P_ξ(T_R) ≤ (P_w(ω_e) - P_f(ω_e)) / (p - r_p)`. -/
theorem lemma_6_1_neighbour_two_arm {p q pT pW pF : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < q)
    (hdom : (p - p / (p + q * (1 - p))) * pT ≤ pW - pF) :
    pT ≤ (pW - pF) / (p - p / (p + q * (1 - p))) := by
  have hden : 0 < p + q * (1 - p) := by nlinarith
  have hgap : 0 < p - p / (p + q * (1 - p)) := by
    have hgt1 : 1 < p + q * (1 - p) := by nlinarith
    have hlt : p / (p + q * (1 - p)) < p := (div_lt_iff₀ hden).mpr (by nlinarith)
    linarith
  exact (le_div_iff₀ hgap).mpr (by linarith)

/-- **Lemma 6.1 arbitrary-small-exponent path-step bound**:
    for any `d ≥ 1`, `K ≥ 0`, `0 < θ ≤ 1`, and any tolerance `ε > 0`,
    there exists a step size `k ≥ 1` such that for all `R ≥ 1`,
    `(θ² / 2) ^ (-(2 * d * K * Real.log R / k)) ≤ R ^ ε`. -/
theorem lemma_6_1_exponent_arbitrarily_small {d : ℕ} {K θ ε : ℝ}
    (_hK : 0 ≤ K) (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ R : ℝ, 1 ≤ R →
      (θ ^ 2 / 2) ^ (-(2 * (d : ℝ) * K * Real.log R / (k : ℝ))) ≤ R ^ ε := by
  have hhalf_pos : 0 < θ ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (d : ℝ) * K * Real.log (2 / θ ^ 2) / ε)
  refine ⟨max 1 N, le_max_left _ _, fun R hR => ?_⟩
  have hk_pos : (0 : ℝ) < (max 1 N : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
  have hk_ge : 2 * (d : ℝ) * K * Real.log (2 / θ ^ 2) / ε ≤ (max 1 N : ℕ) := by
    have : (N : ℝ) ≤ ((max 1 N : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 N
    linarith
  have hexp_le : 2 * (d : ℝ) * K * Real.log (2 / θ ^ 2) / ((max 1 N : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hε).mp hk_ge
    linarith
  have hR_pos : 0 < R := by linarith
  have hlogR_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR
  rw [Real.rpow_def_of_pos hhalf_pos, Real.rpow_def_of_pos hR_pos]
  apply Real.exp_le_exp.mpr
  have hlog_inv : Real.log (θ ^ 2 / 2) = -Real.log (2 / θ ^ 2) := by
    have hinv : θ ^ 2 / 2 = (2 / θ ^ 2)⁻¹ := by field_simp [(sq_pos_of_pos hθ0).ne']
    rw [hinv, Real.log_inv]
  rw [hlog_inv]
  have halg : -Real.log (2 / θ ^ 2) * -(2 * (d : ℝ) * K * Real.log R / ((max 1 N : ℕ) : ℝ)) =
      Real.log R * (2 * (d : ℝ) * K * Real.log (2 / θ ^ 2) / ((max 1 N : ℕ) : ℝ)) := by
    ring
  rw [halg]
  exact mul_le_mul_of_nonneg_left hexp_le hlogR_nonneg

/-- **Eq. (6.5) finite-box zero-mode averaging existence (Proposition 6.2)**:
    on any nonempty finite parameter grid `G`, if the grid average of each
    coordinate variance `v_i(g)` is at most `1 / (2 δ A)`, then
    there exists a grid point `g ∈ G` whose total variance satisfies
    `∑ i : Fin N, v_i(g) ≤ N / (2 δ A)`. -/
theorem prop_6_2_zero_mode_exists {G : Type*} [Fintype G] [Nonempty G]
    (N : ℕ) (δ A : ℝ) (v : Fin N → G → ℝ)
    (havg : ∀ i : Fin N,
      (∑ g : G, v i g) / (Fintype.card G : ℝ) ≤ 1 / (2 * δ * A)) :
    ∃ g : G, ∑ i : Fin N, v i g ≤ (N : ℝ) / (2 * δ * A) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hsum_avg : (∑ g : G, ∑ i : Fin N, v i g) / (Fintype.card G : ℝ) ≤ (N : ℝ) / (2 * δ * A) := by
    rw [Finset.sum_comm, Finset.sum_div]
    calc ∑ i : Fin N, (∑ g : G, v i g) / (Fintype.card G : ℝ)
        ≤ ∑ _i : Fin N, (1 / (2 * δ * A)) := Finset.sum_le_sum (fun i _ => havg i)
      _ = (N : ℝ) / (2 * δ * A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  by_contra hall
  push_neg at hall
  have hstrict : (N : ℝ) / (2 * δ * A) * (Fintype.card G : ℝ) <
      ∑ g : G, ∑ i : Fin N, v i g := by
    calc (N : ℝ) / (2 * δ * A) * (Fintype.card G : ℝ)
        = ∑ _g : G, ((N : ℝ) / (2 * δ * A)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ < ∑ g : G, ∑ i : Fin N, v i g :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hall g)
  have hcontra : (N : ℝ) / (2 * δ * A) < (∑ g : G, ∑ i : Fin N, v i g) / (Fintype.card G : ℝ) :=
    (lt_div_iff₀ hcard_pos).mpr hstrict
  linarith

end Section6TwoArmAndZeroMode

/-! ### Part 5: Section 7 — Column Penalty, Edwards–Sokal Second Moment, Patched Eq. (7.2) & `g_h` -/

section Section7ColumnPenaltyAndTransfer

/-- Centred spin inner product `X_a · X_b = (e_a - q⁻¹ 1) · (e_b - q⁻¹ 1)`. -/
noncomputable def centredSpinDot (q : ℕ) (a b : Fin q) : ℝ :=
  ∑ c : Fin q,
    ((if c = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹) *
    ((if c = b then (1 : ℝ) else 0) - (q : ℝ)⁻¹)

/-- Exact evaluation: `X_a · X_b = δ_{a,b} - 1/q`. -/
theorem centredSpinDot_eq {q : ℕ} (hq : 0 < q) (a b : Fin q) :
    centredSpinDot q a b = (if a = b then (1 : ℝ) else 0) - (q : ℝ)⁻¹ := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold centredSpinDot
  have hterm : ∀ c : Fin q,
      ((if c = a then (1 : ℝ) else 0) - (q : ℝ)⁻¹) *
      ((if c = b then (1 : ℝ) else 0) - (q : ℝ)⁻¹) =
      (if c = a ∧ c = b then (1 : ℝ) else 0)
        - (q : ℝ)⁻¹ * (if c = a then (1 : ℝ) else 0)
        - (q : ℝ)⁻¹ * (if c = b then (1 : ℝ) else 0)
        + ((q : ℝ)⁻¹) ^ 2 := by
    intro c
    split_ifs <;> first | tauto | ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ c : Fin q, (if c = a ∧ c = b then (1 : ℝ) else 0) =
      if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab
      simp only [and_self, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun c _ => by
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hab rfl
  rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqne]; ring

/-- **Uniform-colouring expectation of `X_a · X_b` vanishes** for independent uniform
    colours `a, b ∈ Fin q`: `∑_{a,b} (X_a · X_b) = 0`. -/
theorem centredSpinDot_indep_expectation_zero {q : ℕ} (hq : 0 < q) :
    ∑ a : Fin q, ∑ b : Fin q, centredSpinDot q a b = 0 := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp_rw [centredSpinDot_eq hq, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqne]; ring

/-- **Lemma 7.1 Edwards–Sokal conditional second-moment identity**:
    Given any cluster partition `comp : Fin k → Fin M` of a vertical segment `W`
    of length `k` into `M` clusters, averaging `|Y(W)|^2` uniformly over all
    `q^M` cluster colourings `col : Fin M → Fin q` gives
    `q^{-M} ∑_{col} |Y(W, col)|^2 = (1 - 1/q) * k^{-2} ∑_{z,z'} 1_{comp z = comp z'}`. -/
theorem es_conditional_second_moment_eq {q k M : ℕ} (hq : 0 < q) (hk : 0 < k)
    (comp : Fin k → Fin M) :
    ((q : ℝ) ^ M)⁻¹ *
      ∑ col : Fin M → Fin q,
        ∑ c : Fin q,
          ((k : ℝ)⁻¹ * ∑ z : Fin k, ((if c = col (comp z) then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) ^ 2 =
      (1 - (q : ℝ)⁻¹) * ((k : ℝ) ^ 2)⁻¹ *
        ∑ z : Fin k, ∑ z' : Fin k, (if comp z = comp z' then (1 : ℝ) else 0) := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqM_ne : (q : ℝ) ^ M ≠ 0 := pow_ne_zero M hqne
  have hexpand : ∀ col : Fin M → Fin q,
      ∑ c : Fin q,
        ((k : ℝ)⁻¹ * ∑ z : Fin k, ((if c = col (comp z) then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) ^ 2 =
      ((k : ℝ) ^ 2)⁻¹ *
        ∑ z : Fin k, ∑ z' : Fin k, centredSpinDot q (col (comp z)) (col (comp z')) := by
    intro col
    have hsq : ∀ c : Fin q,
        ((k : ℝ)⁻¹ * ∑ z : Fin k, ((if c = col (comp z) then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ *
          ∑ z : Fin k, ∑ z' : Fin k,
            (((if c = col (comp z) then (1 : ℝ) else 0) - (q : ℝ)⁻¹) *
             ((if c = col (comp z') then (1 : ℝ) else 0) - (q : ℝ)⁻¹)) := by
      intro c
      rw [mul_pow, inv_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  simp_rw [hexpand, ← Finset.mul_sum]
  have hswap :
      ∑ col : Fin M → Fin q, ∑ z : Fin k, ∑ z' : Fin k,
        centredSpinDot q (col (comp z)) (col (comp z')) =
      ∑ z : Fin k, ∑ z' : Fin k,
        ∑ col : Fin M → Fin q, centredSpinDot q (col (comp z)) (col (comp z')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
  rw [hswap]
  have hpair : ∀ i j : Fin M,
      ∑ col : Fin M → Fin q, centredSpinDot q (col i) (col j) =
        (q : ℝ) ^ M * (1 - (q : ℝ)⁻¹) * (if i = j then (1 : ℝ) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hconst : ∀ col : Fin M → Fin q, centredSpinDot q (col i) (col i) = 1 - (q : ℝ)⁻¹ := by
        intro col
        rw [centredSpinDot_eq hq, if_pos rfl]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
               Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
    · simp only [hij, ↓reduceIte, mul_zero]
      let e : (Fin M → Fin q) ≃ (Fin q × ({m : Fin M // m ≠ i} → Fin q)) :=
        { toFun := fun f => (f i, fun m => f m.1)
          invFun := fun p m => if h : m = i then p.1 else p.2 ⟨m, h⟩
          left_inv := fun f => by
            funext m
            by_cases h : m = i
            · subst h; simp
            · simp [h]
          right_inv := fun p => by
            rcases p with ⟨a, g⟩
            apply Prod.ext
            · simp
            · funext ⟨m, hm⟩
              simp [hm] }
      rw [Fintype.sum_equiv e _ (fun p => centredSpinDot q p.1 (p.2 ⟨j, fun h => hij h.symm⟩))]
      · rw [Fintype.sum_prod_type_right]
        refine Finset.sum_eq_zero fun g _ => ?_
        have hzero_b : ∀ b : Fin q, ∑ a : Fin q, centredSpinDot q a b = 0 := by
          intro b
          simp_rw [centredSpinDot_eq hq, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
                     Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hqne]; ring
        exact hzero_b (g ⟨j, fun h => hij h.symm⟩)
      · intro f
        dsimp [e]
  simp_rw [hpair]
  have hfactor :
      ∑ z : Fin k, ∑ z' : Fin k, (q : ℝ) ^ M * (1 - (q : ℝ)⁻¹) * (if comp z = comp z' then (1 : ℝ) else 0) =
      (q : ℝ) ^ M * (1 - (q : ℝ)⁻¹) *
        ∑ z : Fin k, ∑ z' : Fin k, (if comp z = comp z' then (1 : ℝ) else 0) := by
    simp_rw [← Finset.mul_sum]
  rw [hfactor]
  field_simp [hqM_ne, (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

/-- **Lemma 7.1 conditional Jensen inequality**:
    For any finite probability space `Ω` with weights `p` (`p ≥ 0`, `∑ p = 1`)
    and any real observable `F : Ω → ℝ`,
    `exp (-u * E[F]) ≤ E[exp (-u * F)]`. -/
theorem lemma_7_1_conditional_jensen {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (u : ℝ) (F : Ω → ℝ) :
    Real.exp (-u * ∑ ω : Ω, p ω * F ω) ≤ ∑ ω : Ω, p ω * Real.exp (-u * F ω) := by
  have hlin : -u * ∑ ω : Ω, p ω * F ω = ∑ ω : Ω, p ω * (-u * F ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hlin]
  simpa [smul_eq_mul] using
    convexOn_exp.map_sum_le
      (t := Finset.univ)
      (w := p)
      (p := fun ω => -u * F ω)
      (fun ω _ => hp_nonneg ω)
      hp_sum
      (fun _ _ => Set.mem_univ _)

/-- **Patched Eq. (7.2) scale separation 1**:
    with `k(m) = ⌈(log m)^{3/2}⌉`, `u(m) = k(m)^{-1/4}`, `h(m) = (log m)^{-1/2}`,
    for large `m`, `h(m) / u(m) ≤ 2 * (log m)^{-1/8}` and `h(m) / u(m) → 0`. -/
theorem eq_7_2_h_div_u_tendsto_zero :
    Tendsto (fun m : ℕ =>
      (Real.log m) ^ (-(1 : ℝ) / 2) / (((Nat.ceil ((Real.log m) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun m : ℕ => (2 : ℝ) * (Real.log m) ^ (-(1 : ℝ) / 8)) atTop (nhds 0) := by
    simpa [neg_div] using tendsto_log_neg_rpow_zero 2 (1 / 8) (by norm_num)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with m hm
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hk_pos : (0 : ℝ) < (Nat.ceil ((Real.log m) ^ ((3 : ℝ) / 2)) : ℕ) := by
      have : 0 < (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog_pos _
      exact_mod_cast Nat.ceil_pos.mpr this
    exact div_nonneg (Real.rpow_nonneg hlog_pos.le _) (Real.rpow_nonneg hk_pos.le _)
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with m hm
    have hge_exp : Real.exp 1 ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (Real.exp 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ m)
      linarith [Nat.le_ceil (Real.exp 1)]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hge_exp
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hx_ge1 : 1 ≤ (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hlog_ge1 (by norm_num)
    have hceil_le : ((Nat.ceil ((Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ) ≤
        2 * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2))
      linarith
    have hk_pos : (0 : ℝ) < (Nat.ceil ((Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) : ℕ) := by
      exact_mod_cast Nat.ceil_pos.mpr (by linarith : 0 < (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2))
    rw [div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
    have hneg_simp : -(-(1 : ℝ) / 4) = (1 : ℝ) / 4 := by ring
    rw [hneg_simp]
    have hpow_le : (((Nat.ceil ((Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (2 * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hk_pos.le hceil_le (by norm_num)
    have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hmul_pow : (2 * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 4) =
        (2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 8) := by
      rw [Real.mul_rpow (by norm_num) (by linarith), ← Real.rpow_mul hlog_pos.le]
      norm_num
    have hcomb : (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 8) =
        (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_add hlog_pos]
      norm_num
    calc (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 2) *
          (((Nat.ceil ((Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)
        ≤ (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 2) *
          ((2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 8)) := by
            rw [← hmul_pow]
            exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hlog_pos.le _)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * ((Real.log (m : ℝ)) ^ (-(1 : ℝ) / 2) * (Real.log (m : ℝ)) ^ ((3 : ℝ) / 8)) := by
            ring
      _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 8) := by rw [hcomb]
      _ ≤ 2 * (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hlog_pos.le _)

/-- **Patched Eq. (7.2) scale separation 2**:
    `log(3 m³) / k(m) → 0` as `m → ∞` (at rate `O((log m)^{-1/2})`). -/
theorem eq_7_2_logL_div_k_tendsto_zero :
    Tendsto (fun m : ℕ =>
      Real.log (3 * (m : ℝ) ^ 3) / ((Nat.ceil ((Real.log m) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun m : ℕ => (5 : ℝ) * (Real.log m) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) := by
    simpa [neg_div] using tendsto_log_neg_rpow_zero 5 (1 / 2) (by norm_num)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h3m_ge1 : 1 ≤ 3 * (m : ℝ) ^ 3 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ m) 2]
    exact div_nonneg (Real.log_nonneg h3m_ge1) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop (max 3 (Nat.ceil (Real.exp 1) + 1))] with m hm
    have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
    have hge_exp : Real.exp 1 ≤ (m : ℝ) := by
      have h1 : (Nat.ceil (Real.exp 1) : ℝ) ≤ (m : ℝ) := by
        have := le_trans (le_max_right 3 (Nat.ceil (Real.exp 1) + 1)) hm
        exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ m)
      linarith [Nat.le_ceil (Real.exp 1)]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) hge_exp
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hnum : Real.log (3 * (m : ℝ) ^ 3) ≤ 5 * Real.log (m : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 3 hm_pos.ne'), Real.log_pow]
      have hlog3 : Real.log 3 ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hm3)
      push_cast
      linarith
    have hden_ge : (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2) ≤
        ((Nat.ceil ((Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ) :=
      Nat.le_ceil _
    have hden_pos : 0 < (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog_pos _
    calc Real.log (3 * (m : ℝ) ^ 3) / ((Nat.ceil ((Real.log (m : ℝ)) ^ ((3 : ℝ) / 2)) : ℕ) : ℝ)
        ≤ (5 * Real.log (m : ℝ)) / (Real.log (m : ℝ)) ^ ((3 : ℝ) / 2) :=
          div_le_div₀ (by linarith) hnum hden_pos hden_ge
      _ = 5 * (Real.log (m : ℝ)) ^ (-(1 : ℝ) / 2) := by
          rw [mul_div_assoc]
          congr 1
          rw [div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le]
          have h1 : Real.log (m : ℝ) * (Real.log (m : ℝ)) ^ (-((3 : ℝ) / 2)) =
              (Real.log (m : ℝ)) ^ ((1 : ℝ) + -((3 : ℝ) / 2)) := by
            rw [Real.rpow_add hlog_pos, Real.rpow_one]
          rw [h1]
          norm_num

/-- **Proposition 7.3 lower-slope perturbation error**:
    `m^{-2} * log m → 0` as `m → ∞` (ensuring `O(m^{-2} log m) = o(1)` after dividing by `h²`). -/
theorem prop_7_3_m_inv_sq_log_tendsto_zero :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹ * Real.log m) atTop (nhds 0) := by
  have hupper : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.log_nonneg (by exact_mod_cast hm))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos hm_pos
      linarith
    calc ((m : ℝ) ^ 2)⁻¹ * Real.log (m : ℝ)
        ≤ ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (sq_nonneg _))
      _ = ((m : ℝ))⁻¹ := by field_simp [hm_pos.ne']

/-- **Proposition 7.3 window-distributed reward function**:
    `g_h(x) = ((q - 1) + exp(h * x)) / q`. -/
noncomputable def rewardWindowFn (q : ℕ) (h x : ℝ) : ℝ :=
  (((q : ℝ) - 1) + Real.exp (h * x)) / (q : ℝ)

/-- **Proposition 7.3 supermultiplicativity of `g_h`** (line 438 of the paper):
    for any integer `q ≥ 1`, `h ≥ 0`, and all real `x, y ≥ 0`,
    `g_h(x + y) ≥ g_h(x) * g_h(y)`.
    Exact algebraic identity: `q² (g_h(x+y) - g_h(x) g_h(y)) = (q - 1)(e^{hx} - 1)(e^{hy} - 1) ≥ 0`. -/
theorem prop_7_3_gh_supermultiplicative {q : ℕ} (hq : 1 ≤ q) {h x y : ℝ}
    (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rewardWindowFn q h x * rewardWindowFn q h y ≤ rewardWindowFn q h (x + y) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hex : 0 ≤ Real.exp (h * x) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hh hx)]
  have hey : 0 ≤ Real.exp (h * y) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hh hy)]
  have hdiff :
      rewardWindowFn q h (x + y) - rewardWindowFn q h x * rewardWindowFn q h y =
        ((q : ℝ) - 1) * (Real.exp (h * x) - 1) * (Real.exp (h * y) - 1) / (q : ℝ) ^ 2 := by
    unfold rewardWindowFn
    rw [mul_add, Real.exp_add]
    field_simp [hqpos.ne']
    ring
  have hnonneg : 0 ≤ ((q : ℝ) - 1) * (Real.exp (h * x) - 1) * (Real.exp (h * y) - 1) / (q : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hq1 hex) hey) (sq_nonneg _)
  linarith

end Section7ColumnPenaltyAndTransfer

end SlabPercolation
