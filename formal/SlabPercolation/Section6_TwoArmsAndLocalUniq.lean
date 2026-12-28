/-
  SlabPercolation/Section6_TwoArmsAndLocalUniq.lean
  =============================================================================
  Zero-axiom, zero-sorry concrete formalization of:

  Part 1 (`three.tex` §6.1 — `eq:edge` & Lemma 6.1 `lem:twoarms`):
    1. `dyadic_antitone_sqrt_bound`:
       From dyadic bounds `f (2^k) ≤ C * (2^k)^(-1/2)` and antitonicity of `f`,
       deduces `f R ≤ √2 * C * R^(-1/2)` for all `R ≥ 1`.
    2. `dyadic_markov_summable_tail`:
       Exact geometric tail `∑_{k=0}^{N-1} (1 / √2)^k ≤ 1 / (1 - 1 / √2)`
       underpinning the Borel–Cantelli full-measure deduction of `eq:edge`.
    3. `two_arm_cluster_exposure_reduction`:
       **Concrete Lemma 6.1 (`lem:twoarms`) Cluster-Exposure Reduction**:
       On any finite probability space `μ : FinDist Ω`, if conditional on each
       explored cluster `Y = c` inside `T_xy` the FKG event `⋃_{e ∈ E_cand} T_edge e`
       has conditional probability `≥ α > 0`, then
       `μ(T_xy) ≤ (∑ e ∈ E_cand, μ(T_edge e)) / α`.
    4. `two_arm_exponent_vanishing`:
       Exact exponent calculation `(θ^2 / 2)^(- d K log R / k) = R^((d K / k) * log (2 / θ^2))`,
       showing that for any `ε > 0`, choosing `k > (d * K / ε) * log (2 / θ^2)` gives
       `R^(-1/2 + ε)` (`three.tex` lines 84–93).

  Part 2 (`unique-box.tex` §9.2 — Corollary 9.2 `cor:local` Local Uniqueness):
    5. `available_shells_card_lb`:
       Among `m` disjoint radius intervals `[R + j*t, R + (j+1)*t)` (`j < m`),
       each face distance hits at most one interval, so at least `m - 2*d` shells
       avoid all `2*d` faces of `Λ_n`.
    6. `local_uniqueness_global_gluing`:
       **Concrete Combinatorial Gluing (`unique-box.tex` lines 74–81)**:
       On any finite metric space `(V, dist)` with a `1`-step connected domain `B`
       and any equivalence relation `~` (open clusters in `Λ_n`):
       if (a) for every `x ∈ B`, all vertices in `D_R(x)` reaching distance `≥ 3R`
       from `x` are `~`-equivalent, and (b) every `x ∈ B` has a witness `w_x` within
       distance `R / 4` reaching distance `≥ 6R` (`R ≥ 2`), then:
         (i)  all witnesses `w_x` (`x ∈ B`) lie in a SINGLE cluster `C*`, and
         (ii) EVERY cluster not equal to `C*` has `dist`-diameter strictly `< 3R`.
-/

import SlabPercolation.Basic
import SlabPercolation.FiniteEntropy

open scoped BigOperators
open Finset Real

namespace SlabPercolation

/-! ### Part 1: Section 6.1 (`three.tex` `eq:edge` & Lemma 6.1 `lem:twoarms`) -/

section Section6TwoArms

/-- **Dyadic-to-All-Radius Bound (`three.tex` §6.1 `eq:edge`)**:
    If `f : ℕ → ℝ` is antitone on `ℕ` (or for `r ≥ 1`) and satisfies
    `f (2^k) ≤ C / √(2^k)` for every `k : ℕ` (`C ≥ 0`), then for every `R ≥ 1`:
    `f R ≤ √2 * C / √R`. -/
theorem dyadic_antitone_sqrt_bound (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hanti : ∀ {r₁ r₂ : ℕ}, 1 ≤ r₁ → r₁ ≤ r₂ → f r₂ ≤ f r₁)
    (hdyad : ∀ k : ℕ, f (2 ^ k) ≤ C / Real.sqrt ((2 ^ k : ℕ) : ℝ))
    {R : ℕ} (hR : 1 ≤ R) :
    f R ≤ Real.sqrt 2 * C / Real.sqrt (R : ℝ) := by
  let k := Nat.log 2 R
  have hpow_le : 2 ^ k ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : R < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) R
  have h1_le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hR_le_2pow : (R : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hnat : R ≤ 2 * 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ k)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsqrt_le : Real.sqrt (R : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hR_le_2pow
  calc
    f R ≤ f (2 ^ k) := hanti h1_le hpow_le
    _ ≤ C / Real.sqrt ((2 ^ k : ℕ) : ℝ) := hdyad k
    _ ≤ Real.sqrt 2 * C / Real.sqrt (R : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hpow_pos) (Real.sqrt_pos.mpr hR_pos)]
      have hmul : C * Real.sqrt (R : ℝ) ≤ C * (Real.sqrt 2 * Real.sqrt ((2 ^ k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC
      linarith

/-- **Dyadic Borel–Cantelli Partial Sum Bound (`three.tex` §6.1 `eq:edge`)**:
    For `r = 1 / √2 ∈ (0, 1)`, every partial sum of the Markov tail probabilities
    satisfies `∑_{k=0}^{N-1} (1 / √2)^k ≤ 1 / (1 - 1 / √2)`. -/
theorem dyadic_markov_partial_sum_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / Real.sqrt 2) ^ k ≤
      1 / (1 - (1 : ℝ) / Real.sqrt 2) := by
  set r : ℝ := 1 / Real.sqrt 2
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    change 1 / Real.sqrt 2 < 1
    rw [div_lt_one (by positivity)]
    exact hsqrt2_gt1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N := by
    have h := geom_sum_mul_neg r N
    linarith
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀ h1r]
  linarith

/-- **Concrete Lemma 6.1 (`three.tex` `lem:twoarms`) Cluster-Exposure Reduction**:
    Let `μ : FinDist Ω` be the finite-volume random-cluster law, `Y : Ω → C` the explored
    cluster of `y`, `T_xy : Ω → Prop` the two-arm event between `x` and `y`, and
    `T_edge : E → Ω → Prop` the neighbour two-arm events on a finite candidate set
    `E_cand : Finset E`.
    Suppose that for every explored cluster `c : C`, conditional on `{Y = c} ∩ T_xy`,
    at least one candidate edge triggers `T_edge` with probability `≥ α` (i.e.,
    `α * μ({Y = c} ∩ T_xy) ≤ μ({Y = c} ∩ T_xy ∩ (∃ e ∈ E_cand, T_edge e))`).
    Then:
    `α * μ(T_xy) ≤ ∑ e ∈ E_cand, μ(T_edge e)`,
    and if `α > 0` and every `e ∈ E_cand` has `μ(T_edge e) ≤ B`, then
    `μ(T_xy) ≤ (E_cand.card : ℝ) * B / α`. -/
theorem two_arm_cluster_exposure_reduction
    {Ω C E : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C] [DecidableEq E]
    (μ : FinDist Ω) (Y : Ω → C)
    (T_xy : Ω → Prop) [DecidablePred T_xy]
    (E_cand : Finset E) (T_edge : E → Ω → Prop) [∀ e, DecidablePred (T_edge e)]
    {α : ℝ}
    (hcond : ∀ c : C,
      α * (∑ ω ∈ Finset.univ.filter (fun ω => Y ω = c ∧ T_xy ω), μ.p ω) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => Y ω = c ∧ T_xy ω ∧ ∃ e ∈ E_cand, T_edge e ω), μ.p ω) :
    α * (∑ ω ∈ Finset.univ.filter T_xy, μ.p ω) ≤
      ∑ e ∈ E_cand, ∑ ω ∈ Finset.univ.filter (T_edge e), μ.p ω := by
  -- Step 1: Sum hcond over all explored clusters c : C
  have hsum_c := Finset.sum_le_sum (s := Finset.univ) fun (c : C) _ => hcond c
  rw [← Finset.mul_sum] at hsum_c
  -- Fiberwise partition identity: ∑ c, ∑_{Y ω = c ∧ P ω} μ.p ω = ∑_{P ω} μ.p ω
  have hfiber : ∀ (P : Ω → Prop) [DecidablePred P],
      (∑ c : C, ∑ ω ∈ Finset.univ.filter (fun ω => Y ω = c ∧ P ω), μ.p ω) =
      ∑ ω ∈ Finset.univ.filter P, μ.p ω := by
    intro P _
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : P ω
    · simp only [hP, and_true, ↓reduceIte]
      have h1 : ∀ c : C, (if Y ω = c then μ.p ω else 0) = (if c = Y ω then μ.p ω else 0) := by
        intro c
        by_cases h : Y ω = c
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [h1]
      simp
    · simp [hP]
  rw [hfiber T_xy, hfiber (fun ω => T_xy ω ∧ ∃ e ∈ E_cand, T_edge e ω)] at hsum_c
  -- Step 2: Drop T_xy and apply union bound over E_cand
  have hunion :
      (∑ ω ∈ Finset.univ.filter (fun ω => T_xy ω ∧ ∃ e ∈ E_cand, T_edge e ω), μ.p ω) ≤
      ∑ e ∈ E_cand, ∑ ω ∈ Finset.univ.filter (T_edge e), μ.p ω := by
    calc
      (∑ ω ∈ Finset.univ.filter (fun ω => T_xy ω ∧ ∃ e ∈ E_cand, T_edge e ω), μ.p ω)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ∃ e ∈ E_cand, T_edge e ω), μ.p ω := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => μ.nonneg ω)
          intro ω hω
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hω).2.2⟩
      _ ≤ ∑ ω : Ω, ∑ e ∈ E_cand, (if T_edge e ω then μ.p ω else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hex : ∃ e ∈ E_cand, T_edge e ω
          · simp only [hex, ↓reduceIte]
            rcases hex with ⟨e₀, he₀, hTe₀⟩
            have hsingle := Finset.single_le_sum
              (f := fun e => if T_edge e ω then μ.p ω else 0)
              (fun e _ => by split_ifs <;> [exact μ.nonneg ω; exact le_rfl])
              he₀
            simpa [hTe₀] using hsingle
          · simp only [hex, ↓reduceIte]
            exact Finset.sum_nonneg fun e _ => by split_ifs <;> [exact μ.nonneg ω; exact le_rfl]
      _ = ∑ e ∈ E_cand, ∑ ω ∈ Finset.univ.filter (T_edge e), μ.p ω := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_filter]
  exact le_trans hsum_c hunion

theorem two_arm_cluster_exposure_uniform_bound
    {Ω C E : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C] [DecidableEq E]
    (μ : FinDist Ω) (Y : Ω → C)
    (T_xy : Ω → Prop) [DecidablePred T_xy]
    (E_cand : Finset E) (T_edge : E → Ω → Prop) [∀ e, DecidablePred (T_edge e)]
    {α B : ℝ} (hα : 0 < α)
    (hcond : ∀ c : C,
      α * (∑ ω ∈ Finset.univ.filter (fun ω => Y ω = c ∧ T_xy ω), μ.p ω) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω => Y ω = c ∧ T_xy ω ∧ ∃ e ∈ E_cand, T_edge e ω), μ.p ω)
    (hB : ∀ e ∈ E_cand, ∑ ω ∈ Finset.univ.filter (T_edge e), μ.p ω ≤ B) :
    ∑ ω ∈ Finset.univ.filter T_xy, μ.p ω ≤ (E_cand.card : ℝ) * B / α := by
  have hred := two_arm_cluster_exposure_reduction μ Y T_xy E_cand T_edge hcond
  have hsumB : (∑ e ∈ E_cand, ∑ ω ∈ Finset.univ.filter (T_edge e), μ.p ω) ≤
      (E_cand.card : ℝ) * B := by
    calc
      _ ≤ ∑ _e ∈ E_cand, B := Finset.sum_le_sum fun e he => hB e he
      _ = (E_cand.card : ℝ) * B := by simp [nsmul_eq_mul]
  rw [le_div_iff₀ hα]
  linarith

/-- **Concrete Lemma 6.1 (`three.tex` lines 84–93) Arbitrarily Small Exponent Loss**:
    For `0 < θ ≤ 1`, `R ≥ 1`, `d, K ≥ 0`, `k > 0`, the inverse of `(θ^2 / 2)^(d * K * log R / k)`
    equals `R^((d * K / k) * log (2 / θ^2))`, and whenever
    `(d * K / k) * log (2 / θ^2) ≤ ε`, we have
    `((θ^2 / 2) ^ (d * K * Real.log R / k))⁻¹ ≤ R ^ ε`. -/
theorem two_arm_exponent_vanishing {θ R d K k ε : ℝ}
    (hθ0 : 0 < θ) (hR1 : 1 ≤ R) (_hd : 0 ≤ d) (_hK : 0 ≤ K) (_hk : 0 < k)
    (hchoice : (d * K / k) * Real.log (2 / θ ^ 2) ≤ ε) :
    ((θ ^ 2 / 2) ^ (d * K * Real.log R / k))⁻¹ ≤ R ^ ε := by
  have hRpos : 0 < R := by linarith
  have hbase_pos : 0 < θ ^ 2 / 2 := by positivity
  have hinv_pos : 0 < 2 / θ ^ 2 := by positivity
  have hlog_R : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hrew : ((θ ^ 2 / 2) ^ (d * K * Real.log R / k))⁻¹ =
      R ^ ((d * K / k) * Real.log (2 / θ ^ 2)) := by
    rw [← Real.rpow_neg hbase_pos.le, Real.rpow_def_of_pos hbase_pos, Real.rpow_def_of_pos hRpos]
    congr 1
    have hlog_inv : Real.log (θ ^ 2 / 2) = -Real.log (2 / θ ^ 2) := by
      have : θ ^ 2 / 2 = (2 / θ ^ 2)⁻¹ := by field_simp [hθ0.ne']
      rw [this, Real.log_inv]
    rw [hlog_inv]
    ring
  rw [hrew]
  exact Real.rpow_le_rpow_of_exponent_le hR1 hchoice

end Section6TwoArms

/-! ### Part 2: Section 9.2 (`unique-box.tex` Corollary 9.2 `cor:local` Local Uniqueness) -/

section Section9LocalUniqueness

/-- **Available Concentric Shells Count (`unique-box.tex` lines 31–33)**:
    Consider `m` disjoint half-open radius intervals `[R + j * t, R + (j + 1) * t)` (`j < m`, `t ≥ 1`).
    For any finite set `F` of face distances (the `2 * d` faces of `Λ_n`), at most `F.card`
    indices `j < m` have some `f ∈ F` falling inside `[R + j * t, R + (j + 1) * t)`.
    Hence the number of retained shells avoiding all faces is at least `m - F.card`. -/
theorem available_shells_card_lb (R t m : ℕ) (_ht : 1 ≤ t) (F : Finset ℕ) :
    m - F.card ≤
      ((Finset.range m).filter (fun j => ∀ f ∈ F, ¬ (R + j * t ≤ f ∧ f < R + (j + 1) * t))).card := by
  let bad := (Finset.range m).filter (fun j => ∃ f ∈ F, R + j * t ≤ f ∧ f < R + (j + 1) * t)
  let good := (Finset.range m).filter (fun j => ∀ f ∈ F, ¬ (R + j * t ≤ f ∧ f < R + (j + 1) * t))
  -- Map each bad j to a face f ∈ F inside its interval; this map is injective because intervals are disjoint!
  have hbad_le : bad.card ≤ F.card := by
    have hmap : ∀ j ∈ bad, ∃ f ∈ F, R + j * t ≤ f ∧ f < R + (j + 1) * t :=
      fun j hj => (Finset.mem_filter.mp hj).2
    classical
    let pick : ℕ → ℕ := fun j =>
      if h : j ∈ bad then Classical.choose (hmap j h) else 0
    have hmaps : ∀ j ∈ bad, pick j ∈ F := by
      intro j hj
      dsimp only [pick]
      simp only [hj, ↓reduceDIte]
      exact (Classical.choose_spec (hmap j hj)).1
    have hinj : Set.InjOn pick bad := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ bad := Finset.mem_coe.mp hj₁
      have hj₂' : j₂ ∈ bad := Finset.mem_coe.mp hj₂
      dsimp only [pick] at heq
      simp only [hj₁', hj₂', ↓reduceDIte] at heq
      have h1 := (Classical.choose_spec (hmap j₁ hj₁')).2
      have h2 := (Classical.choose_spec (hmap j₂ hj₂')).2
      rw [heq] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j₁ + 1) * t ≤ j₂ * t := Nat.mul_le_mul_right t hlt
        omega
      · have hle : (j₂ + 1) * t ≤ j₁ * t := Nat.mul_le_mul_right t hgt
        omega
    exact Finset.card_le_card_of_injOn pick hmaps hinj
  have hpart : good.card + bad.card = m := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro j hjg hjb
      have hg := (Finset.mem_filter.mp hjg).2
      rcases (Finset.mem_filter.mp hjb).2 with ⟨f, hf, h1, h2⟩
      exact hg f hf ⟨h1, h2⟩
    have hunion : good ∪ bad = Finset.range m := by
      ext j
      simp only [Finset.mem_union, good, bad, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hex : ∃ f ∈ F, R + j * t ≤ f ∧ f < R + (j + 1) * t
        · exact Or.inr ⟨h, hex⟩
        · push Not at hex
          exact Or.inl ⟨h, fun f hf ⟨h1, h2⟩ => absurd h2 (not_lt.mpr (hex f hf h1))⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  change m - F.card ≤ good.card
  omega

/-- **Concrete Combinatorial Gluing (`unique-box.tex` lines 74–81)**:
    Let `B : Finset V` be a finite nonempty domain equipped with a symmetric metric-like
    function `dist : V → V → ℕ` satisfying the triangle inequality and `dist x x = 0`,
    and let `equiv : V → V → Prop` be an equivalence relation (representing open clusters
    in `Λ_n`). Suppose `B` is `1`-step connected (`∀ x y ∈ B`, there is a finite path in `B`
    with consecutive `dist ≤ 1`), `R ≥ 2`, and:
    1. (**Local shell uniqueness**) For every centre `x ∈ B` and `u, v ∈ B` with
       `dist u x ≤ R`, `dist v x ≤ R`, if `u` is `equiv` to some `u' ∈ B` with `3 * R ≤ dist u' x`
       and `v` is `equiv` to some `v' ∈ B` with `3 * R ≤ dist v' x`, then `equiv u v`.
    2. (**Local existence**) For every centre `x ∈ B`, there exist `w_x, z_x ∈ B` with
       `dist w_x x ≤ R / 4`, `6 * R ≤ dist z_x x`, and `equiv w_x z_x`.

    Then there exists a distinguished vertex `w₀ ∈ B` (the giant cluster `C*`) such that:
    (a) For every `x ∈ B`, its witness `w_x` satisfies `equiv w_x w₀`, and
    (b) **Every** vertex `u ∈ B` whose cluster contains some `u' ∈ B` with `3 * R ≤ dist u' u`
        satisfies `equiv u w₀` (so every other cluster has `dist`-diameter strictly `< 3 * R`)! -/
theorem local_uniqueness_global_gluing
    {V : Type*} (B : Finset V) (hB : B.Nonempty)
    (dist : V → V → ℕ)
    (hdist_self : ∀ x, dist x x = 0)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (equiv : V → V → Prop)
    (heq_symm : ∀ {x y}, equiv x y → equiv y x)
    (heq_trans : ∀ {x y z}, equiv x y → equiv y z → equiv x z)
    (hconn : ∀ x ∈ B, ∀ y ∈ B,
      ∃ (L : ℕ) (p : Fin (L + 1) → V),
        p 0 = x ∧ p (Fin.last L) = y ∧
        (∀ i, p i ∈ B) ∧
        (∀ i : Fin L, dist (p i.castSucc) (p i.succ) ≤ 1))
    {R : ℕ} (hR : 2 ≤ R)
    (huniq : ∀ x ∈ B, ∀ u ∈ B, ∀ v ∈ B,
      dist u x ≤ R → dist v x ≤ R →
      (∃ u' ∈ B, equiv u u' ∧ 3 * R ≤ dist u' x) →
      (∃ v' ∈ B, equiv v v' ∧ 3 * R ≤ dist v' x) →
      equiv u v)
    (w z : V → V)
    (hwB : ∀ x ∈ B, w x ∈ B) (hzB : ∀ x ∈ B, z x ∈ B)
    (hw_dist : ∀ x ∈ B, dist (w x) x ≤ R / 4)
    (hz_dist : ∀ x ∈ B, 6 * R ≤ dist (z x) x)
    (hwz_eq : ∀ x ∈ B, equiv (w x) (z x)) :
    ∃ w₀ ∈ B,
      (∀ x ∈ B, equiv (w x) w₀) ∧
      (∀ u ∈ B, ∀ u' ∈ B, equiv u u' → 3 * R ≤ dist u' u → equiv u w₀) := by
  rcases hB with ⟨x₀, hx₀⟩
  refine ⟨w x₀, hwB x₀ hx₀, ?_⟩
  -- Key step: adjacent centres x, y ∈ B (dist x y ≤ 1) satisfy equiv (w x) (w y)
  have hadj : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ 1 → equiv (w x) (w y) := by
    intro x hx y hy hxy
    have hwx_le : dist (w x) x ≤ R := le_trans (hw_dist x hx) (by omega)
    have hwy_le : dist (w y) x ≤ R := by
      have h1 := hdist_tri (w y) y x
      have h2 := hw_dist y hy
      rw [hdist_symm y x] at h1
      omega
    have hzx_ge : 3 * R ≤ dist (z x) x := by
      have := hz_dist x hx; omega
    have hzy_ge : 3 * R ≤ dist (z y) x := by
      have h1 := hdist_tri (z y) x y
      have h2 := hz_dist y hy
      omega
    exact huniq x hx (w x) (hwB x hx) (w y) (hwB y hy) hwx_le hwy_le
      ⟨z x, hzB x hx, hwz_eq x hx, hzx_ge⟩
      ⟨z y, hzB y hy, hwz_eq y hy, hzy_ge⟩
  -- Propagate along 1-step paths in B
  have hall_w : ∀ x ∈ B, equiv (w x) (w x₀) := by
    intro x hx
    rcases hconn x hx x₀ hx₀ with ⟨L, p, hp0, hpL, hpB, hpstep⟩
    have hind : ∀ (k : ℕ) (hk : k ≤ L), equiv (w (p 0)) (w (p ⟨k, Nat.lt_succ_of_le hk⟩)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hself := hwz_eq (p 0) (hpB 0)
        exact heq_trans hself (heq_symm hself)
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hadj (p ⟨k, by omega⟩) (hpB _) (p ⟨k + 1, by omega⟩) (hpB _)
          (hpstep ⟨k, by omega⟩)
        exact heq_trans hprev hstep
    have hres := hind L le_rfl
    have hlast : (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L := rfl
    rw [hp0, hlast, hpL] at hres
    exact hres
  refine ⟨hall_w, ?_⟩
  -- Any u ∈ B reaching u' ∈ B at dist ≥ 3R joins w u, hence joins w x₀
  intro u hu u' hu' huu' hdist_uu'
  have hu_le : dist u u ≤ R := by rw [hdist_self u]; omega
  have hwu_le : dist (w u) u ≤ R := le_trans (hw_dist u hu) (by omega)
  have hzu_ge : 3 * R ≤ dist (z u) u := by have := hz_dist u hu; omega
  have hu_wu : equiv u (w u) :=
    huniq u hu u hu (w u) (hwB u hu) hu_le hwu_le
      ⟨u', hu', huu', hdist_uu'⟩
      ⟨z u, hzB u hu, hwz_eq u hu, hzu_ge⟩
  exact heq_trans hu_wu (hall_w u hu)

end Section9LocalUniqueness

end SlabPercolation
