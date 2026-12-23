-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.AllWaveforms
public import DynamicCatalysis.Proofs.Core.Words

/-! # Section 5: the catalytic cycle as a Markov chain on three states

For piecewise constant rates the solutions are flows of generators on the states vacancy, `A*`, `B*`. So
a periodic solution exists and is unique. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ}

/-! ## Solutions in integral form are flows -/

lemma flow_of_integral {A : Matrix (Fin n) (Fin n) ℝ} {P : ℝ → Vec n} {α β : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn P (Icc α β))
    (h : ∀ τ ∈ Icc α β, ∀ i, P τ i = P α i + ∫ σ in α..τ, (A *ᵥ P σ) i) :
    ∀ τ ∈ Icc α β, P τ = flow A (τ - α) (P α) := by
  let F : ℝ → Vec n := IccExtend hαβ ((Icc α β).restrict P)
  have hF : Continuous F := (continuousOn_iff_continuous_restrict.1 hc).Icc_extend'
  have hFP : ∀ σ ∈ Icc α β, F σ = P σ := fun σ hσ => IccExtend_of_mem hαβ _ hσ
  let G : ℝ → Vec n := fun τ i => P α i + ∫ σ in α..τ, (A *ᵥ F σ) i
  have hAF : ∀ i, Continuous fun σ => (A *ᵥ F σ) i := fun i =>
    (continuous_apply i).comp (continuous_const.matrix_mulVec hF)
  have hGd : ∀ τ, HasDerivAt G (A *ᵥ F τ) τ := fun τ => hasDerivAt_pi.2 fun i =>
    (((hAF i).integral_hasStrictDerivAt α τ).hasDerivAt).const_add _
  have hGP : ∀ τ ∈ Icc α β, G τ = P τ := by
    intro τ hτ
    ext i
    rw [h τ hτ i]
    change P α i + ∫ σ in α..τ, (A *ᵥ F σ) i = _
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le hτ.1] at hσ
    simp only [hFP σ ⟨hσ.1, hσ.2.trans hτ.2⟩]
  have hflow : ∀ τ, HasDerivAt (fun τ => flow A (τ - α) (P α)) (A *ᵥ flow A (τ - α) (P α)) τ := fun τ => by
    have h1 := (hasDerivAt_flow A (P α) (τ - α)).scomp τ ((hasDerivAt_id τ).sub_const α)
    rw [one_smul] at h1; exact h1
  have hL : LipschitzWith ‖(Matrix.mulVecLin A).toContinuousLinearMap‖₊ fun x : Vec n => A *ᵥ x :=
    (Matrix.mulVecLin A).toContinuousLinearMap.lipschitz
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => A *ᵥ x) (s := fun _ => univ)
    (K := ‖(Matrix.mulVecLin A).toContinuousLinearMap‖₊) (f := G) (g := fun τ => flow A (τ - α) (P α))
    (a := α) (b := β) (fun _ _ => hL.lipschitzOnWith)
    (fun τ _ => (hGd τ).continuousAt.continuousWithinAt)
    (fun τ hτ => by
      have h1 := (hGd τ).hasDerivWithinAt (s := Ici τ)
      rw [hFP τ (Ico_subset_Icc_self hτ), ← hGP τ (Ico_subset_Icc_self hτ)] at h1; exact h1)
    (fun _ _ => mem_univ _)
    (fun τ _ => (hflow τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hflow τ).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simp only [sub_self, flow_zero]; exact hGP α (left_mem_Icc.2 hαβ))
  intro τ hτ
  rw [← hGP τ hτ]; exact huniq hτ

/-! ## The cycle -/

/-- The coverages as a probability vector. -/
def coverageVec (x y : ℝ) : Vec 3 := ![1 - x - y, x, y]

lemma isGenerator_cycle {b : ℝ} (hb : 0 ≤ b) {r : Rates} (hr : ∀ i, 0 ≤ r i) : IsGenerator (cycleGen b r) := by
  have h0 : 0 ≤ r.d := hr 0
  have h1 : 0 ≤ r.e := hr 1
  have h2 : 0 ≤ r.f := hr 2
  have h3 : 0 ≤ r.g := hr 3
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cycleGen]
  · intro i
    fin_cases i <;> simp [cycleGen, Fin.sum_univ_three] <;> ring

lemma isIrreducible_cycle {b : ℝ} {r : Rates} (hr : ∀ i, 0 < r i) : IsIrreducible (cycleGen b r) := by
  have h1 : 0 < r.e := hr 1
  have h2 : 0 < r.f := hr 2
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → Fin 3 → Prop, R = fun a c => a ≠ c ∧ 0 < cycleGen b r c a := ⟨_, rfl⟩
  have e01 : R 0 1 := by rw [hR]; exact ⟨by decide, by simp [cycleGen]⟩
  have e12 : R 1 2 := by rw [hR]; exact ⟨by decide, by simpa [cycleGen] using h2⟩
  have e20 : R 2 0 := by rw [hR]; exact ⟨by decide, by simpa [cycleGen] using h1⟩
  intro i j
  rw [← hR]
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single e01
  · exact (Relation.ReflTransGen.single e01).tail e12
  · exact (Relation.ReflTransGen.single e12).tail e20
  · exact .refl
  · exact .single e12
  · exact .single e20
  · exact (Relation.ReflTransGen.single e20).tail e01
  · exact .refl

lemma cycle_mulVec (b : ℝ) (r : Rates) (p : Vec 3) : cycleGen b r *ᵥ p =
    ![-((1 + b) * p 0) + r.d * p 1 + r.e * p 2, p 0 - (r.d + r.f) * p 1 + r.g * p 2,
      b * p 0 + r.f * p 1 - (r.e + r.g) * p 2] := by
  ext i
  fin_cases i <;> simp [cycleGen, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma coverageVec_prob {x y : ℝ} (h : IsCoverage x y) : IsProb (coverageVec x y) := by
  refine ⟨fun i => ?_, by simp [coverageVec, Fin.sum_univ_three]; ring⟩
  fin_cases i
  · exact h.bounds.2.2.1
  · exact h.1
  · exact h.2.1

lemma coverageVec_eq {p : Vec 3} (hp : ∑ i, p i = 1) : coverageVec (p 1) (p 2) = p := by
  rw [Fin.sum_univ_three] at hp
  ext i
  fin_cases i
  · change 1 - p 1 - p 2 = p 0; linarith
  · rfl
  · rfl

lemma isCoverage_of_prob {p : Vec 3} (hp : IsProb p) : IsCoverage (p 1) (p 2) := by
  have h := hp.2
  rw [Fin.sum_univ_three] at h
  exact ⟨hp.1 1, hp.1 2, by linarith [hp.1 0]⟩

lemma velocityX_eq (b : ℝ) (r : Rates) {p : Vec 3} (hp : ∑ i, p i = 1) :
    velocityX 1 r (p 1) (p 2) = (cycleGen b r *ᵥ p) 1 := by
  rw [Fin.sum_univ_three] at hp
  rw [cycle_mulVec]; simp only [velocityX, Matrix.cons_val]; linear_combination -hp

lemma velocityY_eq (b : ℝ) (r : Rates) {p : Vec 3} (hp : ∑ i, p i = 1) :
    velocityY b r (p 1) (p 2) = (cycleGen b r *ᵥ p) 2 := by
  rw [Fin.sum_univ_three] at hp
  rw [cycle_mulVec]; simp only [velocityY, Matrix.cons_val]; linear_combination -b * hp

/-- During a phase of constant rates every solution is a flow. -/
lemma IsSolution.phase {b T : ℝ} {r : ℝ → Rates} {x y : ℝ → ℝ} (h : IsSolution 1 b r T x y)
    (hr : IsProtocol r) {r₁ : Rates} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ T)
    (hconst : ∀ σ ∈ Ioo α β, r σ = r₁) :
    ∀ τ ∈ Icc α β, coverageVec (x τ) (y τ) = flow (cycleGen b r₁) (τ - α) (coverageVec (x α) (y α)) := by
  have hT : 0 ≤ T := hα.trans (hαβ.trans hβ)
  have hsub : Icc α β ⊆ Icc 0 T := Icc_subset_Icc hα hβ
  have hcx := h.continuous_x.mono hsub
  have hcy := h.continuous_y.mono hsub
  have hsum : ∀ σ, ∑ i, coverageVec (x σ) (y σ) i = 1 := fun σ => by
    simp [coverageVec, Fin.sum_univ_three]; ring
  have hcP : ContinuousOn (fun σ => coverageVec (x σ) (y σ)) (Icc α β) := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact (continuousOn_const.sub hcx).sub hcy
    · exact hcx
    · exact hcy
  have hgen : ∀ {z g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      (∀ τ ∈ Icc 0 T, z τ = z 0 + ∫ s in (0 : ℝ)..τ, g s) → ∀ i : Fin 3,
      (∀ σ ∈ Ioo α β, g σ = (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) i) →
      ∀ τ ∈ Icc α β, z τ = z α + ∫ σ in α..τ, (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) i := by
    intro z g hg hz i hgi τ hτ
    have hint : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t := fun t ht =>
      hg.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hα' : α ∈ Icc 0 T := hsub (left_mem_Icc.2 hαβ)
    have h1 : z τ - z α = ∫ u in α..τ, g u := by
      rw [hz τ (hsub hτ), hz α hα', ← intervalIntegral.integral_interval_sub_left (hint τ (hsub hτ))
        (hint α hα')]; ring
    have h2 : ∫ u in α..τ, g u = ∫ σ in α..τ, (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) i := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne β] with σ hne hσ
      rw [uIoc_of_le hτ.1] at hσ
      exact hgi σ ⟨hσ.1, lt_of_le_of_ne (hσ.2.trans hτ.2) hne⟩
    linarith
  have hX := hgen (h.integrable_x hr hT) h.equation_x 1 fun σ hσ => by
    rw [hconst σ hσ]; exact velocityX_eq b r₁ (hsum σ)
  have hY := hgen (h.integrable_y hr hT) h.equation_y 2 fun σ hσ => by
    rw [hconst σ hσ]; exact velocityY_eq b r₁ (hsum σ)
  refine flow_of_integral hαβ hcP fun τ hτ i => ?_
  have hci : ∀ i, IntervalIntegrable (fun σ => (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) i) volume α τ := by
    intro i
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hτ.1]
    have h1 : ContinuousOn (fun σ => cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) (Icc α β) := by
      have h2 : Continuous fun p : Vec 3 => cycleGen b r₁ *ᵥ p := continuous_const.matrix_mulVec continuous_id
      exact h2.comp_continuousOn hcP
    exact (continuousOn_pi.1 h1 i).mono (Icc_subset_Icc_right hτ.2)
  fin_cases i
  · change 1 - x τ - y τ = 1 - x α - y α + ∫ σ in α..τ, (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) 0
    have h1 : ∀ σ, (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) 0 =
        -((cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) 1 + (cycleGen b r₁ *ᵥ coverageVec (x σ) (y σ)) 2) := by
      intro σ; rw [cycle_mulVec]; simp only [Matrix.cons_val]; ring
    simp only [h1]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (hci 1) (hci 2)]
    linarith [hX τ hτ, hY τ hτ]
  · exact hX τ hτ
  · exact hY τ hτ

/-! ## Protocols with two phases -/

/-- The rates `r₁` before the time `t`, then `r₂`. -/
noncomputable def twoPhase (r₁ r₂ : Rates) (t : ℝ) : ℝ → Rates := fun τ => if τ < t then r₁ else r₂

lemma isProtocol_twoPhase (r₁ r₂ : Rates) (t : ℝ) : IsProtocol (twoPhase r₁ r₂ t) := by
  refine ⟨Measurable.ite measurableSet_Iio measurable_const measurable_const, ‖r₁‖ + ‖r₂‖, fun τ i => ?_⟩
  have h1 := norm_le_pi_norm r₁ i
  have h2 := norm_le_pi_norm r₂ i
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := norm_nonneg r₁
  have h4 := norm_nonneg r₂
  unfold twoPhase; split_ifs <;> linarith

/-- The two generators. -/
def phaseGen (b : ℝ) (r₁ r₂ : Rates) : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![cycleGen b r₁, cycleGen b r₂]

/-- The trajectory of two phases from the state `p`. -/
noncomputable def path (b : ℝ) (r₁ r₂ : Rates) (t : ℝ) (p : Vec 3) (τ : ℝ) : Vec 3 :=
  if τ ≤ t then flow (cycleGen b r₁) τ p else flow (cycleGen b r₂) (τ - t) (flow (cycleGen b r₁) t p)

section TwoPhase

variable {b t s : ℝ} {r₁ r₂ : Rates}

lemma continuous_path (b : ℝ) (r₁ r₂ : Rates) (t : ℝ) (p : Vec 3) : Continuous (path b r₁ r₂ t p) := by
  refine Continuous.if_le (continuous_flow _ _) ((continuous_flow _ _).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const fun τ hτ => ?_
  rw [hτ, sub_self, flow_zero]

lemma path_prob (hb : 0 ≤ b) (h1 : ∀ i, 0 < r₁ i) (h2 : ∀ i, 0 < r₂ i) (ht : 0 ≤ t) {p : Vec 3}
    (hp : IsProb p) {τ : ℝ} (hτ : 0 ≤ τ) : IsProb (path b r₁ r₂ t p τ) := by
  have hA := isGenerator_cycle hb fun i => (h1 i).le
  have hB := isGenerator_cycle hb fun i => (h2 i).le
  unfold path
  split_ifs with h
  · exact hA.flow_prob hτ hp
  · exact hB.flow_prob (by linarith) (hA.flow_prob ht hp)

lemma path_deriv (b : ℝ) (r₁ r₂ : Rates) (t : ℝ) (p : Vec 3) {τ : ℝ} (hτ : τ ≠ t) :
    HasDerivAt (path b r₁ r₂ t p) (cycleGen b (twoPhase r₁ r₂ t τ) *ᵥ path b r₁ r₂ t p τ) τ := by
  rcases lt_or_gt_of_ne hτ with h | h
  · have h1 : path b r₁ r₂ t p =ᶠ[𝓝 τ] fun τ => flow (cycleGen b r₁) τ p := by
      filter_upwards [gt_mem_nhds h] with σ hσ using ite_eq_left (le_of_lt hσ)
    rw [twoPhase, ite_eq_left h, h1.eq_of_nhds]
    exact (hasDerivAt_flow _ p τ).congr_of_eventuallyEq h1
  · have h1 : path b r₁ r₂ t p =ᶠ[𝓝 τ]
        fun τ => flow (cycleGen b r₂) (τ - t) (flow (cycleGen b r₁) t p) := by
      filter_upwards [lt_mem_nhds h] with σ hσ using ite_eq_right (not_le.2 hσ)
    rw [twoPhase, ite_eq_right (not_lt.2 h.le), h1.eq_of_nhds]
    have h2 := (hasDerivAt_flow (cycleGen b r₂) (flow (cycleGen b r₁) t p) (τ - t)).scomp τ
      ((hasDerivAt_id τ).sub_const t)
    rw [one_smul] at h2
    exact h2.congr_of_eventuallyEq h1

/-- The trajectory is a solution. -/
lemma path_solution (hb : 0 ≤ b) (h1 : ∀ i, 0 < r₁ i) (h2 : ∀ i, 0 < r₂ i) (ht : 0 ≤ t) {p : Vec 3}
    (hp : IsProb p) (T : ℝ) : IsSolution 1 b (twoPhase r₁ r₂ t) T (fun τ => path b r₁ r₂ t p τ 1)
      (fun τ => path b r₁ r₂ t p τ 2) := by
  have hc := continuous_path b r₁ r₂ t p
  have hc1 : Continuous fun τ => path b r₁ r₂ t p τ 1 := (continuous_apply 1).comp hc
  have hc2 : Continuous fun τ => path b r₁ r₂ t p τ 2 := (continuous_apply 2).comp hc
  have hpr := isProtocol_twoPhase r₁ r₂ t
  have hsol : ∀ i : Fin 3, ∀ g : ℝ → ℝ, (∀ τ, 0 ≤ τ → g τ =
      (cycleGen b (twoPhase r₁ r₂ t τ) *ᵥ path b r₁ r₂ t p τ) i) →
      (∀ τ, 0 ≤ τ → IntervalIntegrable g volume 0 τ) → ∀ τ ∈ Icc 0 T,
      path b r₁ r₂ t p τ i = path b r₁ r₂ t p 0 i + ∫ σ in (0 : ℝ)..τ, g σ := by
    intro i g hg hgi τ hτ
    have h3 := integral_eq_of_hasDerivAt_off_countable (fun τ => path b r₁ r₂ t p τ i) g
      (countable_singleton t) (a := 0) (b := τ) ((continuous_apply i).comp hc).continuousOn
      (fun σ hσ => by
        have h4 : 0 ≤ σ := by have := hσ.1.1; rw [min_eq_left hτ.1] at this; exact this.le
        rw [hg σ h4]
        exact hasDerivAt_pi.1 (path_deriv b r₁ r₂ t p hσ.2) i) (hgi τ hτ.1)
    rw [h3]; ring
  have hsum : ∀ τ, 0 ≤ τ → ∑ i, path b r₁ r₂ t p τ i = 1 := fun τ hτ => (path_prob hb h1 h2 ht hp hτ).2
  refine ⟨fun τ hτ => isCoverage_of_prob (path_prob hb h1 h2 ht hp hτ.1), hc1.continuousOn, hc2.continuousOn,
    hsol 1 _ (fun τ hτ => velocityX_eq b _ (hsum τ hτ)) fun τ hτ => ?_,
    hsol 2 _ (fun τ hτ => velocityY_eq b _ (hsum τ hτ)) fun τ hτ => ?_⟩
  · have k0 := hpr.integrable_mul 0 hτ hc1.continuousOn
    have k2 := hpr.integrable_mul 2 hτ hc1.continuousOn
    have k3 := hpr.integrable_mul 3 hτ hc2.continuousOn
    have k1 : IntervalIntegrable (fun τ => 1 * (1 - path b r₁ r₂ t p τ 1 - path b r₁ r₂ t p τ 2))
        volume 0 τ := (by fun_prop : Continuous _).intervalIntegrable _ _
    refine ((k1.sub (k0.add k2)).add k3).congr fun σ _ => ?_
    simp only [velocityX, Rates.d, Rates.f, Rates.g, Pi.add_apply, Pi.sub_apply]; ring
  · have k0 := hpr.integrable_mul 2 hτ hc1.continuousOn
    have k2 := hpr.integrable_mul 1 hτ hc2.continuousOn
    have k3 := hpr.integrable_mul 3 hτ hc2.continuousOn
    have k1 : IntervalIntegrable (fun τ => b * (1 - path b r₁ r₂ t p τ 1 - path b r₁ r₂ t p τ 2))
        volume 0 τ := (by fun_prop : Continuous _).intervalIntegrable _ _
    refine ((k1.add k0).sub (k2.add k3)).congr fun σ _ => ?_
    simp only [velocityY, Rates.e, Rates.f, Rates.g, Pi.add_apply, Pi.sub_apply]; ring

/-- **A two-phase protocol has exactly one periodic solution,** and it consists of two flows. -/
lemma twoPhase_periodic (hb : 0 ≤ b) (h1 : ∀ i, 0 < r₁ i) (h2 : ∀ i, 0 < r₂ i) (ht : 0 < t) (hs : 0 < s) :
    ∃ p : Vec 3, IsProb p ∧ flow (cycleGen b r₂) s (flow (cycleGen b r₁) t p) = p ∧
      IsPeriodic 1 b (twoPhase r₁ r₂ t) (t + s) (fun τ => path b r₁ r₂ t p τ 1)
        (fun τ => path b r₁ r₂ t p τ 2) ∧
      ∀ x y, IsPeriodic 1 b (twoPhase r₁ r₂ t) (t + s) x y →
        EqOn x (fun τ => path b r₁ r₂ t p τ 1) (Icc 0 (t + s)) ∧
          EqOn y (fun τ => path b r₁ r₂ t p τ 2) (Icc 0 (t + s)) := by
  have hQ : ∀ u, IsGenerator (phaseGen b r₁ r₂ u) := by
    intro u; fin_cases u
    · exact isGenerator_cycle hb fun i => (h1 i).le
    · exact isGenerator_cycle hb fun i => (h2 i).le
  have hirr : ∀ u, IsIrreducible (phaseGen b r₁ r₂ u) := by
    intro u; fin_cases u
    · exact isIrreducible_cycle h1
    · exact isIrreducible_cycle h2
  let w : Word (Fin 2) := [(0, ⟨t, ht⟩), (1, ⟨s, hs⟩)]
  obtain ⟨p, ⟨hp, hper⟩, huniq⟩ := existsUnique_periodic (by norm_num) hQ hirr (w := w) (by simp [w])
  have hper' : flow (cycleGen b r₂) s (flow (cycleGen b r₁) t p) = p := hper
  have hp0 : path b r₁ r₂ t p 0 = p := by unfold path; rw [ite_eq_left ht.le, flow_zero]
  have hpT : path b r₁ r₂ t p (t + s) = p := by
    unfold path; rw [ite_eq_right (by linarith), add_sub_cancel_left, hper']
  refine ⟨p, hp, hper', ⟨path_solution hb h1 h2 ht.le hp _, by simp only [hpT, hp0], by simp only [hpT, hp0]⟩,
    fun x y hxy => ?_⟩
  obtain ⟨hsol, hx, hy⟩ := hxy
  have hpr := isProtocol_twoPhase r₁ r₂ t
  have hA := hsol.phase hpr le_rfl ht.le (by linarith) (r₁ := r₁) fun σ hσ => ite_eq_left hσ.2
  have hB := hsol.phase hpr ht.le (by linarith) le_rfl (r₁ := r₂) fun σ hσ => ite_eq_right (not_lt.2 hσ.1.le)
  have h3 := hA t (right_mem_Icc.2 ht.le)
  have h4 := hB (t + s) (right_mem_Icc.2 (by linarith))
  rw [sub_zero] at h3
  rw [add_sub_cancel_left, h3, hx, hy] at h4
  have h5 : coverageVec (x 0) (y 0) = p := huniq _
    ⟨coverageVec_prob (hsol.coverage 0 (left_mem_Icc.2 (by linarith))), h4.symm⟩
  have h6 : ∀ τ ∈ Icc 0 (t + s), coverageVec (x τ) (y τ) = path b r₁ r₂ t p τ := by
    intro τ hτ
    unfold path
    split_ifs with h
    · rw [hA τ ⟨hτ.1, h⟩, h5, sub_zero]
    · rw [hB τ ⟨(not_le.1 h).le, hτ.2⟩, h3, h5]
  exact ⟨fun τ hτ => congrFun (h6 τ hτ) 1, fun τ hτ => congrFun (h6 τ hτ) 2⟩

end TwoPhase

end NoPumping
