-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import DynamicCatalysis.Proofs.Sec3.Span
public import Mathlib

/-! # Theorem 3.2 (2): the number of holds -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology
open Metric
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- Parameters for a fixed number of normalized holds. -/
private abbrev HoldParameters (stateCount holdCount : ℕ) :=
  (Fin holdCount → ℝ) × (Fin holdCount → Vec stateCount) × Vec stateCount

/-- The algebraic state and current model, allowing arbitrary real durations and weights. -/
private def holdsModel (stateCount : ℕ) :
    (holdCount : ℕ) → (Fin holdCount → ℝ) → (Fin holdCount → Vec stateCount) →
      Vec stateCount → Vec stateCount × (Fin stateCount → Fin stateCount → ℝ)
  | 0, _, _, initial => (initial, 0)
  | holdCount + 1, times, weights, initial =>
      let following :=
        Real.exp (-(times 0)) • initial + (1 - Real.exp (-(times 0))) • weights 0
      let remainder :=
        holdsModel stateCount holdCount (Fin.tail times) (Fin.tail weights) following
      (remainder.1,
        (1 - Real.exp (-(times 0))) • wedge initial (weights 0) + remainder.2)

/-- Removing the head of a finite vector recovers its tail. -/
private lemma model_tail_cons {holdCount : ℕ} {Value : Type*}
    (first : Value) (remaining : Fin holdCount → Value) :
    Fin.tail (Fin.cons first remaining : Fin (holdCount + 1) → Value) = remaining := by
  funext index
  change (Fin.cons first remaining : Fin (holdCount + 1) → Value) index.succ =
    remaining index
  simp only [Fin.cons_succ]

/-- Mapping a finite vector and removing its head maps the original tail. -/
private lemma model_tail_map_cons {holdCount : ℕ} {Level Value : Type*}
    (function : Level → Value) (first : Level) (remaining : Fin holdCount → Level) :
    Fin.tail (fun index : Fin (holdCount + 1) =>
      function ((Fin.cons first remaining : Fin (holdCount + 1) → Level) index)) =
      fun index => function (remaining index) := by
  funext index
  change function ((Fin.cons first remaining : Fin (holdCount + 1) → Level) index.succ) =
    function (remaining index)
  simp only [Fin.cons_succ]

/-- Removing the first coordinate is a smooth operation on finite vectors. -/
private lemma model_tail_contDiff (holdCount : ℕ) (Value : Type*)
    [NormedAddCommGroup Value] [NormedSpace ℝ Value] :
    ContDiff ℝ ⊤
      (Fin.tail : (Fin (holdCount + 1) → Value) → (Fin holdCount → Value)) := by
  apply contDiff_pi.mpr
  intro index
  change ContDiff ℝ ⊤
    (fun values : Fin (holdCount + 1) → Value => values index.succ)
  fun_prop

/-- A normalized destination generator has the affine flow used in the model. -/
private lemma normalized_flow {weights : Vec n}
    (hweights : ∑ state, weights state = 1) (holdTime : ℝ) {initial : Vec n}
    (hinitial : ∑ state, initial state = 1) :
    flow (destGen weights) holdTime initial =
      Real.exp (-holdTime) • initial + (1 - Real.exp (-holdTime)) • weights := by
  have hnonzero : ∑ state, weights state ≠ 0 := by
    rw [hweights]
    exact one_ne_zero
  simpa only [hweights, one_mul, equilibrium_of_sum_one hweights] using
    (flow_destGen_prob hnonzero holdTime hinitial)

/-- The affine normalized step preserves the sum of the coordinates. -/
private lemma normalized_step_sum {weights initial : Vec n}
    (hweights : ∑ state, weights state = 1)
    (hinitial : ∑ state, initial state = 1) (holdTime : ℝ) :
    ∑ state,
      (Real.exp (-holdTime) • initial +
        (1 - Real.exp (-holdTime)) • weights) state = 1 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hweights, hinitial]
  ring

/-- The current of a normalized hold is the current term used in the model. -/
private lemma normalized_current {weights : Vec n}
    (hweights : ∑ state, weights state = 1) (holdTime : ℝ) {initial : Vec n}
    (hinitial : ∑ state, initial state = 1) :
    (∫ time in (0 : ℝ)..holdTime,
      edgeCurrent (destGen weights) (flow (destGen weights) time initial)) =
        (1 - Real.exp (-holdTime)) • wedge initial weights := by
  have hnonzero : ∑ state, weights state ≠ 0 := by
    rw [hweights]
    exact one_ne_zero
  simpa only [hweights, one_mul, equilibrium_of_sum_one hweights] using
    (holdCurrent hnonzero holdTime hinitial)

/-- Every normalized word is represented by the algebraic model. -/
private lemma word_holdsModel {Level : Type*} (weights : Level → Vec n)
    (hweights : ∀ level, ∑ state, weights level state = 1) (word : Word Level) :
    ∃ (times : Fin word.length → ℝ) (levels : Fin word.length → Level),
      (∑ index, times index) = duration word ∧
      ∀ initial : Vec n, (∑ state, initial state = 1) →
        finalState (fun level => destGen (weights level)) word initial =
          (holdsModel n word.length times (fun index => weights (levels index)) initial).1 ∧
        totalOutput (fun level => destGen (weights level))
            (fun level => edgeCurrent (destGen (weights level))) word initial =
          (holdsModel n word.length times (fun index => weights (levels index)) initial).2 := by
  induction word with
  | nil =>
      refine ⟨(fun index => Fin.elim0 index), (fun index => Fin.elim0 index), ?_, ?_⟩
      · simp
      · intro initial hinitial
        exact ⟨rfl, rfl⟩
  | cons hold word inductionHypothesis =>
      simp only [List.length_cons]
      obtain ⟨times, levels, htimes, hmodel⟩ := inductionHypothesis
      refine ⟨Fin.cons (hold.2 : ℝ) times, Fin.cons hold.1 levels, ?_, ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, duration_cons, htimes]
      · intro initial hinitial
        have hflow := normalized_flow (hweights hold.1) (hold.2 : ℝ) hinitial
        have hmass : ∑ state, flow (destGen (weights hold.1)) hold.2 initial state = 1 := by
          rw [hflow]
          exact normalized_step_sum (hweights hold.1) hinitial _
        obtain ⟨hfinal, houtput⟩ := hmodel _ hmass
        constructor
        · simpa only [finalState, holdsModel, model_tail_cons, model_tail_map_cons,
            Fin.cons_zero, Fin.cons_succ, hflow] using hfinal
        · have hcurrent := normalized_current (hweights hold.1) (hold.2 : ℝ) hinitial
          simpa only [totalOutput, holdsModel, model_tail_cons, model_tail_map_cons,
            Fin.cons_zero, Fin.cons_succ, hcurrent, hflow] using
            congrArg (fun output =>
              (1 - Real.exp (-(hold.2 : ℝ))) • wedge initial (weights hold.1) + output)
              houtput

/-- The algebraic model is smooth jointly in all its parameters. -/
private lemma holdsModel_contDiff (holdCount : ℕ) :
    ContDiff ℝ ⊤ (fun parameters : HoldParameters n holdCount =>
      holdsModel n holdCount parameters.1 parameters.2.1 parameters.2.2) := by
  induction holdCount with
  | zero =>
      change ContDiff ℝ ⊤ (fun parameters : HoldParameters n 0 =>
        (parameters.2.2, (0 : Fin n → Fin n → ℝ)))
      fun_prop
  | succ holdCount inductionHypothesis =>
      let following : HoldParameters n (holdCount + 1) → Vec n := fun parameters =>
        Real.exp (-(parameters.1 0)) • parameters.2.2 +
          (1 - Real.exp (-(parameters.1 0))) • parameters.2.1 0
      have hfollowing : ContDiff ℝ ⊤ following := by
        dsimp [following]
        fun_prop
      have htail : ContDiff ℝ ⊤
          (fun parameters : HoldParameters n (holdCount + 1) =>
            (Fin.tail parameters.1, Fin.tail parameters.2.1, following parameters)) := by
        exact ((model_tail_contDiff holdCount ℝ).comp contDiff_fst).prodMk
          (((model_tail_contDiff holdCount (Vec n)).comp
            (contDiff_fst.comp contDiff_snd)).prodMk hfollowing)
      have hremainder := inductionHypothesis.comp htail
      have hcurrent : ContDiff ℝ ⊤
          (fun parameters : HoldParameters n (holdCount + 1) =>
            (1 - Real.exp (-(parameters.1 0))) •
              wedge parameters.2.2 (parameters.2.1 0)) := by
        unfold wedge
        fun_prop
      exact hremainder.fst.prodMk (hcurrent.add hremainder.snd)

/-- The final-state component is affine in the initial state. -/
private lemma holdsModel_affine (holdCount : ℕ) :
    ∀ (times : Fin holdCount → ℝ) (weights : Fin holdCount → Vec n)
      (initial : Vec n),
      (holdsModel n holdCount times weights initial).1 =
        Real.exp (-(∑ index, times index)) • initial +
          (holdsModel n holdCount times weights 0).1 := by
  induction holdCount with
  | zero =>
      intro times weights initial
      simp [holdsModel]
  | succ holdCount inductionHypothesis =>
      intro times weights initial
      let nextInitial :=
        Real.exp (-(times 0)) • initial + (1 - Real.exp (-(times 0))) • weights 0
      let nextZero :=
        Real.exp (-(times 0)) • (0 : Vec n) + (1 - Real.exp (-(times 0))) • weights 0
      have hexponential :
          Real.exp (-(∑ index, times index)) =
            Real.exp (-(times 0)) *
              Real.exp (-(∑ index, (Fin.tail times) index)) := by
        simp only [Fin.sum_univ_succ, neg_add, Real.exp_add, Fin.tail]
      change
        (holdsModel n holdCount (Fin.tail times) (Fin.tail weights) nextInitial).1 =
          Real.exp (-(∑ index, times index)) • initial +
            (holdsModel n holdCount (Fin.tail times) (Fin.tail weights) nextZero).1
      rw [inductionHypothesis _ _ nextInitial, inductionHypothesis _ _ nextZero,
        hexponential]
      ext state
      simp only [nextInitial, nextZero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      ring

/-- A positive-period fixed point is determined by the zero-initial-state component. -/
private lemma holdsModel_periodic {holdCount : ℕ} (period : ℝ) (hperiod : 0 < period)
    (times : Fin holdCount → ℝ) (weights : Fin holdCount → Vec n)
    (htimes : ∑ index, times index = period) (initial : Vec n)
    (hfixed : (holdsModel n holdCount times weights initial).1 = initial) :
    initial = (1 - Real.exp (-period))⁻¹ •
      (holdsModel n holdCount times weights 0).1 := by
  have hnonzero : 1 - Real.exp (-period) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have haffine := holdsModel_affine holdCount times weights initial
  rw [hfixed, htimes] at haffine
  ext state
  have hcomponent := congrFun haffine state
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomponent ⊢
  field_simp [hnonzero]
  nlinarith [hcomponent]

/-- Recover the first duration from the period and all remaining durations. -/
private def periodTimes (period : ℝ) {holdCount : ℕ}
    (tailTimes : Fin holdCount → ℝ) : Fin (holdCount + 1) → ℝ :=
  Fin.cons (period - ∑ index, tailTimes index) tailTimes

/-- Every duration vector with the specified sum has the recovered-first-duration form. -/
private lemma eq_periodTimes {holdCount : ℕ} (period : ℝ)
    (times : Fin (holdCount + 1) → ℝ) (htimes : ∑ index, times index = period) :
    times = periodTimes period (Fin.tail times) := by
  funext index
  refine Fin.cases ?_ (fun tailIndex => ?_) index
  · change times 0 = period - ∑ tailIndex : Fin holdCount, times tailIndex.succ
    rw [Fin.sum_univ_succ] at htimes
    linarith
  · rfl

/-- Recovering the first duration is a smooth affine operation. -/
private lemma periodTimes_contDiff (period : ℝ) (holdCount : ℕ) :
    ContDiff ℝ ⊤ (periodTimes period (holdCount := holdCount)) := by
  apply contDiff_pi.mpr
  intro index
  refine Fin.cases ?_ (fun tailIndex => ?_) index
  · change ContDiff ℝ ⊤
      (fun tailTimes : Fin holdCount → ℝ => period - ∑ index, tailTimes index)
    fun_prop
  · change ContDiff ℝ ⊤
      (fun tailTimes : Fin holdCount → ℝ => tailTimes tailIndex)
    fun_prop

/-- The unrestricted smooth mean-current model for a word with one distinguished first hold. -/
private def meanCurrentModel (period : ℝ) (holdCount : ℕ)
    (tailTimes : Fin holdCount → ℝ) (weights : Fin (holdCount + 1) → Vec n) :
    Fin n → Fin n → ℝ :=
  let times := periodTimes period tailTimes
  let initial :=
    (1 - Real.exp (-period))⁻¹ • (holdsModel n (holdCount + 1) times weights 0).1
  period⁻¹ • (holdsModel n (holdCount + 1) times weights initial).2

/-- A fixed real scalar preserves smoothness of a vector-valued map. -/
private lemma smooth_const_real_smul
    {Parameter Target : Type*}
    [NormedAddCommGroup Parameter] [NormedSpace ℝ Parameter]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {function : Parameter → Target} (hsmooth : ContDiff ℝ ⊤ function)
    (coefficient : ℝ) :
    ContDiff ℝ ⊤ (fun parameter => coefficient • function parameter) := by
  have hconstant : ContDiff ℝ ⊤ (fun _ : Parameter => coefficient) := contDiff_const
  exact hconstant.smul hsmooth

/-- The mean-current model is smooth even outside the physically admissible parameters. -/
private lemma meanCurrentModel_contDiff (period : ℝ) (holdCount : ℕ) :
    ContDiff ℝ ⊤
      (fun parameters : (Fin holdCount → ℝ) × (Fin (holdCount + 1) → Vec n) =>
        meanCurrentModel period holdCount parameters.1 parameters.2) := by
  let times := fun parameters :
      (Fin holdCount → ℝ) × (Fin (holdCount + 1) → Vec n) =>
    periodTimes period parameters.1
  have htimes : ContDiff ℝ ⊤ times :=
    (periodTimes_contDiff period holdCount).comp contDiff_fst
  have hzero : ContDiff ℝ ⊤
      (fun parameters : (Fin holdCount → ℝ) × (Fin (holdCount + 1) → Vec n) =>
        (holdsModel n (holdCount + 1) (times parameters) parameters.2 0).1) :=
    ((holdsModel_contDiff (n := n) (holdCount + 1)).comp
      (htimes.prodMk (contDiff_snd.prodMk contDiff_const))).fst
  have hinitial : ContDiff ℝ ⊤
      (fun parameters : (Fin holdCount → ℝ) × (Fin (holdCount + 1) → Vec n) =>
        (1 - Real.exp (-period))⁻¹ •
          (holdsModel n (holdCount + 1) (times parameters) parameters.2 0).1) :=
    smooth_const_real_smul hzero _
  have hfull := (holdsModel_contDiff (n := n) (holdCount + 1)).comp
    (htimes.prodMk (contDiff_snd.prodMk hinitial))
  have hresult : ContDiff ℝ ⊤
      (fun parameters : (Fin holdCount → ℝ) × (Fin (holdCount + 1) → Vec n) =>
        period⁻¹ • (holdsModel n (holdCount + 1) (times parameters) parameters.2
          ((1 - Real.exp (-period))⁻¹ •
            (holdsModel n (holdCount + 1) (times parameters) parameters.2 0).1)).2) :=
    smooth_const_real_smul hfull.snd _
  simpa only [meanCurrentModel, times] using hresult

/-- Every short periodic current belongs to the corresponding mean-current-model range. -/
private lemma current_mem_model_range {Level : Type*} (weights : Level → Vec n)
    (hweights : ∀ level, ∑ state, weights level state = 1)
    (period : ℝ) (hperiod : 0 < period) {maxHolds : ℕ}
    {current : Fin n → Fin n → ℝ}
    (hcurrent : current ∈ currents weights
      fun word => duration word = period ∧ word.length ≤ maxHolds) :
    ∃ holdCount, holdCount < maxHolds ∧
      ∃ (levels : Fin (holdCount + 1) → Level) (tailTimes : Fin holdCount → ℝ),
        current = meanCurrentModel period holdCount tailTimes
          (fun index => weights (levels index)) := by
  rcases hcurrent with
    ⟨word, initial, hnonempty, hallowed, hinitial, hfixed, hmean⟩
  cases word with
  | nil => exact (hnonempty rfl).elim
  | cons hold word =>
      obtain ⟨times, levels, hsum, hmodel⟩ :=
        word_holdsModel weights hweights (hold :: word)
      have hsumPeriod : ∑ index, times index = period := hsum.trans hallowed.1
      obtain ⟨hstate, houtput⟩ := hmodel initial hinitial.2
      have hstart := holdsModel_periodic period hperiod times
        (fun index => weights (levels index)) hsumPeriod initial
        (hstate.symm.trans hfixed)
      have htime := eq_periodTimes period times hsumPeriod
      have hcount : word.length < maxHolds := by
        have hlength := hallowed.2
        simp only [List.length_cons] at hlength
        omega
      refine ⟨word.length, hcount, levels, Fin.tail times, ?_⟩
      simp only [List.length_cons] at hstart
      rw [hmean, hallowed.1, houtput]
      simp only [List.length_cons, meanCurrentModel, ← htime, ← hstart]

/-- The Gaussian family is smooth because its normalizing denominator never vanishes. -/
private lemma gaussian_contDiff (hn : 1 ≤ n) :
    ContDiff ℝ ⊤ (gaussian n) := by
  apply contDiff_pi.mpr
  intro state
  unfold gaussian
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · intro level
    exact ne_of_gt (gaussian_sum_pos hn level)

/-- The circulation subspace admits a continuous linear retraction. -/
private lemma circulation_projection :
    ∃ projection :
        (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)),
      ∀ current : circulations (⊤ : SimpleGraph (Fin n)),
        projection current.val = current := by
  obtain ⟨projection, hinverse⟩ :=
    LinearMap.exists_leftInverse_of_injective
      (circulations (⊤ : SimpleGraph (Fin n))).subtype
      (LinearMap.ker_eq_bot.mpr
        (fun first second equality => Subtype.ext equality))
  refine ⟨projection.toContinuousLinearMap, ?_⟩
  intro current
  change projection current.val = current
  first
  | exact DFunLike.congr_fun hinverse current
  | exact hinverse current
  | exact congrFun hinverse current

/-- The free parameters consist of the tail durations and all continuous controls. -/
private abbrev ShortParameters (holdCount controlDimension : ℕ) :=
  (Fin holdCount → ℝ) × (Fin (holdCount + 1) → Fin controlDimension → ℝ)

/-- Project the smooth mean-current model onto the circulation subspace. -/
private def projectedCurrent {Label : Type*} {controlDimension : ℕ}
    (projection :
      (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)))
    (period : ℝ) (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (holdCount : ℕ) (labels : Fin (holdCount + 1) → Label)
    (parameters : ShortParameters holdCount controlDimension) :
    circulations (⊤ : SimpleGraph (Fin n)) :=
  projection (meanCurrentModel period holdCount parameters.1
    (fun index => family (labels index) (parameters.2 index)))

/-- Applying the control family coordinatewise is smooth. -/
private lemma controlWeights_contDiff {Label : Type*} {controlDimension : ℕ}
    (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (holdCount : ℕ) (labels : Fin (holdCount + 1) → Label) :
    ContDiff ℝ ⊤
      (fun controls : Fin (holdCount + 1) → Fin controlDimension → ℝ =>
        fun index => family (labels index) (controls index)) := by
  apply contDiff_pi.mpr
  intro index
  have hevaluation : ContDiff ℝ ⊤
      (fun controls : Fin (holdCount + 1) → Fin controlDimension → ℝ =>
        controls index) :=
    (ContinuousLinearMap.proj index :
      (Fin (holdCount + 1) → Fin controlDimension → ℝ) →L[ℝ]
        (Fin controlDimension → ℝ)).contDiff
  exact (hfamily (labels index)).comp hevaluation

/-- Pairing the tail durations with their controlled weights is smooth. -/
private lemma controlInput_contDiff {Label : Type*} {controlDimension : ℕ}
    (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (holdCount : ℕ) (labels : Fin (holdCount + 1) → Label) :
    ContDiff ℝ ⊤
      (fun parameters : ShortParameters holdCount controlDimension =>
        (parameters.1, fun index => family (labels index) (parameters.2 index))) := by
  have hweights : ContDiff ℝ ⊤
      (fun parameters : ShortParameters holdCount controlDimension =>
        fun index => family (labels index) (parameters.2 index)) :=
    (controlWeights_contDiff family hfamily holdCount labels).comp
      (contDiff_snd : ContDiff ℝ ⊤
        (Prod.snd : ShortParameters holdCount controlDimension →
          (Fin (holdCount + 1) → Fin controlDimension → ℝ)))
  exact (contDiff_fst : ContDiff ℝ ⊤
    (Prod.fst : ShortParameters holdCount controlDimension →
      (Fin holdCount → ℝ))).prodMk hweights

set_option maxHeartbeats 4800000 in
/-- Substituting smooth controlled weights into the mean-current model is smooth. -/
private lemma controlledMeanCurrent_contDiff {Label : Type*} {controlDimension : ℕ}
    (period : ℝ) (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (holdCount : ℕ) (labels : Fin (holdCount + 1) → Label) :
    ContDiff ℝ ⊤
      (fun parameters : ShortParameters holdCount controlDimension =>
        meanCurrentModel period holdCount parameters.1
          (fun index => family (labels index) (parameters.2 index))) := by
  have hmodel := meanCurrentModel_contDiff (n := n) period holdCount
  have hinput := controlInput_contDiff (n := n) family hfamily holdCount labels
  have hcomposition := hmodel.comp hinput
  exact hcomposition

set_option maxHeartbeats 4800000 in
/-- The projected mean-current model is smooth in its free parameters. -/
private lemma projectedCurrent_contDiff {Label : Type*} {controlDimension : ℕ}
    (projection :
      (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)))
    (period : ℝ) (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (holdCount : ℕ) (labels : Fin (holdCount + 1) → Label) :
    ContDiff ℝ ⊤ (projectedCurrent projection period family holdCount labels) := by
  have hprojection : ContDiff ℝ ⊤
      (fun current : Fin n → Fin n → ℝ => projection current) :=
    projection.contDiff
  have hcurrent :=
    controlledMeanCurrent_contDiff (n := n) period family hfamily holdCount labels
  have hcomposition := hprojection.comp hcurrent
  unfold projectedCurrent
  exact hcomposition

/-- The parameter space has one scalar per tail duration and per control coordinate. -/
private lemma shortParameters_finrank (holdCount controlDimension : ℕ) :
    Module.finrank ℝ (ShortParameters holdCount controlDimension) =
      holdCount + (holdCount + 1) * controlDimension := by
  simp [ShortParameters, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_fintype_fun_eq_card]

/-- Smooth projected ranges have Hausdorff dimension bounded by the parameter count. -/
private lemma projectedCurrent_dimH_le {Label : Type*} {controlDimension : ℕ}
    (projection :
      (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)))
    (period : ℝ) (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (holdCount : ℕ) (labels : Fin (holdCount + 1) → Label)
    (dimensionBound : ℕ)
    (hbound : holdCount + (holdCount + 1) * controlDimension ≤ dimensionBound) :
    dimH (range (projectedCurrent projection period family holdCount labels)) ≤
      (dimensionBound : ℝ≥0∞) := by
  have hsmooth : ContDiff ℝ 1
      (projectedCurrent projection period family holdCount labels) :=
    (projectedCurrent_contDiff projection period family hfamily holdCount labels).of_le
      (by simp)
  have hdimension :
      Module.finrank ℝ (ShortParameters holdCount controlDimension) ≤ dimensionBound := by
    rw [shortParameters_finrank]
    exact hbound
  exact hsmooth.dimH_range_le.trans (by exact_mod_cast hdimension)

/-- Collect all projected models whose number of holds is at most the prescribed maximum. -/
private def shortModelSet {Label : Type*} {controlDimension : ℕ}
    (projection :
      (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)))
    (period : ℝ) (maxHolds : ℕ)
    (family : Label → (Fin controlDimension → ℝ) → Vec n) :
    Set (circulations (⊤ : SimpleGraph (Fin n))) :=
  ⋃ holdCount : Fin maxHolds, ⋃ labels : Fin (holdCount.val + 1) → Label,
    range (projectedCurrent projection period family holdCount.val labels)

/-- A countable union of projected models retains a common Hausdorff-dimension bound. -/
private lemma shortModelSet_dimH_le {Label : Type*} [Countable Label]
    {controlDimension : ℕ}
    (projection :
      (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)))
    (period : ℝ) (maxHolds : ℕ)
    (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (dimensionBound : ℕ)
    (hbound : ∀ holdCount, holdCount < maxHolds →
      holdCount + (holdCount + 1) * controlDimension ≤ dimensionBound) :
    dimH (shortModelSet projection period maxHolds family) ≤
      (dimensionBound : ℝ≥0∞) := by
  unfold shortModelSet
  rw [dimH_iUnion]
  refine iSup_le (fun holdCount => ?_)
  rw [dimH_iUnion]
  refine iSup_le (fun labels => ?_)
  exact projectedCurrent_dimH_le projection period family hfamily
    holdCount.val labels dimensionBound (hbound holdCount.val holdCount.isLt)

/-- Being one hold short reduces the parameter count by at least one. -/
private lemma short_parameter_bound
    (holdCount controlDimension maxHolds dimension : ℕ)
    (hcount : holdCount < maxHolds)
    (htotal : (controlDimension + 1) * maxHolds ≤ dimension) :
    holdCount + (holdCount + 1) * controlDimension ≤ dimension - 1 := by
  have hsum : holdCount + (holdCount + 1) * controlDimension + 1 ≤ dimension := by
    calc
      holdCount + (holdCount + 1) * controlDimension + 1 =
          (controlDimension + 1) * (holdCount + 1) := by ring
      _ ≤ (controlDimension + 1) * maxHolds :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hcount)
      _ ≤ dimension := htotal
  omega

/-- The Frobenius norm is continuous in the matrix entries. -/
private lemma frobenius_continuous :
    Continuous (frobenius : (Fin n → Fin n → ℝ) → ℝ) := by
  unfold frobenius
  fun_prop

/-- A set of smaller Hausdorff dimension misses a point in every Frobenius neighborhood. -/
private lemma exists_near_outside_small_dimension
    (radius : ℝ) (hradius : 0 < radius) (center : Fin n → Fin n → ℝ)
    (hcenter : center ∈ circulations (⊤ : SimpleGraph (Fin n)))
    (excluded : Set (circulations (⊤ : SimpleGraph (Fin n))))
    (hsmall : dimH excluded <
      (Module.finrank ℝ (circulations (⊤ : SimpleGraph (Fin n))) : ℝ≥0∞)) :
    ∃ current : circulations (⊤ : SimpleGraph (Fin n)),
      frobenius (current.val - center) < radius ∧ current ∉ excluded := by
  let neighborhood : Set (circulations (⊤ : SimpleGraph (Fin n))) :=
    {current | frobenius (current.val - center) < radius}
  have hopen : IsOpen neighborhood := by
    change IsOpen {current : circulations (⊤ : SimpleGraph (Fin n)) |
      frobenius (current.val - center) < radius}
    exact isOpen_lt
      (frobenius_continuous.comp (continuous_subtype_val.sub continuous_const))
      continuous_const
  have hnonempty : neighborhood.Nonempty := by
    refine ⟨⟨center, hcenter⟩, ?_⟩
    change frobenius (center - center) < radius
    simpa [frobenius] using hradius
  have hdense : Dense excludedᶜ :=
    dense_compl_of_dimH_lt_finrank hsmall
  obtain ⟨current, hnear, hnot⟩ :=
    hdense.inter_open_nonempty neighborhood hopen hnonempty
  exact ⟨current, hnear, hnot⟩

/-- Any modeled circulation in the asserted neighborhood lies in the projected union. -/
private lemma shortModelSet_covers {Label : Type*} {controlDimension : ℕ}
    (projection :
      (Fin n → Fin n → ℝ) →L[ℝ] circulations (⊤ : SimpleGraph (Fin n)))
    (hprojection : ∀ current : circulations (⊤ : SimpleGraph (Fin n)),
      projection current.val = current)
    (period radius : ℝ) (center : Fin n → Fin n → ℝ) (maxHolds : ℕ)
    (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hcover : ∀ current ∈ circulations (⊤ : SimpleGraph (Fin n)),
      frobenius (current - center) < radius →
        ∃ holdCount, holdCount < maxHolds ∧
          ∃ (labels : Fin (holdCount + 1) → Label) (tailTimes : Fin holdCount → ℝ)
            (controls : Fin (holdCount + 1) → Fin controlDimension → ℝ),
            current = meanCurrentModel period holdCount tailTimes
              (fun index => family (labels index) (controls index)))
    (current : circulations (⊤ : SimpleGraph (Fin n)))
    (hnear : frobenius (current.val - center) < radius) :
    current ∈ shortModelSet projection period maxHolds family := by
  obtain ⟨holdCount, hcount, labels, tailTimes, controls, hmodel⟩ :=
    hcover current.val current.property hnear
  unfold shortModelSet
  refine mem_iUnion.mpr ⟨⟨holdCount, hcount⟩, ?_⟩
  refine mem_iUnion.mpr ⟨labels, ?_⟩
  refine ⟨(tailTimes, controls), ?_⟩
  change projection (meanCurrentModel period holdCount tailTimes
    (fun index => family (labels index) (controls index))) = current
  rw [← hmodel]
  exact hprojection current

/-- A countable smooth family cannot cover a larger-dimensional ball. -/
private lemma shortModel_dimension_bound (hn : 3 ≤ n) (period radius : ℝ)
    (hradius : 0 < radius) (center : Fin n → Fin n → ℝ)
    (hcenter : center ∈ circulations (⊤ : SimpleGraph (Fin n)))
    (maxHolds controlDimension : ℕ) {Label : Type*} [Countable Label]
    (family : Label → (Fin controlDimension → ℝ) → Vec n)
    (hfamily : ∀ label, ContDiff ℝ ⊤ (family label))
    (hcover : ∀ current ∈ circulations (⊤ : SimpleGraph (Fin n)),
      frobenius (current - center) < radius →
        ∃ holdCount, holdCount < maxHolds ∧
          ∃ (labels : Fin (holdCount + 1) → Label) (tailTimes : Fin holdCount → ℝ)
            (controls : Fin (holdCount + 1) → Fin controlDimension → ℝ),
            current = meanCurrentModel period holdCount tailTimes
              (fun index => family (labels index) (controls index))) :
    (n - 1).choose 2 + 1 ≤ (controlDimension + 1) * maxHolds := by
  by_contra hbound
  have htotal : (controlDimension + 1) * maxHolds ≤ (n - 1).choose 2 := by omega
  have hdimension : 0 < (n - 1).choose 2 := Nat.choose_pos (by omega)
  obtain ⟨projection, hprojection⟩ := circulation_projection (n := n)
  have hsmallLe :
      dimH (shortModelSet projection period maxHolds family) ≤
        (((n - 1).choose 2 - 1 : ℕ) : ℝ≥0∞) :=
    shortModelSet_dimH_le projection period maxHolds family hfamily
      ((n - 1).choose 2 - 1)
      (fun holdCount hcount =>
        short_parameter_bound holdCount controlDimension maxHolds
          ((n - 1).choose 2) hcount htotal)
  have hsmallLt : (((n - 1).choose 2 - 1 : ℕ) : ℝ≥0∞) <
      (Module.finrank ℝ (circulations (⊤ : SimpleGraph (Fin n))) : ℝ≥0∞) := by
    rw [finrank_circulations_top (by omega)]
    exact_mod_cast (show (n - 1).choose 2 - 1 < (n - 1).choose 2 by omega)
  obtain ⟨current, hnear, hnot⟩ :=
    exists_near_outside_small_dimension radius hradius center hcenter
      (shortModelSet projection period maxHolds family) (hsmallLe.trans_lt hsmallLt)
  exact hnot (shortModelSet_covers projection hprojection period radius center
    maxHolds family hcover current hnear)

/-- Integer levels have no continuous control parameters per hold. -/
private lemma integer_hold_bound (hn : 3 ≤ n) (period : ℝ) (hperiod : 0 < period)
    (radius : ℝ) (hradius : 0 < radius) (center : Fin n → Fin n → ℝ)
    (hcenter : center ∈ circulations (⊤ : SimpleGraph (Fin n))) (maxHolds : ℕ)
    (hcover : ∀ current ∈ circulations (⊤ : SimpleGraph (Fin n)),
      frobenius (current - center) < radius →
        current ∈ currents (integerLevels n)
          fun word => duration word = period ∧ word.length ≤ maxHolds) :
    (n - 1).choose 2 + 1 ≤ maxHolds := by
  have hweights : ∀ level, ∑ state, integerLevels n level state = 1 :=
    fun level => gaussian_sum (by omega) ((level : ℝ) + 1)
  have hbound : (n - 1).choose 2 + 1 ≤ (0 + 1) * maxHolds := by
    refine shortModel_dimension_bound hn period radius hradius center hcenter maxHolds 0
      (Label := Fin n) (fun level _ => integerLevels n level)
      (fun _ => contDiff_const) ?_
    intro current hcurrent hnear
    obtain ⟨holdCount, hcount, levels, tailTimes, hmodel⟩ :=
      current_mem_model_range (integerLevels n) hweights period hperiod
        (hcover current hcurrent hnear)
    exact ⟨holdCount, hcount, levels, tailTimes,
      (fun _ index => Fin.elim0 index), hmodel⟩
  simpa only [Nat.zero_add, Nat.one_mul] using hbound

/-- Real levels contribute one continuous control parameter per hold. -/
private lemma real_hold_bound (hn : 3 ≤ n) (period : ℝ) (hperiod : 0 < period)
    (radius : ℝ) (hradius : 0 < radius) (center : Fin n → Fin n → ℝ)
    (hcenter : center ∈ circulations (⊤ : SimpleGraph (Fin n))) (maxHolds : ℕ)
    (hcover : ∀ current ∈ circulations (⊤ : SimpleGraph (Fin n)),
      frobenius (current - center) < radius →
        current ∈ currents (gaussian n)
          fun word => duration word = period ∧ word.length ≤ maxHolds) :
    ⌈(((n - 1).choose 2 + 1 : ℕ) : ℝ) / 2⌉₊ ≤ maxHolds := by
  have hfamily : ContDiff ℝ ⊤
      (fun control : Fin 1 → ℝ => gaussian n (control 0)) :=
    (gaussian_contDiff (n := n) (by omega)).comp (by fun_prop)
  have hbound : (n - 1).choose 2 + 1 ≤ 2 * maxHolds := by
    refine shortModel_dimension_bound hn period radius hradius center hcenter maxHolds 1
      (Label := Unit) (fun _ control => gaussian n (control 0))
      (fun _ => hfamily) ?_
    intro current hcurrent hnear
    obtain ⟨holdCount, hcount, levels, tailTimes, hmodel⟩ :=
      current_mem_model_range (gaussian n) (gaussian_sum (by omega)) period hperiod
        (hcover current hcurrent hnear)
    exact ⟨holdCount, hcount, (fun _ => ()), tailTimes,
      (fun index _ => levels index), hmodel⟩
  apply Nat.ceil_le.mpr
  have hreal : (((n - 1).choose 2 + 1 : ℕ) : ℝ) ≤ 2 * (maxHolds : ℝ) := by
    exact_mod_cast hbound
  linarith

/-- **Theorem 3.2 (2), the number of holds.** Let `n ≥ 3`, `T > 0`, `ε > 0`, let `J₀` be any circulation,
and let every circulation `J` with `‖J - J₀‖_F < ε` be the mean current of a word of period `T` with at
most `m` holds. If the levels are the `n` integer levels, then `m ≥ D + 1` with `D = (n - 1)(n - 2)/2`. If
all real levels are allowed, then `m ≥ ⌈(D + 1)/2⌉`. -/
theorem theorem_3_2_holds_proof (hn : 3 ≤ n) (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε)
    (J₀ : Fin n → Fin n → ℝ) (hJ₀ : J₀ ∈ circulations (⊤ : SimpleGraph (Fin n))) (m : ℕ) :
    ((∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius (J - J₀) < ε →
        J ∈ currents (integerLevels n) fun w => duration w = T ∧ w.length ≤ m) →
      (n - 1).choose 2 + 1 ≤ m) ∧
    ((∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius (J - J₀) < ε →
        J ∈ currents (gaussian n) fun w => duration w = T ∧ w.length ≤ m) →
      ⌈(((n - 1).choose 2 + 1 : ℕ) : ℝ) / 2⌉₊ ≤ m) := by
  constructor
  · exact integer_hold_bound hn T hT ε hε J₀ hJ₀ m
  · exact real_hold_bound hn T hT ε hε J₀ hJ₀ m

end

end NoPumping
