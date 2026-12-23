-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import DynamicCatalysis.Proofs.Sec5.Static
public import Mathlib

/-! # Equation (5.2): the maximum of the ideal strokes is attained -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

/-- Split the integrand into two elementary exponential terms. -/
private lemma rho_integrand_split (bias time point : ℝ) :
    Real.exp (-((1 + bias) * point)) * strokeQ (time - point) =
      Real.exp (-((1 + bias) * point)) -
        Real.exp (-time) * Real.exp (-(bias * point)) := by
  have hproduct :
      Real.exp (-((1 + bias) * point)) * Real.exp (-(time - point)) =
        Real.exp (-time) * Real.exp (-(bias * point)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring
  unfold strokeQ
  rw [mul_sub, mul_one, hproduct]

/-- An antiderivative for the integrand when the bias is zero. -/
private lemma rho_zero_primitive_deriv (time point : ℝ) :
    HasDerivAt
      (fun point : ℝ => -Real.exp (-point) - point * Real.exp (-time))
      (Real.exp (-point) - Real.exp (-time)) point := by
  convert ((((hasDerivAt_id point).neg.exp).neg).sub
    ((hasDerivAt_id point).mul_const (Real.exp (-time)))) using 1 <;>
    first | rfl | (dsimp; ring)

/-- Evaluate the stroke integral at zero bias, for every real endpoint. -/
private lemma rho_strokeL_zero (time : ℝ) :
    strokeL 0 time = 1 - Real.exp (-time) - time * Real.exp (-time) := by
  have hint : IntervalIntegrable
      (fun point : ℝ => Real.exp (-point) - Real.exp (-time)) volume 0 time := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun point _ => rho_zero_primitive_deriv time point) hint
  calc
    strokeL 0 time =
        ∫ point in (0 : ℝ)..time, Real.exp (-point) - Real.exp (-time) := by
      unfold strokeL
      apply intervalIntegral.integral_congr
      intro point hpoint
      simpa only [add_zero, one_mul, zero_mul, neg_zero, Real.exp_zero, mul_one]
        using rho_integrand_split 0 time point
    _ = (-Real.exp (-time) - time * Real.exp (-time)) -
        (-Real.exp (-(0 : ℝ)) - 0 * Real.exp (-time)) := hintegral
    _ = 1 - Real.exp (-time) - time * Real.exp (-time) := by
      norm_num <;> ring

/-- An antiderivative for the split integrand at nonzero bias. -/
private lemma rho_nonzero_primitive_deriv (bias time point : ℝ)
    (hbias : bias ≠ 0) (hrate : 1 + bias ≠ 0) :
    HasDerivAt
      (fun point : ℝ =>
        -Real.exp (-((1 + bias) * point)) / (1 + bias) +
          Real.exp (-time) * Real.exp (-(bias * point)) / bias)
      (Real.exp (-((1 + bias) * point)) -
        Real.exp (-time) * Real.exp (-(bias * point))) point := by
  have hfirst :=
    (((hasDerivAt_id point).const_mul (1 + bias)).neg.exp).neg.div_const
      (1 + bias)
  have hsecond :=
    ((((hasDerivAt_id point).const_mul bias).neg.exp).const_mul
      (Real.exp (-time))).div_const bias
  convert hfirst.add hsecond using 1 <;>
    first | rfl | (dsimp; field_simp [hbias, hrate] <;> ring)

/-- Evaluate the stroke integral when both relevant rates are nonzero. -/
private lemma rho_strokeL_nonzero (bias time : ℝ)
    (hbias : bias ≠ 0) (hrate : 1 + bias ≠ 0) :
    strokeL bias time =
      (1 - Real.exp (-((1 + bias) * time))) / (1 + bias) -
        (Real.exp (-time) - Real.exp (-((1 + bias) * time))) / bias := by
  have hint : IntervalIntegrable
      (fun point : ℝ => Real.exp (-((1 + bias) * point)) -
        Real.exp (-time) * Real.exp (-(bias * point))) volume 0 time := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun point _ => rho_nonzero_primitive_deriv bias time point hbias hrate) hint
  have hproduct :
      Real.exp (-time) * Real.exp (-(bias * time)) =
        Real.exp (-((1 + bias) * time)) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  calc
    strokeL bias time =
        ∫ point in (0 : ℝ)..time,
          Real.exp (-((1 + bias) * point)) -
            Real.exp (-time) * Real.exp (-(bias * point)) := by
      unfold strokeL
      apply intervalIntegral.integral_congr
      intro point hpoint
      exact rho_integrand_split bias time point
    _ = (-Real.exp (-((1 + bias) * time)) / (1 + bias) +
          Real.exp (-time) * Real.exp (-(bias * time)) / bias) -
        (-Real.exp (-((1 + bias) * 0)) / (1 + bias) +
          Real.exp (-time) * Real.exp (-(bias * 0)) / bias) := hintegral
    _ = (1 - Real.exp (-((1 + bias) * time))) / (1 + bias) -
        (Real.exp (-time) - Real.exp (-((1 + bias) * time))) / bias := by
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [hproduct]
      ring

/-- The two evaluations of the integral give the stated closed form of `P`. -/
private lemma rho_strokeP_closed (bias time : ℝ) (hbias : 0 ≤ bias) :
    strokeP bias time =
      if bias = 0 then 1 - (1 + time) * Real.exp (-time) else
        1 - Real.exp (-((1 + bias) * time)) -
          (Real.exp (-time) - Real.exp (-((1 + bias) * time))) / bias := by
  by_cases hzero : bias = 0
  · subst bias
    simp [strokeP, strokeC, rho_strokeL_zero] <;> ring
  · have hrate : 1 + bias ≠ 0 := ne_of_gt (by linarith)
    rw [ite_eq_right hzero, strokeP, rho_strokeL_nonzero bias time hzero hrate]
    unfold strokeC
    field_simp [hzero, hrate] <;> ring

/-- The closed forms make the dependence of `L` on its endpoint continuous. -/
private lemma rho_strokeL_continuous (bias : ℝ) (hbias : 0 ≤ bias) :
    Continuous (strokeL bias) := by
  by_cases hzero : bias = 0
  · subst bias
    have hform :
        strokeL 0 = fun time : ℝ =>
          1 - Real.exp (-time) - time * Real.exp (-time) :=
      funext rho_strokeL_zero
    rw [hform]
    fun_prop
  · have hrate : 1 + bias ≠ 0 := ne_of_gt (by linarith)
    have hform :
        strokeL bias = fun time : ℝ =>
          (1 - Real.exp (-((1 + bias) * time))) / (1 + bias) -
            (Real.exp (-time) - Real.exp (-((1 + bias) * time))) / bias :=
      funext (fun time => rho_strokeL_nonzero bias time hzero hrate)
    rw [hform]
    fun_prop

/-- The function `P` is continuous because both of its summands are continuous. -/
private lemma rho_strokeP_continuous (bias : ℝ) (hbias : 0 ≤ bias) :
    Continuous (strokeP bias) := by
  have hcontinuousC : Continuous (strokeC bias) := by
    unfold strokeC
    fun_prop
  change Continuous (fun time : ℝ => strokeC bias time + strokeL bias time)
  exact hcontinuousC.add (rho_strokeL_continuous bias hbias)

/-- The single-stroke conversion probability is nonnegative at nonnegative times. -/
private lemma rho_strokeQ_nonneg (time : ℝ) (htime : 0 ≤ time) :
    0 ≤ strokeQ time := by
  unfold strokeQ
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

/-- The elementary exponential inequality bounds conversion by elapsed time. -/
private lemma rho_strokeQ_le_time (time : ℝ) :
    strokeQ time ≤ time := by
  unfold strokeQ
  linarith [Real.add_one_le_exp (-time)]

/-- The integral defining `L` is nonnegative at nonnegative endpoints. -/
private lemma rho_strokeL_nonneg (bias time : ℝ) (htime : 0 ≤ time) :
    0 ≤ strokeL bias time := by
  unfold strokeL
  apply intervalIntegral.integral_nonneg htime
  intro point hpoint
  exact mul_nonneg (Real.exp_pos _).le
    (rho_strokeQ_nonneg (time - point) (sub_nonneg.mpr hpoint.2))

/-- The integrand defining `L` is strictly positive inside a positive stroke. -/
private lemma rho_strokeL_pos (bias time : ℝ) (htime : 0 < time) :
    0 < strokeL bias time := by
  have hint : IntervalIntegrable
      (fun point : ℝ => Real.exp (-((1 + bias) * point)) * strokeQ (time - point))
      volume 0 time := by
    apply Continuous.intervalIntegrable
    unfold strokeQ
    fun_prop
  unfold strokeL
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hint
  all_goals
    first
    | exact htime
    | intro point hpoint
      apply mul_pos (Real.exp_pos _)
      unfold strokeQ
      apply sub_pos.mpr
      exact Real.exp_lt_one_iff.mpr (by linarith [hpoint.2])

/-- Both contributions to `P` are nonnegative for nonnegative bias and time. -/
private lemma rho_strokeP_nonneg (bias time : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) :
    0 ≤ strokeP bias time := by
  have hrate : 0 < 1 + bias := by linarith
  have hnonnegC : 0 ≤ strokeC bias time := by
    unfold strokeC
    apply mul_nonneg (div_nonneg hbias hrate.le)
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hrate.le htime)
  exact add_nonneg hnonnegC (rho_strokeL_nonneg bias time htime)

/-- Adding the nonnegative direct contribution can only increase `L`. -/
private lemma rho_strokeL_le_P (bias time : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) :
    strokeL bias time ≤ strokeP bias time := by
  have hrate : 0 < 1 + bias := by linarith
  have hnonnegC : 0 ≤ strokeC bias time := by
    unfold strokeC
    apply mul_nonneg (div_nonneg hbias hrate.le)
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hrate.le htime)
  unfold strokeP
  linarith

/-- The return factor is positive whenever the waiting time is positive. -/
private lemma rho_return_factor_pos (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) (hwait : 0 < wait) :
    0 < 1 - (1 - strokeP bias time) * Real.exp (-((1 + bias) * wait)) := by
  have hrate : 0 < 1 + bias := by linarith
  have hdecay : Real.exp (-((1 + bias) * wait)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hrate hwait])
  have hproduct :
      0 ≤ strokeP bias time * Real.exp (-((1 + bias) * wait)) :=
    mul_nonneg (rho_strokeP_nonneg bias time hbias htime) (Real.exp_pos _).le
  nlinarith only [hdecay, hproduct]

/-- Every factor in the cycle-rate denominator is positive in the open quadrant. -/
private lemma rho_cycle_den_pos (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    0 < (1 + bias) *
      (1 - (1 - strokeP bias time) * Real.exp (-((1 + bias) * wait))) *
      (time + wait) := by
  exact mul_pos
    (mul_pos (by linarith)
      (rho_return_factor_pos bias time wait hbias htime.le hwait))
    (add_pos htime hwait)

/-- The numerator and denominator of a positive-duration cycle are positive. -/
private lemma rho_cycle_pos (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    0 < cycleRate bias time wait := by
  have hrate : 0 < 1 + bias := by linarith
  have hreturn : 0 < 1 - Real.exp (-((1 + bias) * wait)) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact neg_neg_of_pos (mul_pos hrate hwait)
  unfold cycleRate
  exact div_pos (mul_pos (rho_strokeL_pos bias time htime) hreturn)
    (rho_cycle_den_pos bias time wait hbias htime hwait)

/-- The cycle rate is continuous on the positive quadrant. -/
private lemma rho_cycle_continuousOn (bias : ℝ) (hbias : 0 ≤ bias) :
    ContinuousOn (fun point : ℝ × ℝ => cycleRate bias point.1 point.2)
      (Ioi 0 ×ˢ Ioi 0) := by
  have hcontinuousL :
      Continuous (fun point : ℝ × ℝ => strokeL bias point.1) :=
    (rho_strokeL_continuous bias hbias).comp continuous_fst
  have hcontinuousP :
      Continuous (fun point : ℝ × ℝ => strokeP bias point.1) :=
    (rho_strokeP_continuous bias hbias).comp continuous_fst
  have hnum : Continuous (fun point : ℝ × ℝ =>
      strokeL bias point.1 * (1 - Real.exp (-((1 + bias) * point.2)))) := by
    fun_prop
  have hden : Continuous (fun point : ℝ × ℝ =>
      (1 + bias) *
        (1 - (1 - strokeP bias point.1) * Real.exp (-((1 + bias) * point.2))) *
        (point.1 + point.2)) := by
    fun_prop
  unfold cycleRate
  apply hnum.continuousOn.div hden.continuousOn
  intro point hpoint
  exact ne_of_gt
    (rho_cycle_den_pos bias point.1 point.2 hbias hpoint.1 hpoint.2)

/-- Bounding the integrand by one bounds `L` by the stroke duration. -/
private lemma rho_strokeL_le_time (bias time : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) :
    strokeL bias time ≤ time := by
  have hint : IntervalIntegrable
      (fun point : ℝ => Real.exp (-((1 + bias) * point)) * strokeQ (time - point))
      volume 0 time := by
    apply Continuous.intervalIntegrable
    unfold strokeQ
    fun_prop
  have hbound :
      (∫ point in (0 : ℝ)..time,
        Real.exp (-((1 + bias) * point)) * strokeQ (time - point)) ≤
      ∫ point in (0 : ℝ)..time, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on htime hint
      (continuous_const.intervalIntegrable 0 time)
    intro point hpoint
    have hnonnegQ : 0 ≤ strokeQ (time - point) :=
      rho_strokeQ_nonneg (time - point) (sub_nonneg.mpr hpoint.2)
    have hupperQ : strokeQ (time - point) ≤ 1 := by
      unfold strokeQ
      linarith [Real.exp_pos (-(time - point))]
    have hupperExp : Real.exp (-((1 + bias) * point)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (mul_nonneg (by linarith) hpoint.1)
    calc
      _ ≤ 1 * strokeQ (time - point) :=
        mul_le_mul_of_nonneg_right hupperExp hnonnegQ
      _ ≤ 1 := by simpa only [one_mul] using hupperQ
  simpa only [strokeL, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] using hbound

/-- Integrating the remaining duration gives the triangular area. -/
private lemma rho_integral_remaining_time (time : ℝ) :
    (∫ point in (0 : ℝ)..time, time - point) = time ^ 2 / 2 := by
  have hderiv (point : ℝ) :
      HasDerivAt (fun point : ℝ => time * point - point ^ 2 / 2)
        (time - point) point := by
    convert (((hasDerivAt_id point).const_mul time).sub
      (((hasDerivAt_id point).pow 2).div_const 2)) using 1 <;>
      first | rfl | (dsimp; ring)
  have hint : IntervalIntegrable (fun point : ℝ => time - point)
      volume 0 time := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun point _ => hderiv point) hint
  calc
    (∫ point in (0 : ℝ)..time, time - point) =
        (time * time - time ^ 2 / 2) - (time * 0 - (0 : ℝ) ^ 2 / 2) :=
      hintegral
    _ = time ^ 2 / 2 := by ring

/-- Bounding the integrand by the remaining time gives quadratic small-time decay. -/
private lemma rho_strokeL_le_quadratic (bias time : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) :
    strokeL bias time ≤ time ^ 2 / 2 := by
  have hint : IntervalIntegrable
      (fun point : ℝ => Real.exp (-((1 + bias) * point)) * strokeQ (time - point))
      volume 0 time := by
    apply Continuous.intervalIntegrable
    unfold strokeQ
    fun_prop
  have hlinear : IntervalIntegrable (fun point : ℝ => time - point)
      volume 0 time := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    strokeL bias time ≤ ∫ point in (0 : ℝ)..time, time - point := by
      unfold strokeL
      apply intervalIntegral.integral_mono_on htime hint hlinear
      intro point hpoint
      have hnonnegQ : 0 ≤ strokeQ (time - point) :=
        rho_strokeQ_nonneg (time - point) (sub_nonneg.mpr hpoint.2)
      have hupperExp : Real.exp (-((1 + bias) * point)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact neg_nonpos.mpr (mul_nonneg (by linarith) hpoint.1)
      calc
        _ ≤ 1 * strokeQ (time - point) :=
          mul_le_mul_of_nonneg_right hupperExp hnonnegQ
        _ ≤ time - point := by
          simpa only [one_mul] using rho_strokeQ_le_time (time - point)
    _ = time ^ 2 / 2 := rho_integral_remaining_time time

/-- The closed forms bound the stroke integral uniformly by the inverse total rate. -/
private lemma rho_strokeL_le_inverse_rate (bias time : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) :
    strokeL bias time ≤ 1 / (1 + bias) := by
  by_cases hzero : bias = 0
  · subst bias
    rw [rho_strokeL_zero]
    norm_num only [add_zero, div_one]
    have hproduct : 0 ≤ time * Real.exp (-time) :=
      mul_nonneg htime (Real.exp_pos _).le
    linarith [Real.exp_pos (-time)]
  · have hrate : 0 < 1 + bias := by linarith
    rw [rho_strokeL_nonzero bias time hzero (ne_of_gt hrate)]
    have hdiff :
        0 ≤ Real.exp (-time) - Real.exp (-((1 + bias) * time)) := by
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hbias htime]
    have hquotient :
        0 ≤ (Real.exp (-time) - Real.exp (-((1 + bias) * time))) / bias :=
      div_nonneg hdiff hbias
    have hfirst :
        (1 - Real.exp (-((1 + bias) * time))) / (1 + bias) ≤
          1 / (1 + bias) :=
      div_le_div_of_nonneg_right
        (by linarith [Real.exp_pos (-((1 + bias) * time))]) hrate.le
    linarith

/-- Dropping the return fraction gives a useful upper envelope for the cycle rate. -/
private lemma rho_cycle_le_envelope (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    cycleRate bias time wait ≤ strokeL bias time / ((1 + bias) * (time + wait)) := by
  have hrate : 0 < 1 + bias := by linarith
  have hsum : 0 < time + wait := add_pos htime hwait
  have hnonnegL := rho_strokeL_nonneg bias time htime.le
  have hproduct :
      0 ≤ strokeP bias time * Real.exp (-((1 + bias) * wait)) :=
    mul_nonneg (rho_strokeP_nonneg bias time hbias htime.le) (Real.exp_pos _).le
  have hcompare :
      1 - Real.exp (-((1 + bias) * wait)) ≤
        1 - (1 - strokeP bias time) * Real.exp (-((1 + bias) * wait)) := by
    nlinarith only [hproduct]
  unfold cycleRate
  apply (div_le_div_iff₀
    (rho_cycle_den_pos bias time wait hbias htime hwait)
    (mul_pos hrate hsum)).2
  have hweighted := mul_le_mul_of_nonneg_left hcompare
    (mul_nonneg hnonnegL (mul_pos hrate hsum).le)
  nlinarith only [hweighted]

/-- Positive waiting time makes the upper cap strict, even using only `L ≤ time`. -/
private lemma rho_cycle_lt_cap (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    cycleRate bias time wait < 1 / (1 + bias) := by
  have hrate : 0 < 1 + bias := by linarith
  apply lt_of_le_of_lt (rho_cycle_le_envelope bias time wait hbias htime hwait)
  apply (div_lt_div_iff₀ (mul_pos hrate (add_pos htime hwait)) hrate).2
  have hweighted := mul_le_mul_of_nonneg_left
    (rho_strokeL_le_time bias time hbias htime.le) hrate.le
  have hpositive := mul_pos hrate hwait
  nlinarith only [hweighted, hpositive]

/-- The cycle rate vanishes uniformly as the active stroke duration tends to zero. -/
private lemma rho_cycle_le_small_time (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    cycleRate bias time wait ≤ time / (2 * (1 + bias)) := by
  have hrate : 0 < 1 + bias := by linarith
  have hquadratic : 2 * strokeL bias time ≤ time ^ 2 := by
    linarith [rho_strokeL_le_quadratic bias time hbias htime.le]
  apply le_trans (rho_cycle_le_envelope bias time wait hbias htime hwait)
  apply (div_le_div_iff₀ (mul_pos hrate (add_pos htime hwait))
    (mul_pos (by norm_num) hrate)).2
  have hweighted := mul_le_mul_of_nonneg_left hquadratic hrate.le
  have hpositive := mul_nonneg (mul_nonneg hrate.le htime.le) hwait.le
  nlinarith only [hweighted, hpositive]

/-- The cycle rate vanishes uniformly as the total cycle duration tends to infinity. -/
private lemma rho_cycle_le_large_time (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    cycleRate bias time wait ≤ 1 / ((1 + bias) ^ 2 * (time + wait)) := by
  have hrate : 0 < 1 + bias := by linarith
  have hsum : 0 < time + wait := add_pos htime hwait
  calc
    cycleRate bias time wait ≤
        strokeL bias time / ((1 + bias) * (time + wait)) :=
      rho_cycle_le_envelope bias time wait hbias htime hwait
    _ ≤ (1 / (1 + bias)) / ((1 + bias) * (time + wait)) :=
      div_le_div_of_nonneg_right
        (rho_strokeL_le_inverse_rate bias time hbias htime.le)
        (mul_pos hrate hsum).le
    _ = 1 / ((1 + bias) ^ 2 * (time + wait)) := by
      rw [div_div]
      congr 1 <;> ring

/-- The return factor dominates the surviving contribution from `L`. -/
private lemma rho_return_factor_ge_L (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 ≤ time) (hwait : 0 ≤ wait) :
    strokeL bias time * Real.exp (-((1 + bias) * wait)) ≤
      1 - (1 - strokeP bias time) * Real.exp (-((1 + bias) * wait)) := by
  have hdecay : Real.exp (-((1 + bias) * wait)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (by linarith) hwait)
  have hweighted := mul_le_mul_of_nonneg_right
    (rho_strokeL_le_P bias time hbias htime) (Real.exp_pos (-((1 + bias) * wait))).le
  nlinarith only [hdecay, hweighted]

/-- A lower bound on the return factor gives an upper envelope linear in waiting time. -/
private lemma rho_cycle_le_wait_envelope (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    cycleRate bias time wait ≤
      wait / (Real.exp (-((1 + bias) * wait)) * (time + wait)) := by
  have hrate : 0 < 1 + bias := by linarith
  have hsum : 0 < time + wait := add_pos htime hwait
  have hdecay : 0 < Real.exp (-((1 + bias) * wait)) := Real.exp_pos _
  have hreturn :
      1 - Real.exp (-((1 + bias) * wait)) ≤ (1 + bias) * wait := by
    linarith [Real.add_one_le_exp (-((1 + bias) * wait))]
  have hnum := mul_le_mul_of_nonneg_left hreturn
    (rho_strokeL_nonneg bias time htime.le)
  have hnumWeighted := mul_le_mul_of_nonneg_right hnum (mul_pos hdecay hsum).le
  have hdenWeighted := mul_le_mul_of_nonneg_left
    (rho_return_factor_ge_L bias time wait hbias htime.le hwait.le)
    (mul_nonneg hwait.le (mul_pos hrate hsum).le)
  unfold cycleRate
  apply (div_le_div_iff₀
    (rho_cycle_den_pos bias time wait hbias htime hwait)
    (mul_pos hdecay hsum)).2
  nlinarith only [hnumWeighted, hdenWeighted]

/-- Rewriting the decay factor yields the small-wait estimate used for compactness. -/
private lemma rho_cycle_le_small_wait (bias time wait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait) :
    cycleRate bias time wait ≤ wait * Real.exp ((1 + bias) * wait) / time := by
  have hsum : 0 < time + wait := add_pos htime hwait
  calc
    cycleRate bias time wait ≤
        wait / (Real.exp (-((1 + bias) * wait)) * (time + wait)) :=
      rho_cycle_le_wait_envelope bias time wait hbias htime hwait
    _ = wait * Real.exp ((1 + bias) * wait) / (time + wait) := by
      rw [Real.exp_neg]
      field_simp [ne_of_gt hsum, Real.exp_ne_zero] <;> ring
    _ ≤ wait * Real.exp ((1 + bias) * wait) / time :=
      div_le_div_of_nonneg_left
        (mul_nonneg hwait.le (Real.exp_pos _).le)
        htime (by linarith)

/-- The small-wait bound is uniform when active durations stay above a positive cutoff. -/
private lemma rho_cycle_le_small_wait_box
    (bias time wait lowerTime lowerWait : ℝ)
    (hbias : 0 ≤ bias) (htime : 0 < time) (hwait : 0 < wait)
    (hlowerTime : 0 < lowerTime) (htimeBound : lowerTime ≤ time)
    (hwaitBound : wait ≤ lowerWait) (hlowerWaitOne : lowerWait ≤ 1) :
    cycleRate bias time wait ≤ lowerWait * Real.exp (1 + bias) / lowerTime := by
  have hrate : 0 < 1 + bias := by linarith
  have hwaitOne : wait ≤ 1 := le_trans hwaitBound hlowerWaitOne
  have hlowerWait : 0 ≤ lowerWait := le_trans hwait.le hwaitBound
  have hexp :
      Real.exp ((1 + bias) * wait) ≤ Real.exp (1 + bias) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hrate.le (sub_nonneg.mpr hwaitOne)]
  have hnum :
      wait * Real.exp ((1 + bias) * wait) ≤ lowerWait * Real.exp (1 + bias) :=
    mul_le_mul hwaitBound hexp (Real.exp_pos _).le hlowerWait
  calc
    cycleRate bias time wait ≤ wait * Real.exp ((1 + bias) * wait) / time :=
      rho_cycle_le_small_wait bias time wait hbias htime hwait
    _ ≤ lowerWait * Real.exp (1 + bias) / time :=
      div_le_div_of_nonneg_right hnum htime.le
    _ ≤ lowerWait * Real.exp (1 + bias) / lowerTime :=
      div_le_div_of_nonneg_left
        (mul_nonneg hlowerWait (Real.exp_pos _).le) hlowerTime htimeBound

/-- Choose a positive active-duration cutoff whose small-time envelope is below a level. -/
private lemma rho_time_cutoff (bias level : ℝ)
    (hbias : 0 ≤ bias) (hlevel : 0 < level) :
    ∃ lowerTime, 0 < lowerTime ∧ lowerTime ≤ 1 ∧
      lowerTime / (2 * (1 + bias)) < level := by
  have hrate : 0 < 1 + bias := by linarith
  have hthreshold : 0 < min (1 : ℝ) ((2 * (1 + bias)) * level) :=
    lt_min zero_lt_one (mul_pos (mul_pos (by norm_num) hrate) hlevel)
  obtain ⟨lowerTime, hlowerTime, hsmall⟩ := exists_between hthreshold
  have hproduct : lowerTime < (2 * (1 + bias)) * level :=
    lt_of_lt_of_le hsmall (min_le_right _ _)
  refine ⟨lowerTime, hlowerTime,
    (lt_of_lt_of_le hsmall (min_le_left _ _)).le, ?_⟩
  apply (div_lt_iff₀ (mul_pos (by norm_num) hrate)).2
  nlinarith only [hproduct]

/-- Choose an upper-duration cutoff whose large-time envelope is below a positive level. -/
private lemma rho_upper_cutoff (bias level : ℝ)
    (hbias : 0 ≤ bias) (hlevel : 0 < level) :
    ∃ upper, 1 ≤ upper ∧ 1 / ((1 + bias) ^ 2 * upper) < level := by
  have hrate : 0 < 1 + bias := by linarith
  obtain ⟨upper, hupper⟩ :=
    exists_gt (max (1 : ℝ) (1 / ((1 + bias) ^ 2 * level)))
  have hupperOne : 1 < upper :=
    lt_of_le_of_lt (le_max_left _ _) hupper
  have hbound : 1 / ((1 + bias) ^ 2 * level) < upper :=
    lt_of_le_of_lt (le_max_right _ _) hupper
  have hcross : 1 < upper * ((1 + bias) ^ 2 * level) :=
    (div_lt_iff₀ (mul_pos (pow_pos hrate 2) hlevel)).1 hbound
  refine ⟨upper, hupperOne.le, ?_⟩
  apply (div_lt_iff₀
    (mul_pos (pow_pos hrate 2) (lt_trans zero_lt_one hupperOne))).2
  nlinarith only [hcross]

/-- Choose a positive waiting-duration cutoff for a fixed positive active cutoff. -/
private lemma rho_wait_cutoff (bias level lowerTime : ℝ)
    (hlevel : 0 < level) (hlowerTime : 0 < lowerTime) :
    ∃ lowerWait, 0 < lowerWait ∧ lowerWait ≤ 1 ∧
      lowerWait * Real.exp (1 + bias) / lowerTime < level := by
  have hthreshold :
      0 < min (1 : ℝ) (level * lowerTime / Real.exp (1 + bias)) :=
    lt_min zero_lt_one
      (div_pos (mul_pos hlevel hlowerTime) (Real.exp_pos _))
  obtain ⟨lowerWait, hlowerWait, hsmall⟩ := exists_between hthreshold
  have hproduct : lowerWait < level * lowerTime / Real.exp (1 + bias) :=
    lt_of_lt_of_le hsmall (min_le_right _ _)
  refine ⟨lowerWait, hlowerWait,
    (lt_of_lt_of_le hsmall (min_le_left _ _)).le, ?_⟩
  apply (div_lt_iff₀ hlowerTime).2
  exact (lt_div_iff₀ (Real.exp_pos (1 + bias))).1 hproduct

/-- The three boundary estimates put every point outside the rectangle below the level. -/
private lemma rho_below_outside
    (bias level lowerTime lowerWait upper time wait : ℝ)
    (hbias : 0 ≤ bias) (hlowerTime : 0 < lowerTime)
    (hlowerWaitOne : lowerWait ≤ 1) (hupper : 0 < upper)
    (htime : 0 < time) (hwait : 0 < wait)
    (hsmallTime : lowerTime / (2 * (1 + bias)) < level)
    (hsmallWait : lowerWait * Real.exp (1 + bias) / lowerTime < level)
    (hlarge : 1 / ((1 + bias) ^ 2 * upper) < level)
    (houtside : time < lowerTime ∨ wait < lowerWait ∨ upper < time ∨ upper < wait) :
    cycleRate bias time wait < level := by
  have hrate : 0 < 1 + bias := by linarith
  have hlargeBound (hsum : upper ≤ time + wait) :
      cycleRate bias time wait < level := by
    have hcompare :
        1 / ((1 + bias) ^ 2 * (time + wait)) ≤
          1 / ((1 + bias) ^ 2 * upper) :=
      div_le_div_of_nonneg_left zero_le_one
        (mul_pos (pow_pos hrate 2) hupper)
        (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    exact lt_of_le_of_lt
      ((rho_cycle_le_large_time bias time wait hbias htime hwait).trans hcompare)
      hlarge
  by_cases htimeSmall : time < lowerTime
  · have hcompare : time / (2 * (1 + bias)) ≤ lowerTime / (2 * (1 + bias)) :=
      div_le_div_of_nonneg_right htimeSmall.le
        (mul_pos (by norm_num) hrate).le
    exact lt_of_le_of_lt
      ((rho_cycle_le_small_time bias time wait hbias htime hwait).trans hcompare)
      hsmallTime
  have htimeBound : lowerTime ≤ time := le_of_not_gt htimeSmall
  rcases houtside with hbad | hwaitSmall | htimeLarge | hwaitLarge
  · exact (htimeSmall hbad).elim
  · exact lt_of_le_of_lt
      (rho_cycle_le_small_wait_box bias time wait lowerTime lowerWait
        hbias htime hwait hlowerTime htimeBound hwaitSmall.le hlowerWaitOne)
      hsmallWait
  · exact hlargeBound (by linarith)
  · exact hlargeBound (by linarith)

/-- A compact rectangle containing the reference cycle captures the global maximum. -/
private lemma rho_maximum_of_rectangle (bias lowerTime lowerWait upper : ℝ)
    (hbias : 0 ≤ bias) (hlowerTime : 0 < lowerTime) (hlowerWait : 0 < lowerWait)
    (hlowerTimeOne : lowerTime ≤ 1) (hlowerWaitOne : lowerWait ≤ 1)
    (hupperOne : 1 ≤ upper)
    (houtside : ∀ time wait, 0 < time → 0 < wait →
      (time < lowerTime ∨ wait < lowerWait ∨ upper < time ∨ upper < wait) →
      cycleRate bias time wait < cycleRate bias 1 1) :
    ∃ time wait, 0 < time ∧ 0 < wait ∧ 0 < cycleRate bias time wait ∧
      ∀ otherTime otherWait, 0 < otherTime → 0 < otherWait →
        cycleRate bias otherTime otherWait ≤ cycleRate bias time wait := by
  let rectangle : Set (ℝ × ℝ) := Icc lowerTime upper ×ˢ Icc lowerWait upper
  have hbase : ((1 : ℝ), (1 : ℝ)) ∈ rectangle :=
    ⟨⟨hlowerTimeOne, hupperOne⟩, ⟨hlowerWaitOne, hupperOne⟩⟩
  have hsubset : rectangle ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    intro point hpoint
    exact ⟨lt_of_lt_of_le hlowerTime hpoint.1.1,
      lt_of_lt_of_le hlowerWait hpoint.2.1⟩
  have hcompact : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  obtain ⟨point, hpoint, hmaximum⟩ := hcompact.exists_isMaxOn
    ⟨(1, 1), hbase⟩ ((rho_cycle_continuousOn bias hbias).mono hsubset)
  have hbasele : cycleRate bias 1 1 ≤ cycleRate bias point.1 point.2 := by
    exact hmaximum hbase
  refine ⟨point.1, point.2, (hsubset hpoint).1, (hsubset hpoint).2,
    lt_of_lt_of_le (rho_cycle_pos bias 1 1 hbias zero_lt_one zero_lt_one) hbasele, ?_⟩
  intro otherTime otherWait hotherTime hotherWait
  by_cases hinside : (otherTime, otherWait) ∈ rectangle
  · exact hmaximum hinside
  · have hfailure :
        otherTime < lowerTime ∨ otherWait < lowerWait ∨
          upper < otherTime ∨ upper < otherWait := by
      simp only [rectangle, mem_prod, mem_Icc, not_and_or, not_le] at hinside
      tauto
    exact (houtside otherTime otherWait hotherTime hotherWait hfailure).le.trans hbasele

/-- The boundary estimates and compactness give a positive global maximum. -/
private lemma rho_positive_maximum (bias : ℝ) (hbias : 0 ≤ bias) :
    ∃ time wait, 0 < time ∧ 0 < wait ∧ 0 < cycleRate bias time wait ∧
      ∀ otherTime otherWait, 0 < otherTime → 0 < otherWait →
        cycleRate bias otherTime otherWait ≤ cycleRate bias time wait := by
  have hlevel : 0 < cycleRate bias 1 1 :=
    rho_cycle_pos bias 1 1 hbias zero_lt_one zero_lt_one
  obtain ⟨lowerTime, hlowerTime, hlowerTimeOne, hsmallTime⟩ :=
    rho_time_cutoff bias (cycleRate bias 1 1) hbias hlevel
  obtain ⟨upper, hupperOne, hlarge⟩ :=
    rho_upper_cutoff bias (cycleRate bias 1 1) hbias hlevel
  obtain ⟨lowerWait, hlowerWait, hlowerWaitOne, hsmallWait⟩ :=
    rho_wait_cutoff bias (cycleRate bias 1 1) lowerTime hlevel hlowerTime
  apply rho_maximum_of_rectangle bias lowerTime lowerWait upper hbias
    hlowerTime hlowerWait hlowerTimeOne hlowerWaitOne hupperOne
  intro otherTime otherWait hotherTime hotherWait houtside
  exact rho_below_outside bias (cycleRate bias 1 1) lowerTime lowerWait upper
    otherTime otherWait hbias hlowerTime hlowerWaitOne
    (lt_of_lt_of_le zero_lt_one hupperOne)
    hotherTime hotherWait hsmallTime hsmallWait hlarge houtside

/-- **Equation (5.2)** for `b ≥ 0`. The explicit form of `P`, and the maximum `ρ(b)`: it is
attained at some `t, s > 0` and lies strictly between `0` and `1 / (1 + b)`. -/
theorem rho_attained_proof (b : ℝ) (hb : 0 ≤ b) :
    (∀ t, strokeP b t = if b = 0 then 1 - (1 + t) * Real.exp (-t) else
      1 - Real.exp (-((1 + b) * t)) - (Real.exp (-t) - Real.exp (-((1 + b) * t))) / b) ∧
    (∃ t s, 0 < t ∧ 0 < s ∧ cycleRate b t s = rho b ∧
      ∀ t' s', 0 < t' → 0 < s' → cycleRate b t' s' ≤ cycleRate b t s) ∧
    0 < rho b ∧ rho b < 1 / (1 + b) := by
  refine ⟨fun time => rho_strokeP_closed b time hb, ?_⟩
  obtain ⟨time, wait, htime, hwait, hpositive, hmaximum⟩ :=
    rho_positive_maximum b hb
  have hgreatest :
      IsGreatest
        {value : ℝ | ∃ time wait, 0 < time ∧ 0 < wait ∧
          value = cycleRate b time wait}
        (cycleRate b time wait) := by
    refine ⟨⟨time, wait, htime, hwait, rfl⟩, ?_⟩
    rintro value ⟨otherTime, otherWait, hotherTime, hotherWait, rfl⟩
    exact hmaximum otherTime otherWait hotherTime hotherWait
  have hrho : rho b = cycleRate b time wait := by
    simpa only [rho] using hgreatest.csSup_eq
  refine ⟨⟨time, wait, htime, hwait, hrho.symm, hmaximum⟩, ?_, ?_⟩
  · rw [hrho]
    exact hpositive
  · rw [hrho]
    exact rho_cycle_lt_cap b time wait hb htime hwait

end NoPumping
