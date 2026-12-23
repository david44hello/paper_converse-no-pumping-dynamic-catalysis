-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.Static

/-! # Section 5: averages over a periodic solution -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

lemma IsProtocol.component {r : ℝ → Rates} (hr : IsProtocol r) (i : Fin 4) :
    Measurable (fun t => r t i) ∧ ∃ B, ∀ t, |r t i| ≤ B := by
  obtain ⟨hm, B, hB⟩ := hr
  exact ⟨(measurable_pi_apply i).comp hm, B, fun t => hB t i⟩

/-- A bounded measurable rate times a continuous function is integrable. -/
lemma IsProtocol.integrable_mul {r : ℝ → Rates} (hr : IsProtocol r) (i : Fin 4) {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ → ℝ} (hz : ContinuousOn z (Icc 0 T)) :
    IntervalIntegrable (fun t => r t i * z t) volume 0 T := by
  obtain ⟨hm, B, hB⟩ := hr.component i
  exact (intervalIntegrable_of_bounded hm hB 0 T).mul_continuousOn (by rwa [uIcc_of_le hT])

section Solution

variable {a b T : ℝ} {r : ℝ → Rates} {x y : ℝ → ℝ}

lemma IsSolution.continuous_v (h : IsSolution a b r T x y) :
    ContinuousOn (fun t => 1 - x t - y t) (Icc 0 T) :=
  (continuousOn_const.sub h.continuous_x).sub h.continuous_y

lemma IsSolution.integrable_x (h : IsSolution a b r T x y) (hr : IsProtocol r) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => velocityX a (r t) (x t) (y t)) volume 0 T := by
  have h1 : IntervalIntegrable (fun t => a * (1 - x t - y t)) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact continuousOn_const.mul h.continuous_v)
  have h2 := hr.integrable_mul 0 hT h.continuous_x
  have h3 := hr.integrable_mul 2 hT h.continuous_x
  have h4 := hr.integrable_mul 3 hT h.continuous_y
  refine (((h1.sub (h2.add h3))).add h4).congr fun t _ => ?_
  simp only [velocityX, Rates.d, Rates.f, Rates.g, Pi.add_apply, Pi.sub_apply]; ring

lemma IsSolution.integrable_y (h : IsSolution a b r T x y) (hr : IsProtocol r) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => velocityY b (r t) (x t) (y t)) volume 0 T := by
  have h1 : IntervalIntegrable (fun t => b * (1 - x t - y t)) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact continuousOn_const.mul h.continuous_v)
  have h2 := hr.integrable_mul 2 hT h.continuous_x
  have h3 := hr.integrable_mul 1 hT h.continuous_y
  have h4 := hr.integrable_mul 3 hT h.continuous_y
  refine (((h1.add h2)).sub (h3.add h4)).congr fun t _ => ?_
  simp only [velocityY, Rates.e, Rates.f, Rates.g, Pi.add_apply, Pi.sub_apply]; ring

lemma IsSolution.integrable_turnover (h : IsSolution a b r T x y) (hr : IsProtocol r) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => turnover b (r t) (x t) (y t)) volume 0 T := by
  have h1 : IntervalIntegrable (fun t => b * (1 - x t - y t)) volume 0 T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT]; exact continuousOn_const.mul h.continuous_v)
  exact (hr.integrable_mul 1 hT h.continuous_y).sub h1

lemma IsSolution.integral_x (h : IsSolution a b r T x y) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, velocityX a (r t) (x t) (y t) = x T - x 0 := by
  have := h.equation_x T (right_mem_Icc.2 hT); linarith

lemma IsSolution.integral_y (h : IsSolution a b r T x y) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, velocityY b (r t) (x t) (y t) = y T - y 0 := by
  have := h.equation_y T (right_mem_Icc.2 hT); linarith

/-- Over a period one may add multiples of the velocities to the turnover. -/
lemma IsPeriodic.mean_add (h : IsPeriodic a b r T x y) (hr : IsProtocol r) (hT : 0 < T) (p q : ℝ) :
    meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, (turnover b (r t) (x t) (y t) +
      p * velocityX a (r t) (x t) (y t) + q * velocityY b (r t) (x t) (y t)) := by
  obtain ⟨hs, hx, hy⟩ := h
  have h1 := hs.integrable_x hr hT.le
  have h2 := hs.integrable_y hr hT.le
  have h3 := hs.integrable_turnover hr hT.le
  rw [intervalIntegral.integral_add (h3.add (h1.const_mul p)) (h2.const_mul q),
    intervalIntegral.integral_add h3 (h1.const_mul p), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hs.integral_x hT.le, hs.integral_y hT.le, hx, hy]
  simp [meanTurnover]

end Solution

theorem turnover_averages_proof (a b : ℝ) (r : ℝ → Rates) (hr : IsProtocol r) (T : ℝ) (hT : 0 < T)
    (x y : ℝ → ℝ) (hsol : IsPeriodic a b r T x y) :
    meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, ((r t).f * x t - (r t).g * y t) ∧
      meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, (a * (1 - x t - y t) - (r t).d * x t) := by
  constructor
  · rw [hsol.mean_add hr hT 0 1]
    congr 2; ext t; simp only [turnover, velocityX, velocityY]; ring
  · rw [hsol.mean_add hr hT 1 1]
    congr 2; ext t; simp only [turnover, velocityX, velocityY]; ring

/-- A pointwise bound for the turnover plus a multiple of `x'` and of `y'` bounds the mean turnover. -/
lemma IsPeriodic.mean_le {a b T U p q : ℝ} {r : ℝ → Rates} {x y : ℝ → ℝ} (h : IsPeriodic a b r T x y)
    (hr : IsProtocol r) (hT : 0 < T)
    (hU : ∀ t ∈ Icc 0 T, turnover b (r t) (x t) (y t) + p * velocityX a (r t) (x t) (y t) +
      q * velocityY b (r t) (x t) (y t) ≤ U) : meanTurnover b r T x y ≤ U := by
  have h1 := h.1.integrable_x hr hT.le
  have h2 := h.1.integrable_y hr hT.le
  have h3 := h.1.integrable_turnover hr hT.le
  have h4 := intervalIntegral.integral_mono_on hT.le ((h3.add (h1.const_mul p)).add (h2.const_mul q))
    (intervalIntegrable_const (c := U)) hU
  rw [h.mean_add hr hT p q, inv_mul_le_iff₀ hT]
  simpa using h4

end NoPumping
