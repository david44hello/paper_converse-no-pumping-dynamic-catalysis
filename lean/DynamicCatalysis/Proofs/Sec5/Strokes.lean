-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import Mathlib

/-! # Section 5: the ideal strokes, the functions `Q`, `c`, `L`, `P` and the bound `ρ` -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-! ## The integral of an exponential -/

/-- `∫₀ᵗ e^{-a s} ds`. -/
noncomputable def iexp (a t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (-(a * s))

lemma mul_iexp (a t : ℝ) : a * iexp a t = 1 - Real.exp (-(a * t)) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => -Real.exp (-(a * s))) (a * Real.exp (-(a * s))) s := by
    intro s _
    have h2 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) s := by
      simpa [neg_mul] using (hasDerivAt_id s).const_mul (-a)
    convert h2.exp.neg using 1; ring
  rw [iexp, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => a * Real.exp (-(a * s))).intervalIntegrable _ _)]
  simp; ring

lemma hasDerivAt_iexp (a t : ℝ) : HasDerivAt (iexp a) (Real.exp (-(a * t))) t :=
  ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(a * s))).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma iexp_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ iexp a t :=
  intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le

lemma iexp_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : iexp a t ≤ t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(a * s))).intervalIntegrable 0 t)
    (intervalIntegrable_const (c := (1 : ℝ))) fun s hs => by
      rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg ha hs.1]
  simpa [iexp] using h

lemma iexp_pos (a : ℝ) {t : ℝ} (ht : 0 < t) : 0 < iexp a t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(a * s))).intervalIntegrable 0 t)
    (fun _ _ => Real.exp_pos _) ht

/-! ## The four functions -/

/-- The coverage of `A*` after an ideal strong stroke from the empty surface, the derivative of `L`. -/
noncomputable def inflow (b t : ℝ) : ℝ := Real.exp (-t) * iexp b t

lemma strokeL_eq (b t : ℝ) : strokeL b t = iexp (1 + b) t - inflow b t := by
  have h1 : ∀ s, Real.exp (-((1 + b) * s)) * strokeQ (t - s) =
      Real.exp (-((1 + b) * s)) - Real.exp (-t) * Real.exp (-(b * s)) := by
    intro s
    rw [strokeQ, mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  unfold strokeL inflow iexp
  simp only [h1]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-((1 + b) * s))).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-t) * Real.exp (-(b * s))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

lemma exp_split (b t : ℝ) : Real.exp (-((1 + b) * t)) = Real.exp (-t) * Real.exp (-(b * t)) := by
  rw [← Real.exp_add]; congr 1; ring

lemma strokeQ_sub (b t : ℝ) : strokeQ t - (1 + b) * strokeL b t = inflow b t := by
  have h1 := mul_iexp (1 + b) t
  have h2 := mul_iexp b t
  rw [strokeL_eq, mul_sub, h1, exp_split, strokeQ]
  unfold inflow
  linear_combination Real.exp (-t) * h2

lemma strokeP_eq {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    1 - strokeP b t = Real.exp (-((1 + b) * t)) + inflow b t := by
  have h1 := strokeQ_sub b t
  have h2 := mul_iexp b t
  have hr : (1 + b) ≠ 0 := by positivity
  have h3 : (1 + b) * strokeC b t = b * (1 - Real.exp (-((1 + b) * t))) := by
    unfold strokeC; field_simp
  refine mul_left_cancel₀ hr ?_
  unfold strokeP
  have h4 : b * inflow b t = Real.exp (-t) * (1 - Real.exp (-(b * t))) := by
    unfold inflow; linear_combination Real.exp (-t) * h2
  have h5 := exp_split b t
  unfold strokeQ at h1
  linear_combination h1 - h3 - h4 - h5

lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (-(a * s))) (-(a * Real.exp (-(a * t)))) t := by
  have h2 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) t := by
    simpa [neg_mul] using (hasDerivAt_id t).const_mul (-a)
  convert h2.exp using 1; ring

lemma hasDerivAt_exp_neg (t : ℝ) : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using hasDerivAt_exp_neg_mul 1 t

lemma hasDerivAt_strokeL (b t : ℝ) : HasDerivAt (strokeL b) (inflow b t) t := by
  have h1 := (hasDerivAt_iexp (1 + b) t).sub ((hasDerivAt_exp_neg t).mul (hasDerivAt_iexp b t))
  have h2 : strokeL b = fun t => iexp (1 + b) t - Real.exp (-t) * iexp b t := by
    ext t; exact strokeL_eq b t
  rw [h2]
  convert h1 using 1
  rw [exp_split]; unfold inflow; ring

lemma hasDerivAt_strokeQ (t : ℝ) : HasDerivAt strokeQ (Real.exp (-t)) t := by
  have := (hasDerivAt_exp_neg t).const_sub 1
  rw [neg_neg] at this; exact this

lemma hasDerivAt_strokeC {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    HasDerivAt (strokeC b) (b * Real.exp (-((1 + b) * t))) t := by
  have hr : (1 + b) ≠ 0 := by positivity
  have h1 := ((hasDerivAt_exp_neg_mul (1 + b) t).const_sub 1).const_mul (b / (1 + b))
  exact HasDerivAt.congr_deriv (f := strokeC b) h1 (by field_simp)

lemma continuous_strokeL (b : ℝ) : Continuous (strokeL b) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_strokeL b t).continuousAt

lemma continuous_strokeC (b : ℝ) : Continuous (strokeC b) := by unfold strokeC; fun_prop

lemma continuous_strokeQ : Continuous strokeQ := by unfold strokeQ; fun_prop

lemma continuous_strokeP (b : ℝ) : Continuous (strokeP b) :=
  (continuous_strokeC b).add (continuous_strokeL b)

@[simp] lemma strokeQ_zero : strokeQ 0 = 0 := by simp [strokeQ]
@[simp] lemma strokeC_zero (b : ℝ) : strokeC b 0 = 0 := by simp [strokeC]
@[simp] lemma strokeL_zero (b : ℝ) : strokeL b 0 = 0 := by simp [strokeL]
@[simp] lemma strokeP_zero (b : ℝ) : strokeP b 0 = 0 := by simp [strokeP]

/-! ## Bounds -/

section Bounds

variable {b t : ℝ}

lemma inflow_nonneg (b : ℝ) (ht : 0 ≤ t) : 0 ≤ inflow b t :=
  mul_nonneg (Real.exp_pos _).le (iexp_nonneg b ht)

lemma inflow_le (hb : 0 ≤ b) (ht : 0 ≤ t) : inflow b t ≤ t * Real.exp (-t) := by
  rw [inflow, mul_comm]; exact mul_le_mul_of_nonneg_right (iexp_le hb ht) (Real.exp_pos _).le

lemma strokeQ_nonneg (ht : 0 ≤ t) : 0 ≤ strokeQ t := by
  have : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  unfold strokeQ; linarith

lemma strokeQ_le_one (t : ℝ) : strokeQ t ≤ 1 := by unfold strokeQ; linarith [Real.exp_pos (-t)]

lemma strokeQ_le (t : ℝ) : strokeQ t ≤ t := by unfold strokeQ; linarith [Real.add_one_le_exp (-t)]

lemma strokeL_nonneg (b : ℝ) (ht : 0 ≤ t) : 0 ≤ strokeL b t :=
  intervalIntegral.integral_nonneg ht fun s hs =>
    mul_nonneg (Real.exp_pos _).le (strokeQ_nonneg (by linarith [hs.2]))

lemma strokeL_pos (b : ℝ) (ht : 0 < t) : 0 < strokeL b t := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) ht
  · have := continuous_strokeQ
    exact (by fun_prop : Continuous fun s : ℝ =>
      Real.exp (-((1 + b) * s)) * strokeQ (t - s)).intervalIntegrable _ _
  · refine mul_pos (Real.exp_pos _) ?_
    have : Real.exp (-(t - s)) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs.2]
    unfold strokeQ; linarith

lemma strokeL_mul_le (b : ℝ) (ht : 0 ≤ t) : (1 + b) * strokeL b t ≤ strokeQ t := by
  linarith [strokeQ_sub b t, inflow_nonneg b ht]

lemma strokeL_le_Q (hb : 0 ≤ b) (ht : 0 ≤ t) : strokeL b t ≤ strokeQ t := by
  nlinarith [strokeL_mul_le b ht, mul_nonneg hb (strokeL_nonneg b ht)]

/-- `Q - L ≥ t e^{-t}`, by comparison with `b = 0`. -/
lemma le_strokeQ_sub_L (hb : 0 ≤ b) (ht : 0 ≤ t) : t * Real.exp (-t) ≤ strokeQ t - strokeL b t := by
  have hQ := continuous_strokeQ
  have h1 : strokeL b t ≤ strokeL 0 t := by
    refine intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous fun s : ℝ =>
        Real.exp (-((1 + b) * s)) * strokeQ (t - s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ =>
        Real.exp (-((1 + 0) * s)) * strokeQ (t - s)).intervalIntegrable _ _) fun s hs => ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (strokeQ_nonneg (by linarith [hs.2]))
    nlinarith [mul_nonneg hb hs.1]
  have h2 := strokeQ_sub 0 t
  have h3 : iexp 0 t = t := by simp [iexp]
  rw [inflow, h3] at h2
  linarith

lemma strokeC_nonneg (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ strokeC b t := by
  have : Real.exp (-((1 + b) * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hb ht]
  exact mul_nonneg (by positivity) (by linarith)

lemma strokeC_le (hb : 0 ≤ b) (t : ℝ) : strokeC b t ≤ b * t := by
  have h1 := Real.add_one_le_exp (-((1 + b) * t))
  have hr : 0 < 1 + b := by positivity
  have h2 : (1 + b) * strokeC b t = b * (1 - Real.exp (-((1 + b) * t))) := by
    unfold strokeC; field_simp
  have h3 : b * (1 - Real.exp (-((1 + b) * t))) ≤ b * ((1 + b) * t) :=
    mul_le_mul_of_nonneg_left (by linarith) hb
  exact le_of_mul_le_mul_left (by linarith) hr

lemma strokeP_nonneg (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ strokeP b t :=
  add_nonneg (strokeC_nonneg hb ht) (strokeL_nonneg b ht)

lemma strokeP_pos (hb : 0 ≤ b) (ht : 0 < t) : 0 < strokeP b t :=
  add_pos_of_nonneg_of_pos (strokeC_nonneg hb ht.le) (strokeL_pos b ht)

lemma strokeP_le_one (hb : 0 ≤ b) (ht : 0 ≤ t) : strokeP b t ≤ 1 := by
  linarith [strokeP_eq hb t, Real.exp_pos (-((1 + b) * t)), inflow_nonneg b ht]

end Bounds

/-! ## The weak stroke and the number `ρ` -/

/-- The fraction `1 - e^{-(1 + b) s}` of the way that a weak stroke of duration `s` goes. -/
noncomputable def weakPart (b s : ℝ) : ℝ := 1 - Real.exp (-((1 + b) * s))

lemma weakPart_nonneg {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) : 0 ≤ weakPart b s := by
  have : Real.exp (-((1 + b) * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hb hs]
  unfold weakPart; linarith

lemma weakPart_le_one (b s : ℝ) : weakPart b s ≤ 1 := by
  unfold weakPart; linarith [Real.exp_pos (-((1 + b) * s))]

lemma weakPart_le (b s : ℝ) : weakPart b s ≤ (1 + b) * s := by
  unfold weakPart; linarith [Real.add_one_le_exp (-((1 + b) * s))]

@[simp] lemma weakPart_zero (b : ℝ) : weakPart b 0 = 0 := by simp [weakPart]

lemma cycleRate_den_pos {b t s : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hs : 0 < s) :
    0 < 1 - (1 - strokeP b t) * Real.exp (-((1 + b) * s)) := by
  have h1 := weakPart_nonneg hb hs.le
  have h2 := mul_pos (strokeP_pos hb ht) (Real.exp_pos (-((1 + b) * s)))
  unfold weakPart at h1; linarith

lemma cycleRate_pos {b t s : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hs : 0 < s) : 0 < cycleRate b t s := by
  have h1 := cycleRate_den_pos hb ht hs
  have h2 : 0 < 1 - Real.exp (-((1 + b) * s)) := by
    have : Real.exp (-((1 + b) * s)) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [mul_nonneg hb hs.le]
    linarith
  have h3 := strokeL_pos b ht
  unfold cycleRate; positivity

lemma cycleRate_le_one {b t s : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hs : 0 < s) : cycleRate b t s ≤ 1 := by
  have h1 := cycleRate_den_pos hb ht hs
  unfold cycleRate
  rw [div_le_one (by positivity)]
  have h2 := weakPart_nonneg hb hs.le
  unfold weakPart at h2
  have h3 := mul_nonneg (strokeP_nonneg hb ht.le) (Real.exp_pos (-((1 + b) * s))).le
  have h4 : strokeL b t ≤ t := (strokeL_le_Q hb ht.le).trans (strokeQ_le t)
  calc strokeL b t * (1 - Real.exp (-((1 + b) * s)))
      ≤ t * (1 - (1 - strokeP b t) * Real.exp (-((1 + b) * s))) :=
        mul_le_mul h4 (by linarith) h2 ht.le
    _ ≤ (1 + b) * (1 - (1 - strokeP b t) * Real.exp (-((1 + b) * s))) * (t + s) := by
        nlinarith [mul_nonneg hb (mul_nonneg h1.le (add_pos ht hs).le), mul_nonneg h1.le hs.le]

lemma bddAbove_cycleRate {b : ℝ} (hb : 0 ≤ b) :
    BddAbove {J | ∃ t s, 0 < t ∧ 0 < s ∧ J = cycleRate b t s} :=
  ⟨1, by rintro _ ⟨t, s, ht, hs, rfl⟩; exact cycleRate_le_one hb ht hs⟩

lemma cycleRate_le_rho {b t s : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hs : 0 < s) : cycleRate b t s ≤ rho b :=
  le_csSup (bddAbove_cycleRate hb) ⟨t, s, ht, hs, rfl⟩

lemma rho_pos {b : ℝ} (hb : 0 ≤ b) : 0 < rho b :=
  (cycleRate_pos hb one_pos one_pos).trans_le (cycleRate_le_rho hb one_pos one_pos)

lemma rho_le_one {b : ℝ} (hb : 0 ≤ b) : rho b ≤ 1 :=
  csSup_le ⟨_, 1, 1, one_pos, one_pos, rfl⟩ (by
    rintro _ ⟨t, s, ht, hs, rfl⟩; exact cycleRate_le_one hb ht hs)

/-- The gain `u L(t)` of a cycle that starts with the vacancy `u`, against its duration. Here `s₁` is the
time that the weak stroke needs for the way back. -/
lemma cycle_gain {b t u s₁ : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u) (hDy : 0 < 1 - (1 + b) * u)
    (hs₁ : 0 ≤ s₁)
    (hback : (1 - (1 + b) * (u * (1 - strokeP b t))) * Real.exp (-((1 + b) * s₁)) = 1 - (1 + b) * u) :
    u * strokeL b t ≤ rho b * (t + s₁) := by
  have hrho := rho_pos hb
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp only [strokeL_zero, mul_zero]; positivity
  rcases eq_or_lt_of_le hu with rfl | hu0
  · simp only [zero_mul]; positivity
  have hr : 0 < 1 + b := by positivity
  have hP := strokeP_pos hb ht0
  have hs0 : 0 < s₁ := by
    rcases eq_or_lt_of_le hs₁ with h | h
    · exfalso
      rw [← h] at hback; simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hback
      have : (1 + b) * (u * strokeP b t) = 0 := by linarith
      have := mul_pos hr (mul_pos hu0 hP); linarith
    · exact h
  have h1 := cycleRate_le_rho hb ht0 hs0
  have hden := cycleRate_den_pos hb ht0 hs0
  set q := Real.exp (-((1 + b) * s₁)) with hq
  set P := strokeP b t with hPdef
  have h2 : cycleRate b t s₁ * (t + s₁) = u * strokeL b t := by
    have h3 : 1 - q = (1 + b) * (1 - (1 - P) * q) * u := by linear_combination -hback
    unfold cycleRate
    rw [← hq, ← hPdef, h3]
    field_simp
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

end NoPumping
