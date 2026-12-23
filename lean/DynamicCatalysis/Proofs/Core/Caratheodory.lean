-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import Mathlib

/-! # Integral equations: absolute continuity and derivatives almost everywhere -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

variable {T : ℝ}

lemma ae_ne (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]

lemma absCont_of_eq {x g : ℝ → ℝ} (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, g s) : AbsolutelyContinuousOnInterval x 0 T := by
  have h1 := hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => x 0) 0 T :=
    (LipschitzWith.const (x 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (h2.add h1).congr fun t ht => ?_
  rw [uIcc_of_le hT] at ht
  exact (h t ht).symm

lemma ae_hasDerivAt_of_eq {x g : ℝ → ℝ} (hT : 0 ≤ T) (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, g s) :
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt x (g t) t := by
  filter_upwards [hg.ae_hasDerivAt_integral] with t ht hmem
  have h1 := (ht (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hmem) 0 (by simp)).const_add (x 0)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with s hs using h s hs

/-- The increment of an absolutely continuous function is the integral of its derivative. -/
lemma integral_eq_of_ae {f m : ℝ → ℝ} (hT : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (h : ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt f (m t) t) : ∫ t in (0 : ℝ)..T, m t = f T - f 0 := by
  rw [← hf.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h, ae_ne T] with t ht hne hmem
  rw [uIoc_of_le hT] at hmem
  exact (ht ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩).deriv.symm

/-- A bound for the derivative almost everywhere bounds the increment. -/
lemma increment_le_of_ae {f m : ℝ → ℝ} (hT : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hm : IntervalIntegrable m volume 0 T)
    (h : ∀ᵐ t, t ∈ Ioo 0 T → ∀ d, HasDerivAt f d t → d ≤ m t) :
    f T - f 0 ≤ ∫ t in (0 : ℝ)..T, m t := by
  rw [← hf.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict hT hf.intervalIntegrable_deriv hm ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, hf.ae_differentiableAt, ae_ne T, ae_ne 0] with t ht hd hne hne0 hmem
  exact ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne⟩ _
    (hd (by rw [uIcc_of_le hT]; exact hmem)).hasDerivAt

lemma intervalIntegrable_of_bounded {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ t, |g t| ≤ B)
    (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := B) (by simp) hg.aestronglyMeasurable
    (Eventually.of_forall fun t => hB t)

/-- A periodic solution of `φ' = -z φ` with `z ≥ z₀ > 0` is zero. -/
lemma periodic_decay_eq_zero {φ z : ℝ → ℝ} (hT : 0 < T) (hφ : ContinuousOn φ (Icc 0 T))
    (hz : Measurable z) {B z₀ : ℝ} (hB : ∀ t, |z t| ≤ B) (hz₀ : 0 < z₀) (hz1 : ∀ t, z₀ ≤ z t)
    (h : ∀ t ∈ Icc 0 T, φ t = φ 0 + ∫ s in (0 : ℝ)..t, -(z s * φ s)) (hper : φ T = φ 0) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  have hφ' : ContinuousOn φ (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  have hg : IntervalIntegrable (fun s => -(z s * φ s)) volume 0 T :=
    ((intervalIntegrable_of_bounded hz hB 0 T).mul_continuousOn hφ').neg
  have hac := absCont_of_eq hT.le hg h
  have hd := ae_hasDerivAt_of_eq hT.le hg h
  have h2 := integral_eq_of_ae (m := fun t => -(z t * φ t) * φ t + φ t * -(z t * φ t)) hT.le
    (hac.mul hac) (by filter_upwards [hd] with t ht hmem using (ht hmem).mul (ht hmem))
  simp only [Pi.mul_apply, hper, sub_self] at h2
  have h3 : ∫ t in (0 : ℝ)..T, φ t ^ 2 ≤ 0 := by
    have hint : IntervalIntegrable (fun t => z t * φ t ^ 2) volume 0 T :=
      (intervalIntegrable_of_bounded hz hB 0 T).mul_continuousOn (hφ'.pow 2)
    have h4 : ∫ t in (0 : ℝ)..T, z t * φ t ^ 2 = 0 := by
      have : ∀ t, -(z t * φ t) * φ t + φ t * -(z t * φ t) = -2 * (z t * φ t ^ 2) := fun t => by ring
      simp only [this, intervalIntegral.integral_const_mul] at h2
      linarith
    have h5 : ∫ t in (0 : ℝ)..T, z₀ * φ t ^ 2 ≤ ∫ t in (0 : ℝ)..T, z t * φ t ^ 2 :=
      intervalIntegral.integral_mono_on hT.le
        ((continuousOn_const.mul (hφ'.pow 2)).intervalIntegrable) hint
        fun t _ => mul_le_mul_of_nonneg_right (hz1 t) (sq_nonneg _)
    rw [h4, intervalIntegral.integral_const_mul] at h5
    by_contra hcon
    have := mul_pos hz₀ (not_le.1 hcon)
    linarith
  intro t ht
  by_contra hne
  have hpos : 0 < ∫ t in (0 : ℝ)..T, φ t ^ 2 := by
    refine intervalIntegral.integral_pos hT (hφ.pow 2) (fun s _ => sq_nonneg _)
      ⟨t, ht, by positivity⟩
  linarith

end NoPumping
