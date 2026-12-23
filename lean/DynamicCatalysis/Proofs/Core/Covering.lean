-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Brouwer
public import Mathlib

/-! # A continuous map close to the identity covers the centre of a ball -/

@[expose] public section

namespace NoPumping

open Metric Set Filter Topology

/-- Brouwer's theorem in the form that the synthesis needs: if `F` is continuous on the closed ball of
radius `r` around `a` and moves no point by more than `r / 2`, then `F z = a` for some `z` in it. -/
lemma exists_eq_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {r : ℝ} (hr : 0 < r) {F : E → E} (hF : ContinuousOn F (closedBall a r))
    (h : ∀ z ∈ closedBall a r, ‖F z - z‖ ≤ r / 2) : ∃ z ∈ closedBall a r, F z = a := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨a, mem_closedBall_self hr.le, Subsingleton.elim _ _⟩
  by_contra hcon
  push Not at hcon
  -- rescale: `f` on the unit ball has no zero and moves no point by more than `1/2`
  let f : E → E := fun x => r⁻¹ • (F (a + r • x) - a)
  have hmem : ∀ x : E, ‖x‖ ≤ 1 → a + r • x ∈ closedBall a r := fun x hx => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hf0 : ∀ x : E, ‖x‖ ≤ 1 → f x ≠ 0 := fun x hx h0 => by
    rw [smul_eq_zero] at h0
    exact hcon _ (hmem x hx) (sub_eq_zero.1 (h0.resolve_left (inv_ne_zero hr.ne')))
  have hfx : ∀ x : E, ‖x‖ ≤ 1 → ‖f x - x‖ ≤ 1 / 2 := fun x hx => by
    have h1 : f x - x = r⁻¹ • (F (a + r • x) - (a + r • x)) := by
      simp only [f, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    have := h _ (hmem x hx)
    linarith
  have hfc : ContinuousOn f (closedBall 0 1) := by
    refine ContinuousOn.const_smul (ContinuousOn.sub (hF.comp ?_ ?_) continuousOn_const) _
    · exact (continuous_const.add (continuous_const_smul r)).continuousOn
    · intro x hx; exact hmem x (by simpa using hx)
  -- on `‖x‖ ≤ 1/2` take `f (2 x)`, outside interpolate to `x / ‖x‖`
  let k : E → ℝ := fun x => max 0 (2 * ‖x‖ - 1)
  let y : E → E := fun x => (max 1 (2 * ‖x‖))⁻¹ • ((2 : ℝ) • x)
  let g : E → E := fun x => (1 - k x) • f (y x) + k x • y x
  have hden : ∀ x : E, 0 < max 1 (2 * ‖x‖) := fun x => lt_max_of_lt_left one_pos
  have hy : ∀ x, ‖y x‖ ≤ 1 := fun x => by
    simp only [y, norm_smul, norm_inv, Real.norm_of_nonneg (hden x).le, Real.norm_ofNat]
    rw [inv_mul_le_iff₀ (hden x), mul_one]; exact le_max_right _ _
  have hyc : Continuous y := by
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun x => (hden x).ne') (by fun_prop)
  have hkc : Continuous k := by fun_prop
  have hk0 : ∀ x, 0 ≤ k x := fun x => le_max_left _ _
  have hk1 : ∀ x : E, ‖x‖ ≤ 1 → k x ≤ 1 := fun x hx => max_le zero_le_one (by linarith)
  have hgc : Continuous g := by
    refine Continuous.add (Continuous.smul (by fun_prop) ?_) (hkc.smul hyc)
    exact hfc.comp_continuous hyc fun x => by simpa using hy x
  have hg0 : ∀ x : E, ‖x‖ ≤ 1 → g x ≠ 0 := by
    intro x hx h0
    by_cases hx2 : 2 * ‖x‖ ≤ 1
    · have h1 : k x = 0 := max_eq_left (by linarith)
      simp only [g, h1, sub_zero, one_smul, zero_smul, add_zero] at h0
      exact hf0 _ (hy x) h0
    · have h1 : ‖y x‖ = 1 := by
        simp only [y, norm_smul, norm_inv, Real.norm_of_nonneg (hden x).le, Real.norm_ofNat]
        rw [max_eq_right (by linarith)]
        exact inv_mul_cancel₀ (by linarith)
      have h2 : g x = y x + (1 - k x) • (f (y x) - y x) := by
        simp only [g, sub_smul, one_smul, smul_sub]; abel
      rw [h2] at h0
      have h3 : ‖y x‖ = ‖(1 - k x) • (f (y x) - y x)‖ :=
        (congrArg norm (eq_neg_of_add_eq_zero_left h0)).trans (norm_neg _)
      rw [h1, norm_smul, Real.norm_of_nonneg (by linarith [hk1 x hx])] at h3
      have := hfx _ (hy x)
      nlinarith [hk0 x, hk1 x hx, norm_nonneg (f (y x) - y x)]
  let R : E → E := fun x => ‖g x‖⁻¹ • g x
  refine Brouwer.no_retraction (r := R) ?_ ?_ ?_
  · intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    exact ((hgc.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (hg0 x hx1))).smul
      hgc.continuousAt).continuousWithinAt
  · intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    simp only [R, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg0 x hx1))
  · intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have h1 : k x = 1 := by simp only [k, hx1]; norm_num
    have h2 : y x = x := by
      simp only [y, hx1, smul_smul]
      rw [max_eq_right (by norm_num)]; norm_num
    simp only [R, g, h1, sub_self, zero_smul, one_smul, zero_add, h2, hx1, inv_one]

end NoPumping
