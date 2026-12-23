-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Appendix A: static states and the fast mixture of the CO-oxidation model

The model is `x' = v - 0.4 s x - 2 s x y`, `y' = v² / s - 2 s x y` with `v = 1 - x - y` and the turnover
`2 s x y`. A fast mixture replaces `s` and `1 / s` by their means. The periodic witness of Appendix A (2)
and the stability of the mixture are not here. -/

@[expose] public section

namespace NoPumping

/-- A stationary state of the CO-oxidation model for the means `s` of the control and `q` of its inverse. -/
structure IsOxidationState (s q x y : ℝ) : Prop where
  nonneg_x : 0 ≤ x
  nonneg_y : 0 ≤ y
  sum_le : x + y ≤ 1
  balance_x : (1 - x - y) - 2 / 5 * s * x - 2 * s * x * y = 0
  balance_y : (1 - x - y) ^ 2 * q - 2 * s * x * y = 0

/-- **Appendix A (1).** For a constant control `s > 0` the turnover of every stationary state is below
`3 / 25`. -/
theorem oxidation_static_cap {s x y : ℝ} (hs : 0 < s) (h : IsOxidationState s s⁻¹ x y) :
    2 * s * x * y < 3 / 25 := by
  obtain ⟨hx, hy, hsum, h1, h2⟩ := h
  have hu : 0 < y + 1 / 5 := by linarith
  set u := y + 1 / 5 with hu_def
  have hv : 1 - x - y = 2 * s * x * u := by rw [hu_def]; linarith
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0]; norm_num
  have hv0 : 0 < 1 - x - y := by rw [hv]; positivity
  have h3 : (1 - x - y) * u = s * y := by
    have h4 : (1 - x - y) ^ 2 = s * (2 * s * x * y) := by
      have h5 : (1 - x - y) ^ 2 * s⁻¹ = 2 * s * x * y := by linarith
      rw [← h5]; field_simp
    have h6 : (1 - x - y) * ((1 - x - y) * u) = (1 - x - y) * (s * y) := by
      calc _ = (1 - x - y) ^ 2 * u := by ring
        _ = s * y * (2 * s * x * u) := by rw [h4]; ring
        _ = _ := by rw [← hv]; ring
    exact mul_left_cancel₀ hv0.ne' h6
  have hJ : 2 * s * x * y = y * (1 - y) / u - y ^ 2 / (2 * u ^ 3) := by
    have h7 : 2 * s * x * u ^ 2 = s * y := by rw [← h3, hv]; ring
    have h8 : x * (2 * u ^ 2) = y := by
      have : s * (x * (2 * u ^ 2)) = s * y := by rw [← h7]; ring
      exact mul_left_cancel₀ hs.ne' this
    have h9 : 1 - y = x + 2 * s * x * u := by rw [← hv]; ring
    rw [h9, ← h8]; field_simp; ring
  have hdiff : 3 / 25 - (y * (1 - y) / u - y ^ 2 / (2 * u ^ 3)) =
      (50 * (u ^ 2 - 16 / 25 * u + 1 / 10) ^ 2 + 163 / 25 * (u - 45 / 163) ^ 2 + 1 / 326) / (50 * u ^ 3) := by
    rw [show y = u - 1 / 5 by rw [hu_def]; ring]
    field_simp; ring
  have hpos : 0 < 3 / 25 - (y * (1 - y) / u - y ^ 2 / (2 * u ^ 3)) := by rw [hdiff]; positivity
  rw [hJ]; linarith

/-- **Appendix A (3), the value.** The mixture of `s = 4` with the fraction `56 / 75` and `s = 1 / 4`
otherwise has the means `61 / 20` and `6 / 5`, and a stationary state with a turnover above `0.3183636`. -/
theorem oxidation_fast_mixture :
    56 / 75 * 4 + 19 / 75 * (1 / 4) = (61 / 20 : ℝ) ∧ 56 / 75 * (1 / 4) + 19 / 75 * 4 = (6 / 5 : ℝ) ∧
      ∃ x y : ℝ, IsOxidationState (61 / 20) (6 / 5) x y ∧ 0.3183636 < 2 * (61 / 20) * x * y := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  let g : ℝ → ℝ := fun y => (1 - y) * (61 / 10 * (y + 1 / 5)) / (1 + 61 / 10 * (y + 1 / 5))
  have hcont : ContinuousOn (fun y => 6 / 5 * g y - y / (y + 1 / 5)) (Set.Icc (3 / 10) (16184241 / 50000000)) := by
    refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_))
      (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    · intro y hy; have := hy.1; positivity
    · intro y hy; have := hy.1; positivity
  obtain ⟨y, hy, hroot⟩ := intermediate_value_Icc' (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [g])
  have hy0 : 0 < y := by linarith [hy.1]
  have hu : 0 < y + 1 / 5 := by linarith
  have hd : 0 < 1 + 61 / 10 * (y + 1 / 5) := by positivity
  have hy1 : y < 1 := by linarith [hy.2, show ((16184241 / 50000000) : ℝ) < 1 by norm_num]
  have hv : 6 / 5 * g y = y / (y + 1 / 5) := by linarith [hroot]
  have hg0 : 0 < g y := div_pos (mul_pos (by linarith) (by positivity)) hd
  have hlow : g (16184241 / 50000000) ≤ g y := by
    simp only [g]
    rw [div_le_div_iff₀ (by norm_num) hd]
    nlinarith [hy.1, hy.2, mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.2)]
  have hx : g y / (61 / 10 * (y + 1 / 5)) = (1 - y) / (1 + 61 / 10 * (y + 1 / 5)) := by
    simp only [g]; field_simp
  have hsum : 1 - g y / (61 / 10 * (y + 1 / 5)) - y = g y := by
    rw [hx]; simp only [g]; field_simp; ring
  have hturn : 2 * (61 / 20) * (g y / (61 / 10 * (y + 1 / 5))) * y = g y * (6 / 5 * g y) := by
    rw [hv]; field_simp; ring
  refine ⟨g y / (61 / 10 * (y + 1 / 5)), y, ⟨by positivity, hy0.le, by linarith, ?_, ?_⟩, ?_⟩
  · rw [hsum]; field_simp; ring
  · rw [hsum, hturn]; ring
  · rw [hturn]
    have h1 : (0.5150757417 : ℝ) < g (16184241 / 50000000) := by simp only [g]; norm_num
    have h2 : (0.5150757417 : ℝ) < g y := lt_of_lt_of_le h1 hlow
    nlinarith

end NoPumping
