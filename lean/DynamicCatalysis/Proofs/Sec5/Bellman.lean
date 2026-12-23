-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.Strokes
public import DynamicCatalysis.Proofs.Sec5.Averages

/-! # Theorem 5.1 (2): the Bellman envelope

The envelope `H(x, y)` is the greatest value of `branch`, the gain of an ideal strong stroke of duration
`t`, followed by an ideal weak stroke of duration `s`, minus a price for the time. With both durations as
variables every branch is an affine function of `(x, y)`. -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-! ## The branches -/

/-- The value of a strong stroke of duration `t` and a weak stroke of duration `s` from `(x, y)`, with
the price `Λ` for strong time and `ρ` for weak time. -/
noncomputable def branch (b Λ t s x y : ℝ) : ℝ :=
  weakPart b s * (y + (1 - x - y) * strokeP b t + x * strokeQ t - b / (1 + b)) - rho b * s -
    (1 - x - y) * strokeC b t - Λ * t

/-- The slope of a branch in `x`. -/
noncomputable def slopeX (b t s : ℝ) : ℝ := weakPart b s * (strokeQ t - strokeP b t) + strokeC b t

/-- The slope of a branch in `y`. -/
noncomputable def slopeY (b t s : ℝ) : ℝ := weakPart b s * (1 - strokeP b t) + strokeC b t

lemma branch_affine (b Λ t s x y x' y' : ℝ) : branch b Λ t s x' y' =
    branch b Λ t s x y + slopeX b t s * (x' - x) + slopeY b t s * (y' - y) := by
  unfold branch slopeX slopeY; ring

lemma branch_zero (b Λ x y : ℝ) : branch b Λ 0 0 x y = 0 := by simp [branch]

section Slopes

variable {b t s : ℝ}

lemma slope_sub (b t s : ℝ) : slopeY b t s - slopeX b t s = weakPart b s * Real.exp (-t) := by
  unfold slopeX slopeY strokeQ; ring

lemma slope_sub_nonneg (hb : 0 ≤ b) (hs : 0 ≤ s) : 0 ≤ slopeY b t s - slopeX b t s := by
  rw [slope_sub]; exact mul_nonneg (weakPart_nonneg hb hs) (Real.exp_pos _).le

lemma slope_sub_le (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) : slopeY b t s - slopeX b t s ≤ 1 := by
  rw [slope_sub]
  have h1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  exact mul_le_one₀ (weakPart_le_one b s) (Real.exp_pos _).le h1

lemma slopeX_eq (b t s : ℝ) : slopeX b t s =
    weakPart b s * (strokeQ t - strokeL b t) + (1 - weakPart b s) * strokeC b t := by
  unfold slopeX strokeP; ring

lemma slopeX_nonneg (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ slopeX b t s := by
  rw [slopeX_eq]
  exact add_nonneg (mul_nonneg (weakPart_nonneg hb hs) (sub_nonneg.2 (strokeL_le_Q hb ht)))
    (mul_nonneg (sub_nonneg.2 (weakPart_le_one b s)) (strokeC_nonneg hb ht))

/-- `1 - Y = (1 - w)(1 - c) + w L`. -/
lemma one_sub_slopeY (b t s : ℝ) : 1 - slopeY b t s =
    (1 - weakPart b s) * (1 - strokeC b t) + weakPart b s * strokeL b t := by
  unfold slopeY strokeP; ring

lemma strokeC_le_one (hb : 0 ≤ b) (ht : 0 ≤ t) : strokeC b t ≤ 1 := by
  have h1 := strokeP_le_one hb ht
  have h2 := strokeL_nonneg b ht
  unfold strokeP at h1; linarith

lemma slopeY_le_one (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) : slopeY b t s ≤ 1 := by
  have h1 := one_sub_slopeY b t s
  have h2 := mul_nonneg (sub_nonneg.2 (weakPart_le_one b s)) (sub_nonneg.2 (strokeC_le_one hb ht))
  have h3 := mul_nonneg (weakPart_nonneg hb hs) (strokeL_nonneg b ht)
  linarith

/-- `X ≤ max(1, b) t`. -/
lemma slopeX_le (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t) : slopeX b t s ≤ max 1 b * t := by
  have hw0 := weakPart_nonneg hb hs
  have hw1 := weakPart_le_one b s
  have h1 : strokeQ t - strokeL b t ≤ max 1 b * t := by
    have h2 := strokeQ_le t
    have h3 := strokeL_nonneg b ht
    have h4 : 1 * t ≤ max 1 b * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
    linarith
  have h5 : strokeC b t ≤ max 1 b * t :=
    (strokeC_le hb t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
  rw [slopeX_eq]
  calc _ ≤ weakPart b s * (max 1 b * t) + (1 - weakPart b s) * (max 1 b * t) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hw0) (mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hw1))
    _ = max 1 b * t := by ring

end Slopes

/-! ## Without `A*` a strong stroke gains nothing at the price `ρ` -/

/-- From `x = 0` a strong stroke, paid with `ρ`, is not better than a weak stroke alone. -/
lemma return_ineq {b t s y : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) (hy1 : y ≤ 1) :
    ∃ s', 0 ≤ s' ∧ branch b (rho b) t s 0 y ≤ branch b (rho b) 0 s' 0 y := by
  have hr : 0 < 1 + b := by positivity
  have hrho := rho_pos hb
  have hP0 := strokeP_nonneg hb ht
  have hP1 := strokeP_le_one hb ht
  have hc0 := strokeC_nonneg hb ht
  -- the statement in terms of the vacancy `u = 1 - y`
  have hform : ∀ t s u, branch b (rho b) t s 0 (1 - u) =
      weakPart b s * ((1 - (1 + b) * (u * (1 - strokeP b t))) / (1 + b)) - rho b * s - u * strokeC b t -
        rho b * t := by
    intro t s u; unfold branch; field_simp; ring
  -- the main case: `D(y) ≥ ρ`
  have core : ∀ u, 0 ≤ u → rho b ≤ 1 - (1 + b) * u →
      ∃ s', 0 ≤ s' ∧ branch b (rho b) t s 0 (1 - u) ≤ branch b (rho b) 0 s' 0 (1 - u) := by
    intro u hu hD
    have hDy : 0 < 1 - (1 + b) * u := hrho.trans_le hD
    have hDz : 1 - (1 + b) * u ≤ 1 - (1 + b) * (u * (1 - strokeP b t)) := by
      nlinarith [mul_nonneg hr.le (mul_nonneg hu hP0)]
    set Dy := 1 - (1 + b) * u with hDydef
    set Dz := 1 - (1 + b) * (u * (1 - strokeP b t)) with hDzdef
    have hDz0 : 0 < Dz := hDy.trans_le hDz
    set s₁ := Real.log (Dz / Dy) / (1 + b) with hs₁def
    have hs₁ : 0 ≤ s₁ := div_nonneg (Real.log_nonneg ((one_le_div hDy).2 hDz)) hr.le
    have hexp : Real.exp ((1 + b) * s₁) = Dz / Dy := by
      rw [hs₁def, mul_div_cancel₀ _ hr.ne', Real.exp_log (div_pos hDz0 hDy)]
    have hback : Dz * Real.exp (-((1 + b) * s₁)) = Dy := by
      rw [Real.exp_neg, hexp]; field_simp
    have hgain := cycle_gain hb ht hu hDy hs₁ hback
    have hdiff : (Dz - Dy) / (1 + b) - u * strokeC b t = u * strokeL b t := by
      rw [hDzdef, hDydef]; unfold strokeP; field_simp; ring
    have hz : Dz * Real.exp (-((1 + b) * s)) = Dy * Real.exp ((1 + b) * (s₁ - s)) := by
      have : Real.exp ((1 + b) * (s₁ - s)) = Real.exp ((1 + b) * s₁) * Real.exp (-((1 + b) * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this, hexp]; field_simp
    have hleft : branch b (rho b) t s 0 (1 - u) =
        (Dz - Dz * Real.exp (-((1 + b) * s))) / (1 + b) - rho b * s - u * strokeC b t - rho b * t := by
      rw [hform, ← hDzdef]; unfold weakPart; ring
    rcases le_total s₁ s with h | h
    · refine ⟨s - s₁, sub_nonneg.2 h, ?_⟩
      have hright : branch b (rho b) 0 (s - s₁) 0 (1 - u) =
          (Dy - Dy * Real.exp ((1 + b) * (s₁ - s))) / (1 + b) - rho b * (s - s₁) := by
        rw [hform]; unfold weakPart
        rw [show -((1 + b) * (s - s₁)) = (1 + b) * (s₁ - s) by ring]
        simp only [strokeP_zero, strokeC_zero, sub_zero, mul_one, mul_zero, ← hDydef]; ring
      rw [hleft, hright, hz]
      have h1 : (Dz - Dy * Real.exp ((1 + b) * (s₁ - s))) / (1 + b) =
          (Dz - Dy) / (1 + b) + (Dy - Dy * Real.exp ((1 + b) * (s₁ - s))) / (1 + b) := by ring
      rw [h1]; linarith
    · refine ⟨0, le_rfl, ?_⟩
      rw [branch_zero, hleft, hz]
      have h1 : (Dz - Dy * Real.exp ((1 + b) * (s₁ - s))) / (1 + b) =
          (Dz - Dy) / (1 + b) + (Dy - Dy * Real.exp ((1 + b) * (s₁ - s))) / (1 + b) := by ring
      have h2 : (Dy - Dy * Real.exp ((1 + b) * (s₁ - s))) / (1 + b) ≤ -(Dy * (s₁ - s)) := by
        rw [div_le_iff₀ hr]
        nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 + b) * (s₁ - s))) hDy.le]
      have h3 : rho b * (s₁ - s) ≤ Dy * (s₁ - s) := mul_le_mul_of_nonneg_right hD (sub_nonneg.2 h)
      rw [h1]; linarith
  have hy : y = 1 - (1 - y) := by ring
  rcases le_total (rho b) (1 - (1 + b) * (1 - y)) with h | h
  · obtain ⟨s', hs', hle⟩ := core (1 - y) (by linarith) h
    exact ⟨s', hs', by rw [← hy] at hle; exact hle⟩
  · -- below the threshold the value is at most the one at the threshold, and that is at most zero
    refine ⟨0, le_rfl, ?_⟩
    rw [branch_zero]
    set u₀ := (1 - rho b) / (1 + b) with hu₀
    have hu₀0 : 0 ≤ u₀ := div_nonneg (sub_nonneg.2 (rho_le_one hb)) hr.le
    have hu₀D : 1 - (1 + b) * u₀ = rho b := by rw [hu₀]; field_simp; ring
    obtain ⟨s', hs', hle⟩ := core u₀ hu₀0 hu₀D.ge
    have h1 : branch b (rho b) 0 s' 0 (1 - u₀) ≤ 0 := by
      rw [hform]
      simp only [strokeP_zero, strokeC_zero, sub_zero, mul_one, mul_zero, hu₀D]
      have h2 := weakPart_le b s'
      have h3 : weakPart b s' * (rho b / (1 + b)) ≤ (1 + b) * s' * (rho b / (1 + b)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : (1 + b) * s' * (rho b / (1 + b)) = rho b * s' := by field_simp
      linarith
    refine le_trans ?_ (hle.trans h1)
    have hu : u₀ ≤ 1 - y := by rw [hu₀, div_le_iff₀ hr]; linarith
    rw [branch_affine b (rho b) t s 0 (1 - u₀) 0 y]
    have h5 : 0 ≤ slopeY b t s :=
      add_nonneg (mul_nonneg (weakPart_nonneg hb hs) (sub_nonneg.2 hP1)) hc0
    nlinarith [mul_nonneg h5 (sub_nonneg.2 hu)]

/-! ## Active branches -/

/-- The constant `C = 1 + min(2/ρ, 1/b)`. -/
noncomputable def capC (b : ℝ) : ℝ := 1 + if b = 0 then 2 / rho b else min (2 / rho b) (1 / b)

/-- The price of strong time, `Λ = ρ + max(1, b) C / K`. -/
noncomputable def price (b K : ℝ) : ℝ := rho b + max 1 b * capC b / K

lemma one_le_capC {b : ℝ} (hb : 0 ≤ b) : 1 ≤ capC b := by
  have := rho_pos hb
  unfold capC
  split_ifs with h
  · linarith [div_pos two_pos this]
  · have hb0 : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
    have : 0 ≤ min (2 / rho b) (1 / b) := le_min (by positivity) (by positivity)
    linarith

lemma rho_le_price {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K) : rho b ≤ price b K := by
  have h1 := one_le_capC hb
  have h2 : 0 ≤ max 1 b * capC b / K :=
    div_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by linarith)) hK.le
  unfold price; linarith

/-- The pair `(t, s)` gives the greatest value at `(x, y)`. -/
def IsActive (b Λ t s x y : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ s ∧ ∀ t' s', 0 ≤ t' → 0 ≤ s' → branch b Λ t' s' x y ≤ branch b Λ t s x y

lemma continuous_branch (b Λ x y : ℝ) : Continuous fun z : ℝ × ℝ => branch b Λ z.1 z.2 x y := by
  have h1 := continuous_strokeP b
  have h2 := continuous_strokeC b
  have h3 := continuous_strokeQ
  unfold branch weakPart; fun_prop

/-- A branch is at most `1` minus the price of its time. -/
lemma branch_le {b Λ t s x y : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) (hxy : IsCoverage x y) :
    branch b Λ t s x y ≤ 1 - rho b * s - Λ * t := by
  obtain ⟨hx, hy, hsum⟩ := hxy
  have h1 := mul_le_mul_of_nonneg_left (strokeP_le_one hb ht) (sub_nonneg.2 hsum)
  have h2 := mul_le_mul_of_nonneg_left (strokeQ_le_one t) hx
  have h3 : 0 ≤ b / (1 + b) := by positivity
  have h4 : 0 ≤ (1 - x - y) * strokeC b t := mul_nonneg (by linarith) (strokeC_nonneg hb ht)
  have h5 : weakPart b s * (y + (1 - x - y) * strokeP b t + x * strokeQ t - b / (1 + b)) ≤ 1 := by
    have h6 := weakPart_nonneg hb hs
    have h7 := weakPart_le_one b s
    calc _ ≤ weakPart b s * 1 := mul_le_mul_of_nonneg_left (by nlinarith) h6
      _ ≤ 1 := by linarith
  unfold branch; linarith

lemma exists_active {b Λ x y : ℝ} (hb : 0 ≤ b) (hΛ : 0 < Λ) (hxy : IsCoverage x y) :
    ∃ t s, IsActive b Λ t s x y := by
  have hrho := rho_pos hb
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc 0 (1 / Λ) ×ˢ Icc 0 (1 / rho b))).exists_isMaxOn ⟨(0, 0), ⟨le_rfl, by positivity⟩,
      ⟨le_rfl, by positivity⟩⟩ (continuous_branch b Λ x y).continuousOn
  have h0 : 0 ≤ branch b Λ z.1 z.2 x y := by
    have := hmax (a := (0, 0)) ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
    simp only [mem_setOf_eq, branch_zero] at this; exact this
  refine ⟨z.1, z.2, hz.1.1, hz.2.1, fun t' s' ht' hs' => ?_⟩
  by_cases ht : t' ≤ 1 / Λ
  · by_cases hs : s' ≤ 1 / rho b
    · exact hmax (a := (t', s')) ⟨⟨ht', ht⟩, ⟨hs', hs⟩⟩
    · refine le_trans ?_ h0
      have h1 := branch_le (Λ := Λ) hb ht' hs' hxy
      have h2 : 1 < rho b * s' := by rw [mul_comm]; exact (div_lt_iff₀ hrho).1 (not_le.1 hs)
      nlinarith [mul_nonneg hΛ.le ht']
  · refine le_trans ?_ h0
    have h1 := branch_le (Λ := Λ) hb ht' hs' hxy
    have h2 : 1 < Λ * t' := by rw [mul_comm]; exact (div_lt_iff₀ hΛ).1 (not_le.1 ht)
    nlinarith [mul_nonneg hrho.le hs']

/-- At a maximum over `[t, ∞)` the derivative is not positive. -/
lemma deriv_nonpos_of_max {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) (hmax : ∀ t', t < t' → g t' ≤ g t) :
    g' ≤ 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono t fun z (hz : z ∈ Ioi t) => ne_of_gt hz)
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmax z hz)) (sub_nonneg.2 (le_of_lt hz))

section Active

variable {b Λ t s x y : ℝ}

lemma hasDerivAt_branch_t (hb : 0 ≤ b) : HasDerivAt (fun t => branch b Λ t s x y)
    (weakPart b s * ((1 - x - y) * (b * Real.exp (-((1 + b) * t)) + inflow b t) + x * Real.exp (-t)) -
      (1 - x - y) * (b * Real.exp (-((1 + b) * t))) - Λ) t := by
  have h1 := (hasDerivAt_strokeC hb t).add (hasDerivAt_strokeL b t)
  have h2 := hasDerivAt_strokeQ t
  have h3 := (((((h1.const_mul (1 - x - y)).const_add y).add (h2.const_mul x)).sub_const
    (b / (1 + b))).const_mul (weakPart b s)).sub_const (rho b * s)
  have h4 := (h3.sub ((hasDerivAt_strokeC hb t).const_mul (1 - x - y))).sub
    ((hasDerivAt_id t).const_mul Λ)
  exact HasDerivAt.congr_deriv (f := fun t => branch b Λ t s x y) h4 (by ring)

lemma hasDerivAt_branch_s : HasDerivAt (fun s => branch b Λ t s x y)
    ((1 + b) * Real.exp (-((1 + b) * s)) *
      (y + (1 - x - y) * strokeP b t + x * strokeQ t - b / (1 + b)) - rho b) s := by
  have h1 := ((hasDerivAt_exp_neg_mul (1 + b) s).const_sub 1).mul_const
    (y + (1 - x - y) * strokeP b t + x * strokeQ t - b / (1 + b))
  have h2 := ((h1.sub ((hasDerivAt_id s).const_mul (rho b))).sub_const
    ((1 - x - y) * strokeC b t)).sub_const (Λ * t)
  exact HasDerivAt.congr_deriv (f := fun s => branch b Λ t s x y) h2 (by ring)

/-- The strong inequality. -/
lemma IsActive.strong (h : IsActive b Λ t s x y) (hb : 0 ≤ b) :
    (1 - x - y) * (slopeX b t s - b * (1 - slopeY b t s)) + x * (slopeY b t s - slopeX b t s) ≤ Λ := by
  obtain ⟨ht, hs, hmax⟩ := h
  have h1 := deriv_nonpos_of_max (hasDerivAt_branch_t (Λ := Λ) (s := s) (x := x) (y := y) (t := t) hb)
    fun t' ht' => hmax t' s (ht.trans ht'.le) hs
  have h2 := strokeP_eq hb t
  have h3 := strokeQ_sub b t
  have h4 : (1 + b) * strokeC b t = b * (1 - Real.exp (-((1 + b) * t))) := by
    have hr : (1 + b) ≠ 0 := by positivity
    unfold strokeC; field_simp
  have h5 : slopeX b t s - b * (1 - slopeY b t s) =
      weakPart b s * (b * Real.exp (-((1 + b) * t)) + inflow b t) - b * Real.exp (-((1 + b) * t)) := by
    have h6 : strokeP b t = strokeC b t + strokeL b t := rfl
    unfold slopeX slopeY
    rw [h6]
    linear_combination (1 - weakPart b s) * h4 + weakPart b s * h3
  rw [h5, slope_sub]; linarith

/-- The first-order condition for the weak stroke. -/
lemma IsActive.weak_order (h : IsActive b Λ t s x y) (hb : 0 ≤ b) :
    ((1 + b) * (y + (1 - x - y) * strokeP b t + x * strokeQ t) - b) * (1 - weakPart b s) ≤ rho b := by
  obtain ⟨ht, hs, hmax⟩ := h
  have h1 := deriv_nonpos_of_max (hasDerivAt_branch_s (b := b) (Λ := Λ) (t := t) (x := x) (y := y) (s := s))
    fun s' hs' => hmax t s' ht (hs.trans hs'.le)
  have hr : (1 + b) ≠ 0 := by positivity
  have h2 : (1 + b) * Real.exp (-((1 + b) * s)) *
      (y + (1 - x - y) * strokeP b t + x * strokeQ t - b / (1 + b)) =
      ((1 + b) * (y + (1 - x - y) * strokeP b t + x * strokeQ t) - b) * (1 - weakPart b s) := by
    unfold weakPart; field_simp; ring
  linarith

/-- For an active strong stroke of positive duration `Λ ≤ (1 + t) e^{-t}`. -/
lemma IsActive.price_le (h : IsActive b Λ t s x y) (hb : 0 ≤ b) (ht0 : 0 < t) (hxy : IsCoverage x y) :
    Λ ≤ (1 + t) * Real.exp (-t) := by
  obtain ⟨ht, hs, hmax⟩ := h
  obtain ⟨hx, hy, hsum⟩ := hxy
  have hloc : IsLocalMax (fun t => branch b Λ t s x y) t := by
    filter_upwards [lt_mem_nhds ht0] with t' ht' using hmax t' s ht'.le hs
  have h1 := hloc.hasDerivAt_eq_zero (hasDerivAt_branch_t hb)
  have hw0 := weakPart_nonneg hb hs
  have hw1 := weakPart_le_one b s
  have h2 := inflow_le hb ht
  have h3 := inflow_nonneg b ht
  have hv : 0 ≤ 1 - x - y := by linarith
  have he := (Real.exp_pos (-t)).le
  have h4 : weakPart b s * ((1 - x - y) * (b * Real.exp (-((1 + b) * t)) + inflow b t) + x * Real.exp (-t)) -
      (1 - x - y) * (b * Real.exp (-((1 + b) * t))) ≤ (1 - x - y) * inflow b t + x * Real.exp (-t) := by
    have h5 : 0 ≤ (1 - weakPart b s) * ((1 - x - y) * (b * Real.exp (-((1 + b) * t)))) :=
      mul_nonneg (by linarith) (mul_nonneg hv (mul_nonneg hb (Real.exp_pos _).le))
    have h6 : 0 ≤ (1 - weakPart b s) * ((1 - x - y) * inflow b t + x * Real.exp (-t)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg hv h3) (mul_nonneg hx he))
    linarith
  have h7 : (1 - x - y) * inflow b t ≤ 1 * (t * Real.exp (-t)) :=
    mul_le_mul (by linarith) h2 h3 zero_le_one
  have h8 : x * Real.exp (-t) ≤ 1 * Real.exp (-t) := mul_le_mul_of_nonneg_right (by linarith) he
  linarith

/-- `L ≤ (C - 1)(Q - L)` as soon as `ρ ≤ (1 + t) e^{-t}`. -/
lemma strokeL_le_ratio (hb : 0 ≤ b) (ht : 0 ≤ t) (hrho : rho b ≤ (1 + t) * Real.exp (-t)) :
    strokeL b t ≤ (capC b - 1) * (strokeQ t - strokeL b t) := by
  have h0 := rho_pos hb
  have hQL := le_strokeQ_sub_L hb ht
  have he := Real.exp_pos (-t)
  have h1 : rho b * strokeL b t ≤ 2 * (strokeQ t - strokeL b t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQL zero_le_two)
    have h2 : strokeL b t ≤ 1 := (strokeL_le_Q hb ht).trans (strokeQ_le_one t)
    have h3 : strokeL b t ≤ t := (strokeL_le_Q hb ht).trans (strokeQ_le t)
    have h4 := strokeL_nonneg b ht
    rcases le_total t 1 with h | h
    · calc rho b * strokeL b t ≤ (1 + t) * Real.exp (-t) * t := mul_le_mul hrho h3 h4 (by positivity)
        _ ≤ 2 * (t * Real.exp (-t)) := by nlinarith [mul_nonneg ht he.le]
    · calc rho b * strokeL b t ≤ (1 + t) * Real.exp (-t) * 1 := mul_le_mul hrho h2 h4 (by positivity)
        _ ≤ 2 * (t * Real.exp (-t)) := by nlinarith
  have h5 : strokeL b t ≤ 2 / rho b * (strokeQ t - strokeL b t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  have h6 : capC b - 1 = if b = 0 then 2 / rho b else min (2 / rho b) (1 / b) := by unfold capC; ring
  rw [h6]
  split_ifs with hb0
  · exact h5
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h7 : strokeL b t ≤ 1 / b * (strokeQ t - strokeL b t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbpos]; linarith [strokeL_mul_le b ht]
    rcases min_choice (2 / rho b) (1 / b) with h | h
    · rw [h]; exact h5
    · rw [h]; exact h7

/-- For an active strong stroke of positive duration `C ≤ K x`. -/
lemma IsActive.coverage_ge {K : ℝ} (h : IsActive b (price b K) t s x y) (hb : 0 ≤ b) (hK : 0 < K)
    (ht0 : 0 < t) (hxy : IsCoverage x y) : capC b ≤ K * x := by
  obtain ⟨ht, hs, hmax⟩ := h
  obtain ⟨hx, hy, hsum⟩ := hxy
  obtain ⟨s', hs', hret⟩ := return_ineq hb ht hs (y := y) (by linarith)
  have h1 := hmax 0 s' le_rfl hs'
  have hx0 : slopeX b 0 s' = 0 := by simp [slopeX]
  have h2 : branch b (price b K) 0 s' x y = branch b (rho b) 0 s' 0 y := by
    have h3 := branch_affine b (rho b) 0 s' 0 y x y
    rw [hx0] at h3
    have h4 : branch b (price b K) 0 s' x y = branch b (rho b) 0 s' x y := by unfold branch; ring
    rw [h4, h3]; ring
  have h5 : branch b (price b K) t s x y =
      branch b (rho b) t s 0 y + slopeX b t s * x - (price b K - rho b) * t := by
    have h6 := branch_affine b (rho b) t s 0 y x y
    have h7 : branch b (price b K) t s x y = branch b (rho b) t s x y - (price b K - rho b) * t := by
      unfold branch; ring
    rw [h7, h6]; ring
  have h8 : (price b K - rho b) * t ≤ max 1 b * t * x := by
    have := mul_le_mul_of_nonneg_right (slopeX_le hb hs ht) hx
    linarith
  have hM : 0 < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h9 : price b K - rho b = max 1 b * capC b / K := by unfold price; ring
  rw [h9] at h8
  have h10 : max 1 b * t * capC b ≤ max 1 b * t * (K * x) := by
    have := mul_le_mul_of_nonneg_left h8 hK.le
    have h11 : K * (max 1 b * capC b / K * t) = max 1 b * t * capC b := by field_simp
    linarith
  exact le_of_mul_le_mul_left h10 (mul_pos hM ht0)

/-- The weak inequality. -/
lemma IsActive.weak {K : ℝ} (h : IsActive b (price b K) t s x y) (hb : 0 ≤ b) (hK : 0 < K)
    (hxy : IsCoverage x y) :
    (1 - x - y) * (slopeX b t s - b * (1 - slopeY b t s)) + y * (1 - slopeY b t s) -
      K * x * slopeX b t s ≤ rho b + b * x := by
  have ht := h.1
  have hs := h.2.1
  have hw0 := weakPart_nonneg hb hs
  have hw1 := weakPart_le_one b s
  have hrho := rho_pos hb
  have hX := slopeX_nonneg hb hs ht
  have hY1 := slopeY_le_one hb hs ht
  have hYX := slope_sub_nonneg (t := t) hb hs
  have hord := h.weak_order hb
  have hdec : (1 - x - y) * (slopeX b t s - b * (1 - slopeY b t s)) + y * (1 - slopeY b t s) -
      K * x * slopeX b t s = (1 - x - y - K * x) * slopeX b t s +
        ((1 + b) * y - b) * (1 - slopeY b t s) + b * x * (1 - slopeY b t s) := by ring
  obtain ⟨hx, hy, hsum⟩ := hxy
  have hbx : b * x * (1 - slopeY b t s) ≤ b * x := by
    nlinarith [mul_nonneg (mul_nonneg hb hx) (hX.trans (by linarith : slopeX b t s ≤ slopeY b t s))]
  -- the factor of `v - K x + C - 1`
  have hkill : (1 - x - y - K * x) * slopeX b t s + (capC b - 1) * slopeX b t s ≤ 0 := by
    rcases eq_or_lt_of_le ht with h0 | h0
    · have : slopeX b t s = 0 := by rw [← h0]; simp [slopeX]
      rw [this]; simp
    · have h1 := h.coverage_ge hb hK h0 ⟨hx, hy, hsum⟩
      nlinarith [mul_nonneg hX (by linarith : 0 ≤ K * x - capC b + (x + y))]
  have hmain : ((1 + b) * y - b) * (1 - slopeY b t s) ≤ rho b + (capC b - 1) * slopeX b t s := by
    have hC := one_le_capC hb
    rcases le_or_gt ((1 + b) * y - b) 0 with hD | hD
    · have h1 := mul_nonneg_of_nonpos_of_nonpos hD (by linarith : slopeY b t s - 1 ≤ 0)
      nlinarith [mul_nonneg (sub_nonneg.2 hC) hX]
    · have hD1 : (1 + b) * y - b ≤ 1 := by nlinarith
      have hz : (1 + b) * y - b ≤ (1 + b) * (y + (1 - x - y) * strokeP b t + x * strokeQ t) - b := by
        have h2 : 0 ≤ (1 - x - y) * strokeP b t := mul_nonneg (by linarith) (strokeP_nonneg hb ht)
        have h3 : 0 ≤ x * strokeQ t := mul_nonneg hx (strokeQ_nonneg ht)
        nlinarith [mul_nonneg hb (add_nonneg h2 h3)]
      have h4 : ((1 + b) * y - b) * (1 - weakPart b s) ≤ rho b :=
        (mul_le_mul_of_nonneg_right hz (by linarith)).trans hord
      have hL := strokeL_nonneg b ht
      have h5 : 1 - slopeY b t s ≤ (1 - weakPart b s) + weakPart b s * strokeL b t := by
        rw [one_sub_slopeY]
        nlinarith [mul_nonneg (sub_nonneg.2 hw1) (strokeC_nonneg hb ht)]
      have h6 : weakPart b s * strokeL b t ≤ (capC b - 1) * slopeX b t s := by
        rcases eq_or_lt_of_le ht with h0 | h0
        · rw [← h0]; simp [slopeX]
        · have h7 := strokeL_le_ratio hb ht ((rho_le_price hb hK).trans (h.price_le hb h0 ⟨hx, hy, hsum⟩))
          have h8 : weakPart b s * (strokeQ t - strokeL b t) ≤ slopeX b t s := by
            rw [slopeX_eq]
            linarith [mul_nonneg (sub_nonneg.2 hw1) (strokeC_nonneg hb ht)]
          calc weakPart b s * strokeL b t
              ≤ weakPart b s * ((capC b - 1) * (strokeQ t - strokeL b t)) := mul_le_mul_of_nonneg_left h7 hw0
            _ = (capC b - 1) * (weakPart b s * (strokeQ t - strokeL b t)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by linarith)
      have h9 : 0 ≤ weakPart b s * strokeL b t := mul_nonneg hw0 hL
      calc ((1 + b) * y - b) * (1 - slopeY b t s)
          ≤ ((1 + b) * y - b) * ((1 - weakPart b s) + weakPart b s * strokeL b t) :=
            mul_le_mul_of_nonneg_left h5 hD.le
        _ = ((1 + b) * y - b) * (1 - weakPart b s) + ((1 + b) * y - b) * (weakPart b s * strokeL b t) := by
            ring
        _ ≤ rho b + 1 * (weakPart b s * strokeL b t) :=
            add_le_add h4 (mul_le_mul_of_nonneg_right hD1 h9)
        _ ≤ _ := by linarith
  rw [hdec]; linarith

/-- **The pointwise Bellman inequality** for all allowed rates at an active branch. -/
lemma IsActive.bellman {K : ℝ} (h : IsActive b (price b K) t s x y) (hb : 0 ≤ b) (hK : 0 < K)
    (hxy : IsCoverage x y) {r : Rates} (hr : r ∈ allowedRates K) :
    turnover b r x y + (slopeX b t s * velocityX 1 r x y + slopeY b t s * velocityY b r x y) ≤
      price b K + (1 + b) * (r.e * x) := by
  have hS := h.strong hb
  have hW := h.weak hb hK hxy
  have hX := slopeX_nonneg hb h.2.1 h.1
  have hYX := slope_sub_nonneg (t := t) hb h.2.1
  have hYX1 := slope_sub_le hb h.2.1 h.1
  have hprice := rho_le_price hb hK
  obtain ⟨hd0, he0, he1, hf0, hf1, hg0, hKe⟩ := hr
  obtain ⟨hx, hy, hsum⟩ := hxy
  set X := slopeX b t s
  set Y := slopeY b t s
  set S := (1 - x - y) * (X - b * (1 - Y)) + x * (Y - X) with hSdef
  set W := (1 - x - y) * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X with hWdef
  have hid : turnover b r x y + (X * velocityX 1 r x y + Y * velocityY b r x y) =
      (1 - r.e) * S + r.e * W + (r.f + r.e - 1) * x * (Y - X) - r.g * y * (Y - X) -
        (r.d - K * r.e) * x * X := by
    rw [hSdef, hWdef]; simp only [turnover, velocityX, velocityY]; ring
  rw [hid]
  have h1 : (1 - r.e) * S ≤ (1 - r.e) * price b K := mul_le_mul_of_nonneg_left hS (by linarith)
  have h2 : r.e * W ≤ r.e * (price b K + b * x) := mul_le_mul_of_nonneg_left (by linarith) he0
  have h3 : (r.f + r.e - 1) * x * (Y - X) ≤ r.e * x := by
    calc (r.f + r.e - 1) * x * (Y - X) ≤ r.e * x * (Y - X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx) hYX
      _ ≤ r.e * x * 1 := mul_le_mul_of_nonneg_left hYX1 (mul_nonneg he0 hx)
      _ = r.e * x := mul_one _
  have h4 : 0 ≤ r.g * y * (Y - X) := mul_nonneg (mul_nonneg hg0 hy) hYX
  have h5 : 0 ≤ (r.d - K * r.e) * x * X := mul_nonneg (mul_nonneg (by linarith) hx) hX
  linarith

end Active

end NoPumping
