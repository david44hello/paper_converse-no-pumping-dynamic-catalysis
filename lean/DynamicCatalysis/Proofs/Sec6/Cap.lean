-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec6.Rates
public import DynamicCatalysis.Proofs.Sec5.Averages

/-! # Theorem 6.1 (3): the cap for all waveforms and the place of its maximum -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-! ## The clipped rates -/

lemma clipped_apply (α E : ℝ) (i : Fin 4) (hi : i ≠ 0) : clippedRates α E i = foleyRates α E i := by
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl
  · rfl

lemma clipped_d (α E : ℝ) : (clippedRates α E).d = min (foleyRates α E).d (10 ^ 25) := rfl

lemma clipped_pos (α E : ℝ) (i : Fin 4) : 0 < clippedRates α E i := by
  by_cases hi : i = 0
  · subst hi; exact lt_min (foley_pos α E 0) (by norm_num)
  · rw [clipped_apply α E i hi]; exact foley_pos α E i

lemma clipped_eq {α E : ℝ} (h : (foleyRates α E).d ≤ 10 ^ 25) : clippedRates α E = foleyRates α E := by
  ext i
  by_cases hi : i = 0
  · subst hi; exact min_eq_left h
  · exact clipped_apply α E i hi

lemma continuous_clipped (α : ℝ) : Continuous (clippedRates α) := by
  refine continuous_pi fun i => ?_
  have hc : ∀ i, Continuous fun E => foleyRates α E i := fun i =>
    (continuous_apply i).comp (continuous_foley α)
  by_cases hi : i = 0
  · subst hi; exact (hc 0).min continuous_const
  · simp only [clipped_apply α _ i hi]; exact hc i

/-! ## The cap -/

/-- The pointwise inequality behind the cap. -/
lemma cap_pointwise {a b U x y : ℝ} {r : Rates} (ha : 0 < a) (hr : ∀ i, 0 < r i) (hxy : IsCoverage x y)
    (hU : capFunction a r ≤ U) (hUa : U ≤ a) (hU0 : 0 ≤ U) :
    turnover b r x y + U / a * velocityX a r x y + 1 * velocityY b r x y ≤ U := by
  have r0 : 0 < r.d := hr 0
  have r2 : 0 < r.f := hr 2
  have r3 : 0 < r.g := hr 3
  obtain ⟨hx, hy, -⟩ := hxy
  have h1 : a * r.f ≤ U * (a + r.d + r.f) := (div_le_iff₀ (by positivity)).1 hU
  set p := U / a with hp
  have hpa : p * a = U := div_mul_cancel₀ U ha.ne'
  have hp0 : 0 ≤ p := div_nonneg hU0 ha.le
  have hp1 : p ≤ 1 := (div_le_one ha).2 hUa
  have h2 : r.f ≤ U + p * (r.d + r.f) := by
    have h3 : a * r.f ≤ a * (U + p * (r.d + r.f)) := by rw [← hpa] at h1 ⊢; linarith
    exact le_of_mul_le_mul_left h3 ha
  have h4 := mul_nonneg hx (sub_nonneg.2 h2)
  have h5 : 0 ≤ y * (U + (1 - p) * r.g) :=
    mul_nonneg hy (add_nonneg hU0 (mul_nonneg (sub_nonneg.2 hp1) r3.le))
  have h6 : turnover b r x y + p * velocityX a r x y + 1 * velocityY b r x y =
      U - x * (U + p * (r.d + r.f) - r.f) - y * (U + (1 - p) * r.g) := by
    simp only [turnover, velocityX, velocityY]; linear_combination (1 - x - y) * hpa
  rw [h6]; linarith

lemma capFunction_pos {a : ℝ} {r : Rates} (ha : 0 < a) (hr : ∀ i, 0 < r i) : 0 < capFunction a r := by
  have r0 : 0 < r.d := hr 0
  have r2 : 0 < r.f := hr 2
  unfold capFunction; positivity

lemma capFunction_le {a : ℝ} {r : Rates} (ha : 0 < a) (hr : ∀ i, 0 < r i) : capFunction a r ≤ a := by
  have r0 : 0 < r.d := hr 0
  have r2 : 0 < r.f := hr 2
  unfold capFunction
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos ha ha, mul_pos ha r0]

theorem theorem_6_1_cap_proof (a b α : ℝ) (ha : 0 < a) (E₀ E₁ : ℝ) (hE : E₀ ≤ E₁)
    (rates : ℝ → Rates) (hrates : rates = foleyRates α ∨ rates = clippedRates α) :
    ∃ U, IsGreatest ((fun E => capFunction a (rates E)) '' Icc E₀ E₁) U ∧
      ∀ (E : ℝ → ℝ) (T : ℝ) (x y : ℝ → ℝ), Measurable E → (∀ t, E t ∈ Icc E₀ E₁) → 0 < T →
        IsPeriodic a b (fun t => rates (E t)) T x y →
        meanTurnover b (fun t => rates (E t)) T x y ≤ U := by
  have hc : Continuous rates := by
    rcases hrates with rfl | rfl
    · exact continuous_foley α
    · exact continuous_clipped α
  have hpos : ∀ E i, 0 < rates E i := by
    rcases hrates with rfl | rfl
    · exact foley_pos α
    · exact clipped_pos α
  have hci : ∀ i, Continuous fun E => rates E i := fun i => (continuous_apply i).comp hc
  have h0 := hci 0
  have h2 := hci 2
  have hcap : Continuous fun E => capFunction a (rates E) := by
    refine Continuous.div ?_ ?_ fun E => ?_
    · simp only [Rates.f]; fun_prop
    · simp only [Rates.d, Rates.f]; fun_prop
    · have r0 : 0 < (rates E).d := hpos E 0
      have r2 : 0 < (rates E).f := hpos E 2
      positivity
  obtain ⟨U, hU⟩ := (isCompact_Icc.image hcap).exists_isGreatest ((nonempty_Icc.2 hE).image _)
  refine ⟨U, hU, fun E T x y hEm hEI hT hsol => ?_⟩
  obtain ⟨E', hE', hUE⟩ := hU.1
  have hU0 : 0 ≤ U := by rw [← hUE]; exact (capFunction_pos ha (hpos E')).le
  have hUa : U ≤ a := by rw [← hUE]; exact capFunction_le ha (hpos E')
  have hprot : IsProtocol fun t => rates (E t) := by
    refine ⟨hc.measurable.comp hEm, ?_⟩
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := E₀) (b := E₁)).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨B, fun t i => (norm_le_pi_norm (rates (E t)) i).trans (hB _ (hEI t))⟩
  exact hsol.mean_le hprot hT fun t ht =>
    cap_pointwise ha (hpos _) (hsol.1.coverage t ht) (hU.2 ⟨E t, hEI t, rfl⟩) hUa hU0

/-! ## The place of the maximum -/

/-- `(a + d) / f`, the function that is minimal where the cap function is maximal. -/
noncomputable def loss (a α E : ℝ) : ℝ := (a + (foleyRates α E).d) / (foleyRates α E).f

lemma cap_eq_loss (a α E : ℝ) (ha : 0 < a) : capFunction a (foleyRates α E) = a / (1 + loss a α E) := by
  have h0 : 0 < (foleyRates α E).d := foley_pos α E 0
  have h2 : 0 < (foleyRates α E).f := foley_pos α E 2
  unfold capFunction loss; field_simp; ring

lemma loss_pos (a α E : ℝ) (ha : 0 < a) : 0 < loss a α E := by
  have h0 : 0 < (foleyRates α E).d := foley_pos α E 0
  have h2 : 0 < (foleyRates α E).f := foley_pos α E 2
  unfold loss; positivity

lemma cap_le_of_loss {a α E E' : ℝ} (ha : 0 < a) (h : loss a α E ≤ loss a α E') :
    capFunction a (foleyRates α E') ≤ capFunction a (foleyRates α E) := by
  rw [cap_eq_loss a α E ha, cap_eq_loss a α E' ha]
  have := loss_pos a α E ha
  exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)

lemma cap_lt_of_loss {a α E E' : ℝ} (ha : 0 < a) (h : loss a α E < loss a α E') :
    capFunction a (foleyRates α E') < capFunction a (foleyRates α E) := by
  rw [cap_eq_loss a α E ha, cap_eq_loss a α E' ha]
  have := loss_pos a α E ha
  exact div_lt_div_of_pos_left ha (by linarith) (by linarith)

lemma loss_eq (a α E : ℝ) : loss a α E =
    a * Real.exp (α * kap * E + (bet - lam13 - 1.4 * α * kap)) +
      1 * Real.exp ((α - 2) * kap * E + (bet + 1.4 * (1 - α) * kap)) := by
  unfold loss
  rw [add_div, foley_d, foley_f, ← Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, one_mul]
  congr 2
  · congr 1; ring
  · congr 1; ring

lemma convexOn_loss {a : ℝ} (ha : 0 < a) (α : ℝ) : ConvexOn ℝ univ (loss a α) :=
  ((convexOn_exp_affine ha.le _ _).add (convexOn_exp_affine zero_le_one _ _)).congr
    fun E _ => (loss_eq a α E).symm

/-- The strict minimum of the loss. -/
lemma loss_min {a α E : ℝ} (hα : α ∈ Ioo 0 1) (ha : 0 < a)
    (hE : (foleyRates α E).d = a * α / (2 - α)) {E' : ℝ} (hne : E' ≠ E) :
    loss a α E < loss a α E' := by
  have h2 : 0 < (foleyRates α E).f := foley_pos α E 2
  have h0 : 0 < (foleyRates α E).d := foley_pos α E 0
  have hα2 : 0 < 2 - α := by linarith [hα.2]
  set u := kap * (E' - E) with hu
  have hu0 : u ≠ 0 := mul_ne_zero kap_pos.ne' (sub_ne_zero.2 hne)
  have hd : (foleyRates α E').d / (foleyRates α E').f =
      (foleyRates α E).d * Real.exp ((α - 2) * u) / (foleyRates α E).f := by
    rw [foley_d, foley_d, foley_f, foley_f, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_sub]
    congr 1; rw [hu]; ring
  have hf : 1 / (foleyRates α E').f = Real.exp (α * u) / (foleyRates α E).f := by
    rw [foley_f, foley_f, one_div, ← Real.exp_neg, ← Real.exp_sub]
    congr 1; rw [hu]; ring
  have h3 : loss a α E' = (a * Real.exp (α * u) + (foleyRates α E).d * Real.exp ((α - 2) * u)) /
      (foleyRates α E).f := by
    unfold loss
    rw [add_div, hd, div_eq_mul_one_div a, hf]; ring
  rw [h3]
  unfold loss
  refine div_lt_div_of_pos_right ?_ h2
  have h4 := Real.add_one_lt_exp (mul_ne_zero hα.1.ne' hu0)
  have h5 := Real.add_one_lt_exp (mul_ne_zero (by linarith : α - 2 ≠ 0) hu0)
  have h6 : (foleyRates α E).d * (2 - α) = a * α := by rw [hE]; field_simp
  have h7 := mul_lt_mul_of_pos_left h4 ha
  have h8 := mul_lt_mul_of_pos_left h5 h0
  have h9 : a * (α * u + 1) + (foleyRates α E).d * ((α - 2) * u + 1) = a + (foleyRates α E).d := by
    linear_combination (-u) * h6
  linarith

lemma exists_energy_d (α : ℝ) {z : ℝ} (hz : 0 < z) : ∃ E, (foleyRates α E).d = z := by
  refine ⟨(lam13 + 1.4 * kap - Real.log z) / (2 * kap), ?_⟩
  rw [foley_d, mul_div_cancel₀ _ (mul_pos two_pos kap_pos).ne', sub_sub_cancel, Real.exp_log hz]

lemma energy_le_of_d {α E E' : ℝ} (h : (foleyRates α E').d ≤ (foleyRates α E).d) : E ≤ E' := by
  rw [foley_d, foley_d, Real.exp_le_exp] at h
  exact le_of_mul_le_mul_left (by linarith) (mul_pos two_pos kap_pos)

theorem theorem_6_1_maximizer_proof (a α : ℝ) (ha : 0 < a) (hα : α ∈ Ioo 0 1) :
    (∃ E, (foleyRates α E).d = a * α / (2 - α) ∧ ∀ E', E' ≠ E →
      capFunction a (foleyRates α E') < capFunction a (foleyRates α E)) ∧
    ∀ E₀ E₁, E₀ ≤ E₁ → ∃ E ∈ Icc E₀ E₁,
      (foleyRates α E).d =
        max (foleyRates α E₁).d (min (a * α / (2 - α)) (foleyRates α E₀).d) ∧
      ∀ E' ∈ Icc E₀ E₁, capFunction a (foleyRates α E') ≤ capFunction a (foleyRates α E) := by
  have hα2 : 0 < 2 - α := by linarith [hα.2]
  obtain ⟨Es, hEs⟩ := exists_energy_d α (z := a * α / (2 - α))
    (div_pos (mul_pos ha hα.1) hα2)
  have hmin : ∀ E', loss a α Es ≤ loss a α E' := fun E' => by
    by_cases h : E' = Es
    · rw [h]
    · exact (loss_min hα ha hEs h).le
  refine ⟨⟨Es, hEs, fun E' h => cap_lt_of_loss ha (loss_min hα ha hEs h)⟩, fun E₀ E₁ hE => ?_⟩
  rw [← hEs]
  rcases le_total Es E₀ with h | h
  · refine ⟨E₀, left_mem_Icc.2 hE, ?_, fun E' hE' => cap_le_of_loss ha ?_⟩
    · rw [min_eq_right (foley_d_anti α h), max_eq_right (foley_d_anti α hE)]
    · have h1 := (convexOn_loss ha α).le_max_of_mem_Icc (mem_univ Es) (mem_univ E') ⟨h, hE'.1⟩
      rwa [max_eq_right (hmin E')] at h1
  rcases le_total Es E₁ with h' | h'
  · refine ⟨Es, ⟨h, h'⟩, ?_, fun E' _ => cap_le_of_loss ha (hmin E')⟩
    rw [min_eq_left (foley_d_anti α h), max_eq_right (foley_d_anti α h')]
  · refine ⟨E₁, right_mem_Icc.2 hE, ?_, fun E' hE' => cap_le_of_loss ha ?_⟩
    · rw [min_eq_left (foley_d_anti α h), max_eq_left (foley_d_anti α h')]
    · have h1 := (convexOn_loss ha α).le_max_of_mem_Icc (mem_univ E') (mem_univ Es) ⟨hE'.2, h'⟩
      rwa [max_eq_left (hmin E')] at h1

end NoPumping
