-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.TwoStroke

/-! # Theorem 5.2 (1) and (3): the two-stroke wave is optimal up to `O(1/K)`, and the separation -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

/-! ## The output of one stroke -/

/-- An integrand that is close to a derivative has an integral close to the increment. -/
lemma integral_near {g Φ Φ' : ℝ → ℝ} {S c : ℝ} (hS : 0 ≤ S) (hg : Continuous g) (hΦ : Continuous Φ')
    (hd : ∀ τ, HasDerivAt Φ (Φ' τ) τ) (hc : ∀ τ ∈ Icc 0 S, |g τ - Φ' τ| ≤ c) :
    |(∫ τ in (0 : ℝ)..S, g τ) - (Φ S - Φ 0)| ≤ c * S := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ) (hΦ.intervalIntegrable 0 S),
    ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hΦ.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun τ => g τ - Φ' τ) (C := c)
    (a := 0) (b := S) fun τ hτ => by
      rw [uIoc_of_le hS] at hτ; exact hc τ (Ioc_subset_Icc_self hτ)
  rwa [sub_zero, abs_of_nonneg hS] at h

section Output

variable {b ε K : ℝ} {r : Rates}

lemma continuous_component (b : ℝ) (r : Rates) (p : Vec 3) (i : Fin 3) :
    Continuous fun τ => flow (cycleGen b r) τ p i := (continuous_apply i).comp (continuous_flow _ _)

lemma phase_turnover (hb : 0 ≤ b) (hr : ∀ i, 0 ≤ r i) {p : Vec 3} (hp : IsProb p) {τ : ℝ} (hτ : 0 ≤ τ) :
    turnover b r (flow (cycleGen b r) τ p 1) (flow (cycleGen b r) τ p 2) =
      r.e * flow (cycleGen b r) τ p 2 - b * flow (cycleGen b r) τ p 0 := by
  have h := (phase_facts hb hr hp hτ).2.2
  unfold turnover; linear_combination b * h

lemma strong_output (hb : 0 ≤ b) (hε : 0 ≤ ε) (hr : ∀ i, 0 ≤ r i) (hd : r.d ≤ ε) (he : r.e ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) {p : Vec 3} (hp : IsProb p) :
    |(∫ τ in (0 : ℝ)..t, turnover b r (flow (cycleGen b r) τ p 1) (flow (cycleGen b r) τ p 2)) -
      (b / (1 + b) * flow (cycleGen b r) t p 0 - b / (1 + b) * p 0)| ≤ 3 * ε * t := by
  have h0 : 0 ≤ r.d := hr 0
  have h1 : 0 ≤ r.e := hr 1
  have hr1 : (0 : ℝ) < 1 + b := by positivity
  have hq0 : 0 ≤ b / (1 + b) := by positivity
  have hq1 : b / (1 + b) ≤ 1 := by rw [div_le_one hr1]; linarith
  have c1 := continuous_component b r p 1
  have c2 := continuous_component b r p 2
  have c0 := continuous_component b r p 0
  have h := integral_near (S := t) (c := 3 * ε)
    (g := fun τ => turnover b r (flow (cycleGen b r) τ p 1) (flow (cycleGen b r) τ p 2))
    (Φ := fun τ => b / (1 + b) * flow (cycleGen b r) τ p 0)
    (Φ' := fun τ => b / (1 + b) * (-((1 + b) * flow (cycleGen b r) τ p 0) +
      r.d * flow (cycleGen b r) τ p 1 + r.e * flow (cycleGen b r) τ p 2))
    ht (by unfold turnover; fun_prop) (by fun_prop)
    (fun τ => (phase_deriv b r p τ).1.const_mul _) fun τ hτ => by
      obtain ⟨⟨a0, a1, a2⟩, ⟨d0, d1, d2⟩, -⟩ := phase_facts hb hr hp hτ.1
      rw [phase_turnover hb hr hp hτ.1]
      have k1 := small_mul h0 hd a1 d1
      have k2 := small_mul h1 he a2 d2
      have h6 : b / (1 + b) * (1 + b) = b := by field_simp
      have h7 : r.e * flow (cycleGen b r) τ p 2 - b * flow (cycleGen b r) τ p 0 -
          b / (1 + b) * (-((1 + b) * flow (cycleGen b r) τ p 0) + r.d * flow (cycleGen b r) τ p 1 +
            r.e * flow (cycleGen b r) τ p 2) = r.e * flow (cycleGen b r) τ p 2 -
          b / (1 + b) * (r.d * flow (cycleGen b r) τ p 1 + r.e * flow (cycleGen b r) τ p 2) := by
        linear_combination flow (cycleGen b r) τ p 0 * h6
      rw [h7]
      have k3 : 0 ≤ b / (1 + b) * (r.d * flow (cycleGen b r) τ p 1 + r.e * flow (cycleGen b r) τ p 2) :=
        mul_nonneg hq0 (add_nonneg k1.1 k2.1)
      have k4 : b / (1 + b) * (r.d * flow (cycleGen b r) τ p 1 + r.e * flow (cycleGen b r) τ p 2) ≤
          1 * (ε + ε) := mul_le_mul hq1 (add_le_add k1.2 k2.2) (add_nonneg k1.1 k2.1) zero_le_one
      rw [abs_le]; constructor <;> linarith [k2.1, k2.2]
  simpa only [flow_zero] using h

lemma weak_output (hb : 0 ≤ b) (hε : 0 ≤ ε) (hr : ∀ i, 0 ≤ r i) (he : r.e = 1) (hf : r.f = ε) (hg : r.g ≤ ε)
    {s : ℝ} (hs : 0 ≤ s) {p : Vec 3} (hp : IsProb p) :
    |(∫ τ in (0 : ℝ)..s, turnover b r (flow (cycleGen b r) τ p 1) (flow (cycleGen b r) τ p 2)) -
      (p 2 - flow (cycleGen b r) s p 2)| ≤ ε * s := by
  have h3 : 0 ≤ r.g := hr 3
  have c1 := continuous_component b r p 1
  have c2 := continuous_component b r p 2
  have c0 := continuous_component b r p 0
  have h := integral_near (S := s) (c := ε)
    (g := fun τ => turnover b r (flow (cycleGen b r) τ p 1) (flow (cycleGen b r) τ p 2))
    (Φ := fun τ => -flow (cycleGen b r) τ p 2)
    (Φ' := fun τ => -(b * flow (cycleGen b r) τ p 0 +
      r.f * flow (cycleGen b r) τ p 1 - (r.e + r.g) * flow (cycleGen b r) τ p 2))
    hs (by unfold turnover; fun_prop) (by fun_prop)
    (fun τ => (phase_deriv b r p τ).2.2.neg) fun τ hτ => by
      obtain ⟨⟨a0, a1, a2⟩, ⟨d0, d1, d2⟩, -⟩ := phase_facts hb hr hp hτ.1
      rw [phase_turnover hb hr hp hτ.1, he, hf]
      have k1 := small_mul hε le_rfl a1 d1
      have k2 := small_mul h3 hg a2 d2
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  simp only [flow_zero] at h
  rw [show p 2 - flow (cycleGen b r) s p 2 = -flow (cycleGen b r) s p 2 - -p 2 by ring]
  exact h

end Output

/-- The integral of the turnover over both phases. -/
lemma twoPhase_output {b t s : ℝ} {r₁ r₂ : Rates} (hb : 0 ≤ b) (h1 : ∀ i, 0 < r₁ i) (h2 : ∀ i, 0 < r₂ i)
    (ht : 0 < t) (hs : 0 < s) {p : Vec 3} (hp : IsProb p) :
    ∫ τ in (0 : ℝ)..(t + s), turnover b (twoPhase r₁ r₂ t τ) (path b r₁ r₂ t p τ 1) (path b r₁ r₂ t p τ 2) =
      (∫ τ in (0 : ℝ)..t, turnover b r₁ (flow (cycleGen b r₁) τ p 1) (flow (cycleGen b r₁) τ p 2)) +
      ∫ τ in (0 : ℝ)..s, turnover b r₂ (flow (cycleGen b r₂) τ (flow (cycleGen b r₁) t p) 1)
        (flow (cycleGen b r₂) τ (flow (cycleGen b r₁) t p) 2) := by
  have hT : 0 ≤ t + s := by positivity
  have hint := (path_solution hb h1 h2 ht.le hp (t + s)).integrable_turnover (isProtocol_twoPhase r₁ r₂ t) hT
  have hi1 := hint.mono_set (show uIcc 0 t ⊆ uIcc 0 (t + s) by
    rw [uIcc_of_le ht.le, uIcc_of_le hT]; exact Icc_subset_Icc_right (by linarith))
  have hi2 := hint.mono_set (show uIcc t (t + s) ⊆ uIcc 0 (t + s) by
    rw [uIcc_of_le (by linarith), uIcc_of_le hT]; exact Icc_subset_Icc_left ht.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne t] with τ hne hτ
    rw [uIoc_of_le ht.le] at hτ
    simp only [twoPhase, path, ite_eq_left hτ.2, ite_eq_left (lt_of_le_of_ne hτ.2 hne)]
  · have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := s) (fun τ =>
      turnover b (twoPhase r₁ r₂ t τ) (path b r₁ r₂ t p τ 1) (path b r₁ r₂ t p τ 2)) t
    rw [add_zero] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le hs.le] at hτ
    have h4 : ¬ t + τ ≤ t := by linarith [hτ.1]
    have h5 : ¬ t + τ < t := by linarith [hτ.1]
    simp only [twoPhase, path, ite_eq_right h4, ite_eq_right h5, add_sub_cancel_left]

/-! ## The rates of the wave -/

lemma twoStroke_eq (K t : ℝ) : twoStroke K t = twoPhase (bepRates K K K) (bepRates K K 1) t := by
  ext τ i; unfold twoStroke twoPhase; split_ifs <;> rfl

lemma strong_rates {K : ℝ} (hK : 1 ≤ K) : (bepRates K K K).d ≤ 1 / K ∧ (bepRates K K K).e ≤ 1 / K ∧
    (bepRates K K K).f = 1 ∧ (bepRates K K K).g ≤ 1 / K := by
  have hK0 : 0 < K := by linarith
  have h2 : K ≤ K ^ 4 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hK0.le
      _ = K ^ 4 := by ring
  have h3 : K ≤ K * K * K := by nlinarith [mul_pos hK0 hK0]
  refine ⟨le_of_eq ?_, ?_, ?_, ?_⟩
  · change K / K ^ 2 = 1 / K; field_simp
  · change (K ^ 4)⁻¹ ≤ 1 / K
    rw [← one_div]; exact one_div_le_one_div_of_le hK0 h2
  · change K / K = 1; exact div_self hK0.ne'
  · change 1 / (K * K * K) ≤ 1 / K; exact one_div_le_one_div_of_le hK0 h3

lemma weak_rates {K : ℝ} (hK : 1 ≤ K) : (bepRates K K 1).d = K ∧ (bepRates K K 1).e = 1 ∧
    (bepRates K K 1).f = 1 / K ∧ (bepRates K K 1).g ≤ 1 / K := by
  have hK0 : 0 < K := by linarith
  refine ⟨?_, ?_, rfl, ?_⟩
  · change K / 1 ^ 2 = K; simp
  · change ((1 : ℝ) ^ 4)⁻¹ = 1; simp
  · change 1 / (K * K * 1) ≤ 1 / K; exact one_div_le_one_div_of_le hK0 (by nlinarith)

/-! ## The mean turnover of the wave -/

/-- The periodic state of the wave is close to the one of the ideal cycle, and so is the output. -/
lemma wave_estimate (b : ℝ) (hb : 0 ≤ b) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hmax : cycleRate b t s = rho b) : ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ p : Vec 3, IsProb p →
      flow (cycleGen b (bepRates K K 1)) s (flow (cycleGen b (bepRates K K K)) t p) = p →
      |meanTurnover b (twoPhase (bepRates K K K) (bepRates K K 1) t) (t + s)
        (fun τ => path b (bepRates K K K) (bepRates K K 1) t p τ 1)
        (fun τ => path b (bepRates K K K) (bepRates K K 1) t p τ 2) - rho b| ≤ C * (1 / K) := by
  have hr1 : (0 : ℝ) < 1 + b := by positivity
  have hT : 0 < t + s := by positivity
  set w := Real.exp (-((1 + b) * s)) with hw
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  have hw1 : w ≤ 1 := by rw [hw, Real.exp_le_one_iff]; nlinarith
  have hden := cycleRate_den_pos hb ht hs
  rw [← hw] at hden
  set Den := 1 - (1 - strokeP b t) * w with hDen
  set c0 := 2 + 1 / s with hc0
  set c1 := (2 + 3 * b + (1 + b) * b) * s + b + (2 + 1 / s) with hc1
  set c2 := 2 * t + (2 * t + 1) * t + c0 with hc2
  set c3 := 3 * t + s + 2 * t + c2 + c0 with hc3
  have hc0' : 0 ≤ c0 := by positivity
  have hc1' : 0 ≤ c1 := by positivity
  have hc2' : 0 ≤ c2 := by positivity
  have hc3' : 0 ≤ c3 := by positivity
  refine ⟨(c3 + (c1 + c2) / Den) / (t + s), by positivity, fun K hK p hp hper => ?_⟩
  have hK0 : 0 < K := by linarith
  set ε := 1 / K with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hK0]; exact hK
  have hKε : K * ε = 1 := by rw [hε]; field_simp
  have hpos : ∀ q ∈ Icc 1 K, ∀ i, 0 < bepRates K K q i := fun q hq => (theorem_5_2_rates_proof K hK q hq).2.1
  have hP1 := hpos K ⟨hK, le_rfl⟩
  have hP2 := hpos 1 ⟨le_rfl, hK⟩
  obtain ⟨s1, s2, s3, s4⟩ := strong_rates hK
  obtain ⟨w1, w2, w3, w4⟩ := weak_rates hK
  set r₁ := bepRates K K K
  set r₂ := bepRates K K 1
  have hA := isGenerator_cycle hb fun i => (hP1 i).le
  set q := flow (cycleGen b r₁) t p with hq
  have hqP : IsProb q := hA.flow_prob ht.le hp
  obtain ⟨hv, hx⟩ := strong_stroke hb hε0.le (fun i => (hP1 i).le) s1 s2 s3 s4 ht.le hp
  obtain ⟨hx0, hy0⟩ := weak_stroke hb hε0 hε1 hKε (fun i => (hP2 i).le) w1 w2 w3 w4 hs hqP
  have ho1 := strong_output hb hε0.le (fun i => (hP1 i).le) s1 s2 ht.le hp
  have ho2 := weak_output hb hε0.le (fun i => (hP2 i).le) w2 w3 w4 hs.le hqP
  rw [← hq] at hv hx ho1
  rw [hper] at hx0 hy0 ho2
  rw [← hw] at hy0
  have hpsum := hp.2
  have hqsum := hqP.2
  rw [Fin.sum_univ_three] at hpsum hqsum
  have hp1 : 0 ≤ p 1 := hp.1 1
  -- the second coverage after the strong stroke
  have hPeq := strokeP_eq hb t
  have het : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hx0' : 0 ≤ Real.exp (-t) * p 1 ∧ Real.exp (-t) * p 1 ≤ c0 * ε :=
    ⟨mul_nonneg (Real.exp_pos _).le hp1, by nlinarith [(Real.exp_pos (-t)).le]⟩
  have hy1 : |q 2 - 1 + p 0 * (1 - strokeP b t)| ≤ c2 * ε := by
    have h1 : q 2 - 1 + p 0 * (1 - strokeP b t) =
        -(q 0 - Real.exp (-((1 + b) * t)) * p 0) - (q 1 - p 0 * inflow b t - Real.exp (-t) * p 1) -
          Real.exp (-t) * p 1 := by rw [hPeq]; linear_combination hqsum
    obtain ⟨a1, a2⟩ := abs_le.1 hv
    obtain ⟨b1, b2⟩ := abs_le.1 hx
    have h2 : c2 * ε = 2 * ε * t + (2 * ε * t + ε) * t + c0 * ε := by rw [hc2]; ring
    rw [h1, h2, abs_le]; constructor <;> linarith [hx0'.1, hx0'.2]
  -- the vacancy at the start of the period
  have hv0 : |p 0 * Den - (1 - w) / (1 + b)| ≤ (c1 + c2) * ε := by
    have h1 : p 0 * Den - (1 - w) / (1 + b) =
        -((1 - p 0) - b / (1 + b) - w * (q 2 - b / (1 + b))) - w * (q 2 - 1 + p 0 * (1 - strokeP b t)) := by
      rw [hDen]; field_simp; ring
    obtain ⟨a1, a2⟩ := abs_le.1 hy0
    obtain ⟨b1, b2⟩ := abs_le.1 hy1
    have h2 : |w * (q 2 - 1 + p 0 * (1 - strokeP b t))| ≤ c2 * ε := by
      rw [abs_mul, abs_of_nonneg hw0]
      calc w * |q 2 - 1 + p 0 * (1 - strokeP b t)| ≤ 1 * (c2 * ε) :=
            mul_le_mul hw1 hy1 (abs_nonneg _) zero_le_one
        _ = c2 * ε := one_mul _
    obtain ⟨d1, d2⟩ := abs_le.1 h2
    rw [h1, add_mul, abs_le]; constructor <;> linarith
  -- the output
  have hout : |(∫ τ in (0 : ℝ)..(t + s), turnover b (twoPhase r₁ r₂ t τ) (path b r₁ r₂ t p τ 1)
      (path b r₁ r₂ t p τ 2)) - p 0 * strokeL b t| ≤ c3 * ε := by
    rw [twoPhase_output hb hP1 hP2 ht hs hp, ← hq]
    set I1 := ∫ τ in (0 : ℝ)..t, turnover b r₁ (flow (cycleGen b r₁) τ p 1) (flow (cycleGen b r₁) τ p 2)
    set I2 := ∫ τ in (0 : ℝ)..s, turnover b r₂ (flow (cycleGen b r₂) τ q 1) (flow (cycleGen b r₂) τ q 2)
    have hC : (1 + b) * strokeC b t = b * (1 - Real.exp (-((1 + b) * t))) := by
      unfold strokeC; field_simp
    have hC' : strokeC b t = b / (1 + b) * (1 - Real.exp (-((1 + b) * t))) := rfl
    have h1 : I1 + I2 - p 0 * strokeL b t =
        (I1 - (b / (1 + b) * q 0 - b / (1 + b) * p 0)) + (I2 - (q 2 - p 2)) +
          b / (1 + b) * (q 0 - Real.exp (-((1 + b) * t)) * p 0) +
          (q 2 - 1 + p 0 * (1 - strokeP b t)) + p 1 := by
      have h2 : strokeP b t = strokeC b t + strokeL b t := rfl
      rw [h2, hC']; linear_combination -hpsum
    have hq0 : 0 ≤ b / (1 + b) := by positivity
    have hq1 : b / (1 + b) ≤ 1 := by rw [div_le_one hr1]; linarith
    have h3 : |b / (1 + b) * (q 0 - Real.exp (-((1 + b) * t)) * p 0)| ≤ 2 * ε * t := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc _ ≤ 1 * (2 * ε * t) := mul_le_mul hq1 hv (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    obtain ⟨a1, a2⟩ := abs_le.1 ho1
    obtain ⟨b1, b2⟩ := abs_le.1 ho2
    obtain ⟨d1, d2⟩ := abs_le.1 h3
    obtain ⟨e1, e2⟩ := abs_le.1 hy1
    have h4 : c3 * ε = 3 * ε * t + ε * s + 2 * ε * t + c2 * ε + c0 * ε := by rw [hc3]; ring
    rw [h1, h4, abs_le]; constructor <;> linarith
  -- comparison with the ideal cycle
  have hL0 := strokeL_nonneg b ht.le
  have hL1 : strokeL b t ≤ 1 := (strokeL_le_Q hb ht.le).trans (strokeQ_le_one t)
  have hrho : rho b * (t + s) * Den = strokeL b t * ((1 - w) / (1 + b)) := by
    rw [← hmax]; unfold cycleRate; rw [← hw, ← hDen]; field_simp
  have hcmp : |p 0 * strokeL b t - rho b * (t + s)| ≤ (c1 + c2) / Den * ε := by
    have h1 : (p 0 * strokeL b t - rho b * (t + s)) * Den =
        strokeL b t * (p 0 * Den - (1 - w) / (1 + b)) := by linear_combination -hrho
    have h2 : |p 0 * strokeL b t - rho b * (t + s)| * Den ≤ (c1 + c2) * ε := by
      rw [← abs_of_pos hden, ← abs_mul, h1, abs_mul, abs_of_nonneg hL0]
      calc _ ≤ 1 * ((c1 + c2) * ε) := mul_le_mul hL1 hv0 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; exact h2
  unfold meanTurnover
  set I := ∫ τ in (0 : ℝ)..(t + s), turnover b (twoPhase r₁ r₂ t τ) (path b r₁ r₂ t p τ 1)
      (path b r₁ r₂ t p τ 2)
  have h1 : (t + s)⁻¹ * I - rho b = (t + s)⁻¹ * ((I - p 0 * strokeL b t) +
      (p 0 * strokeL b t - rho b * (t + s))) := by field_simp; ring
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hT), inv_mul_le_iff₀ hT]
  have h2 : (t + s) * ((c3 + (c1 + c2) / Den) / (t + s) * ε) = c3 * ε + (c1 + c2) / Den * ε := by
    field_simp
  rw [h2]
  exact (abs_add_le _ _).trans (add_le_add hout hcmp)

theorem theorem_5_2_two_stroke_proof (b : ℝ) (hb : 0 ≤ b) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hmax : cycleRate b t s = rho b) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ x y, IsPeriodic 1 b (twoStroke K t) (t + s) x y ∧
        (∀ x' y', IsPeriodic 1 b (twoStroke K t) (t + s) x' y' →
          EqOn x' x (Icc 0 (t + s)) ∧ EqOn y' y (Icc 0 (t + s))) ∧
        |meanTurnover b (twoStroke K t) (t + s) x y - rho b| ≤ C / K ∧
        ∀ (r : ℝ → Rates) (T : ℝ) (x' y' : ℝ → ℝ), IsProtocol r → (∀ τ, r τ ∈ allowedRates K) →
          0 < T → IsPeriodic 1 b r T x' y' →
          meanTurnover b r T x' y' ≤ meanTurnover b (twoStroke K t) (t + s) x y + C / K := by
  obtain ⟨C, hC, hest⟩ := wave_estimate b hb t s ht hs hmax
  set c := max 1 b * capC b + (1 + b) with hc
  have hc0 : 0 ≤ c := by
    have h1 := one_le_capC hb
    have h2 : (1 : ℝ) ≤ max 1 b := le_max_left _ _
    have : 0 ≤ max 1 b * capC b := mul_nonneg (by linarith) (by linarith)
    rw [hc]; positivity
  refine ⟨C + c, 1, one_pos, fun K hK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hpos : ∀ q ∈ Icc 1 K, ∀ i, 0 < bepRates K K q i := fun q hq => (theorem_5_2_rates_proof K hK q hq).2.1
  obtain ⟨p, hp, hper, hsol, huniq⟩ := twoPhase_periodic hb (hpos K ⟨hK, le_rfl⟩) (hpos 1 ⟨le_rfl, hK⟩) ht hs
  have hmean := hest K hK p hp hper
  rw [← twoStroke_eq] at hsol huniq hmean
  have hCK : C * (1 / K) = C / K := by ring
  have hcK : 0 ≤ c / K := div_nonneg hc0 hK0.le
  rw [hCK] at hmean
  refine ⟨_, _, hsol, huniq, by rw [add_div]; linarith, fun r T x' y' hr hall hT hper' => ?_⟩
  have h1 := theorem_5_1_all_waveforms_proof b K hb hK0 r hr hall T hT x' y' hper'
  have h2 : bellmanCap b K = rho b + c / K := by
    rw [bellmanCap_eq, hc]; unfold price; ring
  have h3 := (abs_le.1 hmean).1
  rw [add_div]; linarith

/-! ## The separation -/

lemma meanTurnover_congr {b T : ℝ} {r : ℝ → Rates} {x y x' y' : ℝ → ℝ} (hT : 0 ≤ T)
    (hx : EqOn x' x (Icc 0 T)) (hy : EqOn y' y (Icc 0 T)) :
    meanTurnover b r T x' y' = meanTurnover b r T x y := by
  unfold meanTurnover
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hT] at hτ
  simp only [hx hτ, hy hτ]

theorem theorem_5_2_separation_proof (b : ℝ) (hb : 0 ≤ b) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hmax : cycleRate b t s = rho b) (x y : ℝ → ℝ → ℝ)
    (hsol : ∀ᶠ K in atTop, IsPeriodic 1 b (twoStroke K t) (t + s) (x K) (y K)) :
    let S := fun K => sSup (stationaryTurnovers 1 b
      (closure (convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K))))
    let J := fun K => meanTurnover b (twoStroke K t) (t + s) (x K) (y K)
    (∀ᶠ K in atTop, 0 < S K ∧ S K ≤ fastCap b K) ∧
      (b = 0 → Tendsto (fun K => J K / S K / Real.sqrt K) atTop (𝓝 (2 * rho 0))) ∧
      (0 < b → Tendsto (fun K => J K / S K / K) atTop (𝓝 (b * rho b))) := by
  intro S J
  -- the fast mixtures
  have hSle : ∀ K, 1 ≤ K → ∀ j ∈ stationaryTurnovers 1 b
      (closure (convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K))), j ≤ fastCap b K := by
    rintro K hK j ⟨r, hr, x, y, hst, rfl⟩
    refine (theorem_5_1_fast_proof b K hb (by linarith)).1 _ ⟨r, ?_, x, y, hst, rfl⟩
    refine closure_mono (convexHull_mono ?_) hr
    rintro _ ⟨q, hq, rfl⟩; exact (theorem_5_2_rates_proof K hK q hq).1
  have hmix : ∀ K, 1 + b < K → staticFlux 1 b (bepMixture b K) ∈ stationaryTurnovers 1 b
      (closure (convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K))) := by
    intro K hK
    have hK1 : 1 ≤ K := by linarith
    obtain ⟨x, y, hst, hflux, -⟩ := (theorem_5_2_mixture_proof b hb).1 K hK
    refine ⟨_, subset_closure ?_, x, y, hst, hflux.symm⟩
    obtain ⟨hw0, hw1⟩ := mixture_weight hb hK
    have h1 : bepRates K K 1 ∈ convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K) :=
      subset_convexHull ℝ _ ⟨1, ⟨le_rfl, hK1⟩, rfl⟩
    have h2 : bepRates K K K ∈ convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K) :=
      subset_convexHull ℝ _ ⟨K, ⟨hK1, le_rfl⟩, rfl⟩
    exact convex_convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K) h1 h2 hw0.le (sub_nonneg.2 hw1.le)
      (by ring)
  have hSge : ∀ K, 1 + b < K → staticFlux 1 b (bepMixture b K) ≤ S K := fun K hK =>
    le_csSup ⟨_, hSle K (by linarith)⟩ (hmix K hK)
  have hSle' : ∀ K, 1 + b < K → S K ≤ fastCap b K := fun K hK =>
    csSup_le ⟨_, hmix K hK⟩ (hSle K (by linarith))
  have hcap : ∀ K, 0 < K → 0 < fastCap b K := fun K hK => fastCap_pos hb hK
  have hlim := (theorem_5_2_mixture_proof b hb).2
  have hratio : Tendsto (fun K => S K / fastCap b K) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 + b)] with K hK
      exact div_le_div_of_nonneg_right (hSge K hK) (hcap K (by linarith)).le
    · filter_upwards [eventually_gt_atTop (1 + b)] with K hK
      rw [div_le_one (hcap K (by linarith))]; exact hSle' K hK
  -- the wave
  have hJ : Tendsto J atTop (𝓝 (rho b)) := by
    obtain ⟨C, K₀, hK₀, hwave⟩ := theorem_5_2_two_stroke_proof b hb t s ht hs hmax
    have h0 : Tendsto (fun K : ℝ => C / K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [hsol, eventually_ge_atTop K₀] with K hper hK
    obtain ⟨x', y', -, huniq, hest, -⟩ := hwave K hK
    obtain ⟨e1, e2⟩ := huniq _ _ hper
    rw [Real.dist_eq]
    change |meanTurnover b (twoStroke K t) (t + s) (x K) (y K) - rho b| ≤ C / K
    rw [meanTurnover_congr (by positivity) e1 e2]; exact hest
  have hJq : Tendsto (fun K => J K / (S K / fastCap b K)) atTop (𝓝 (rho b)) := by
    have h1 := hJ.div hratio one_ne_zero
    rw [div_one] at h1; exact h1
  have hSpos : ∀ᶠ K in atTop, 0 < S K := by
    filter_upwards [hratio.eventually (lt_mem_nhds one_half_lt_one), eventually_gt_atTop 0] with K hK hK0
    have := (lt_div_iff₀ (hcap K hK0)).1 hK
    linarith [mul_pos one_half_pos (hcap K hK0)]
  refine ⟨?_, fun hb0 => ?_, fun hb0 => ?_⟩
  · filter_upwards [hSpos, eventually_gt_atTop (1 + b)] with K h1 hK using ⟨h1, hSle' K hK⟩
  · subst hb0
    have h1 : Tendsto (fun K : ℝ => 2 / Real.sqrt K + 2) atTop (𝓝 2) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop).add_const 2
    have h2 := h1.mul hJq
    refine h2.congr' ?_
    filter_upwards [hSpos, eventually_gt_atTop 0] with K hSK hK
    have hsq : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have h3 : fastCap 0 K = 1 / (2 + 2 * Real.sqrt K) := by unfold fastCap; simp
    rw [h3]; field_simp
  · have h1 : Tendsto (fun K : ℝ => 2 / K + b + 2 * Real.sqrt (1 + b) / Real.sqrt K) atTop (𝓝 b) := by
      have h3 := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id).add_const b
      have h4 := h3.add ((tendsto_const_nhds (x := 2 * Real.sqrt (1 + b))).div_atTop Real.tendsto_sqrt_atTop)
      simpa using h4
    have h2 := h1.mul hJq
    refine h2.congr' ?_
    filter_upwards [hSpos, eventually_gt_atTop 0] with K hSK hK
    have hsq : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have hsq2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
    have h3 : 1 / fastCap b K = K * (2 / K + b + 2 * Real.sqrt (1 + b) / Real.sqrt K) := by
      unfold fastCap
      rw [one_div_one_div, Real.sqrt_mul (by positivity)]
      have h5 : K * (2 * Real.sqrt (1 + b) / Real.sqrt K) = 2 * (Real.sqrt (1 + b) * Real.sqrt K) := by
        nth_rewrite 1 [← hsq2]; field_simp
      rw [mul_add, mul_add, h5]; field_simp
    have hcapK := hcap K hK
    have h6 : 2 / K + b + 2 * Real.sqrt (1 + b) / Real.sqrt K = 1 / fastCap b K / K := by
      rw [h3]; field_simp
    rw [h6]; field_simp

end NoPumping
