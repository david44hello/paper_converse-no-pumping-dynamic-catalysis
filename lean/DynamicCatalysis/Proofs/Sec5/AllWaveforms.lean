-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.Bellman

/-! # Theorem 5.1 (2): all waveforms, all periods, and long-run averages -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-! ## The envelope -/

/-- The Bellman envelope. -/
noncomputable def envelope (b Λ x y : ℝ) : ℝ :=
  sSup {J | ∃ t s, 0 ≤ t ∧ 0 ≤ s ∧ J = branch b Λ t s x y}

lemma IsActive.envelope_eq {b Λ t s x y : ℝ} (h : IsActive b Λ t s x y) :
    envelope b Λ x y = branch b Λ t s x y :=
  IsGreatest.csSup_eq ⟨⟨t, s, h.1, h.2.1, rfl⟩, by
    rintro _ ⟨t', s', ht', hs', rfl⟩; exact h.2.2 t' s' ht' hs'⟩

section Envelope

variable {b Λ : ℝ}

lemma branch_le_envelope (hb : 0 ≤ b) (hΛ : 0 < Λ) {t s x y : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hxy : IsCoverage x y) : branch b Λ t s x y ≤ envelope b Λ x y := by
  obtain ⟨t₀, s₀, h⟩ := exists_active hb hΛ hxy
  rw [h.envelope_eq]; exact h.2.2 t s ht hs

lemma envelope_nonneg (hb : 0 ≤ b) (hΛ : 0 < Λ) {x y : ℝ} (hxy : IsCoverage x y) :
    0 ≤ envelope b Λ x y := by
  have := branch_le_envelope hb hΛ le_rfl le_rfl hxy
  rwa [branch_zero] at this

lemma envelope_le_one (hb : 0 ≤ b) (hΛ : 0 < Λ) {x y : ℝ} (hxy : IsCoverage x y) :
    envelope b Λ x y ≤ 1 := by
  obtain ⟨t, s, h⟩ := exists_active hb hΛ hxy
  rw [h.envelope_eq]
  have h1 := branch_le (Λ := Λ) hb h.1 h.2.1 hxy
  have h2 := mul_nonneg (rho_pos hb).le h.2.1
  have h3 := mul_nonneg hΛ.le h.1
  linarith

lemma envelope_lipschitz (hb : 0 ≤ b) (hΛ : 0 < Λ) {x y x' y' : ℝ} (h : IsCoverage x y)
    (h' : IsCoverage x' y') : envelope b Λ x y - envelope b Λ x' y' ≤ |x - x'| + |y - y'| := by
  obtain ⟨t, s, ha⟩ := exists_active hb hΛ h
  have h1 := branch_le_envelope hb hΛ ha.1 ha.2.1 h'
  have h2 := branch_affine b Λ t s x' y' x y
  have hX := slopeX_nonneg hb ha.2.1 ha.1
  have hYX := slope_sub_nonneg (t := t) hb ha.2.1
  have hY := slopeY_le_one hb ha.2.1 ha.1
  rw [ha.envelope_eq, h2]
  have h3 : slopeX b t s * (x - x') ≤ 1 * |x - x'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hX).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have h4 : slopeY b t s * (y - y') ≤ 1 * |y - y'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hY (abs_nonneg _))
  linarith

end Envelope

/-! ## Solutions are Lipschitz -/

lemma lipschitz_of_eq {T C : ℝ} {x g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, g s) (hC : ∀ t ∈ Icc 0 T, |g t| ≤ C) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |x t - x s| ≤ C * |t - s| := by
  intro s hs t ht
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hsub : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t := fun t ht =>
    hg.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have h1 : x t - x s = ∫ u in s..t, g u := by
    rw [h t ht, h s hs, ← intervalIntegral.integral_interval_sub_left (hsub t ht) (hsub s hs)]; ring
  rw [h1, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (C := C) fun u hu => ?_
  rw [Real.norm_eq_abs]
  refine hC u ?_
  have h2 := uIoc_subset_uIcc hu
  rw [mem_uIcc] at h2
  rcases h2 with h2 | h2
  · exact ⟨hs.1.trans h2.1, h2.2.trans ht.2⟩
  · exact ⟨ht.1.trans h2.1, h2.2.trans hs.2⟩

section Solution

variable {a b T : ℝ} {r : ℝ → Rates} {x y : ℝ → ℝ}

lemma IsCoverage.bounds {x y : ℝ} (h : IsCoverage x y) : x ≤ 1 ∧ y ≤ 1 ∧ 0 ≤ 1 - x - y ∧ 1 - x - y ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma velocity_bounds {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : Rates} (hB : ∀ i, |r i| ≤ B) {x y : ℝ}
    (h : IsCoverage x y) : |velocityX a r x y| ≤ a + 3 * B ∧ |velocityY b r x y| ≤ b + 3 * B := by
  obtain ⟨hx1, hy1, hv0, hv1⟩ := h.bounds
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hm : ∀ i, ∀ z, 0 ≤ z → z ≤ 1 → |r i * z| ≤ B := fun i z h0 h1 => by
    rw [abs_mul, abs_of_nonneg h0]
    calc |r i| * z ≤ B * 1 := mul_le_mul (hB i) h1 h0 hB0
      _ = B := mul_one B
  have h0 := abs_le.1 (hm 0 x h.1 hx1)
  have h1 := abs_le.1 (hm 1 y h.2.1 hy1)
  have h2 := abs_le.1 (hm 2 x h.1 hx1)
  have h3 := abs_le.1 (hm 3 y h.2.1 hy1)
  have ha1 : a * (1 - x - y) ≤ a * 1 := mul_le_mul_of_nonneg_left hv1 ha
  have ha0 := mul_nonneg ha hv0
  have hb1 : b * (1 - x - y) ≤ b * 1 := mul_le_mul_of_nonneg_left hv1 hb
  have hb0 := mul_nonneg hb hv0
  simp only [velocityX, velocityY, Rates.d, Rates.e, Rates.f, Rates.g]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma IsSolution.lipschitz (h : IsSolution a b r T x y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : IsProtocol r)
    (hT : 0 ≤ T) : ∃ C, 0 ≤ C ∧ (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |x t - x s| ≤ C * |t - s|) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |y t - y s| ≤ C * |t - s| := by
  obtain ⟨-, B, hB⟩ := id hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  refine ⟨a + b + 3 * B, by positivity, lipschitz_of_eq (h.integrable_x hr hT) h.equation_x fun t ht => ?_,
    lipschitz_of_eq (h.integrable_y hr hT) h.equation_y fun t ht => ?_⟩
  · linarith [(velocity_bounds ha hb (hB t) (h.coverage t ht)).1]
  · linarith [(velocity_bounds ha hb (hB t) (h.coverage t ht)).2]

/-- The envelope along a solution is absolutely continuous. -/
lemma IsSolution.absCont_envelope (h : IsSolution 1 b r T x y) (hb : 0 ≤ b) (hr : IsProtocol r)
    (hT : 0 ≤ T) {Λ : ℝ} (hΛ : 0 < Λ) :
    AbsolutelyContinuousOnInterval (fun t => envelope b Λ (x t) (y t)) 0 T := by
  obtain ⟨C, hC, hx, hy⟩ := h.lipschitz zero_le_one hb hr hT
  have h1 : LipschitzOnWith (2 * C).toNNReal (fun t => envelope b Λ (x t) (y t)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h2 := envelope_lipschitz hb hΛ (h.coverage t ht) (h.coverage s hs)
    have h3 := envelope_lipschitz hb hΛ (h.coverage s hs) (h.coverage t ht)
    have h4 := hx s hs t ht
    have h5 := hy s hs t ht
    rw [abs_sub_comm (x s), abs_sub_comm (y s)] at h3
    rw [abs_le]; constructor <;> linarith
  exact h1.absolutelyContinuousOnInterval

/-- **The integrated Bellman inequality** on `[0, T]`. -/
lemma IsSolution.bellman {K : ℝ} (h : IsSolution 1 b r T x y) (hb : 0 ≤ b) (hK : 0 < K)
    (hr : IsProtocol r) (hallowed : ∀ t, r t ∈ allowedRates K) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, turnover b (r t) (x t) (y t)) + envelope b (price b K) (x T) (y T) -
      envelope b (price b K) (x 0) (y 0) ≤ price b K * T + (1 + b) * ∫ t in (0 : ℝ)..T, (r t).e * x t := by
  have hΛ : 0 < price b K := (rho_pos hb).trans_le (rho_le_price hb hK)
  have hiT := h.integrable_turnover hr hT
  have hie : IntervalIntegrable (fun t => (r t).e * x t) volume 0 T := hr.integrable_mul 1 hT h.continuous_x
  have hdx := ae_hasDerivAt_of_eq hT (h.integrable_x hr hT) h.equation_x
  have hdy := ae_hasDerivAt_of_eq hT (h.integrable_y hr hT) h.equation_y
  have hmint : IntervalIntegrable (fun t => (price b K + (1 + b) * ((r t).e * x t)) -
      turnover b (r t) (x t) (y t)) volume 0 T :=
    (intervalIntegrable_const.add (hie.const_mul (1 + b))).sub hiT
  have hinc := increment_le_of_ae hT (h.absCont_envelope hb hr hT hΛ) hmint (by
    filter_upwards [hdx, hdy] with t htx hty hmem d hd
    have hmem' : t ∈ Icc 0 T := Ioo_subset_Icc_self hmem
    obtain ⟨t₀, s₀, ha⟩ := exists_active hb hΛ (h.coverage t hmem')
    have h1 : HasDerivAt (fun σ => branch b (price b K) t₀ s₀ (x σ) (y σ))
        (slopeX b t₀ s₀ * velocityX 1 (r t) (x t) (y t) +
          slopeY b t₀ s₀ * velocityY b (r t) (x t) (y t)) t := by
      have h2 := (((((htx hmem).sub_const (x t)).const_mul (slopeX b t₀ s₀)).const_add
        (branch b (price b K) t₀ s₀ (x t) (y t))).add
        (((hty hmem).sub_const (y t)).const_mul (slopeY b t₀ s₀)))
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
      exact branch_affine b (price b K) t₀ s₀ (x t) (y t) (x σ) (y σ)
    have hloc : IsLocalMin (fun σ => envelope b (price b K) (x σ) (y σ) -
        branch b (price b K) t₀ s₀ (x σ) (y σ)) t := by
      filter_upwards [Icc_mem_nhds hmem.1 hmem.2] with σ hσ
      rw [ha.envelope_eq, sub_self]
      exact sub_nonneg.2 (branch_le_envelope hb hΛ ha.1 ha.2.1 (h.coverage σ hσ))
    have h3 := hloc.hasDerivAt_eq_zero (hd.sub h1)
    have h4 := ha.bellman hb hK (h.coverage t hmem') (hallowed t)
    linarith)
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hie.const_mul (1 + b))) hiT,
    intervalIntegral.integral_add intervalIntegrable_const (hie.const_mul (1 + b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hinc
  linarith

/-- The mean of `e x` is controlled by the balance of the first coverage. -/
lemma IsSolution.strip {K : ℝ} (h : IsSolution 1 b r T x y) (hr : IsProtocol r)
    (hallowed : ∀ t, r t ∈ allowedRates K) (hT : 0 ≤ T) :
    K * ∫ t in (0 : ℝ)..T, (r t).e * x t ≤ T - (∫ t in (0 : ℝ)..T, turnover b (r t) (x t) (y t)) -
      (x T - x 0) - (y T - y 0) := by
  have hie : IntervalIntegrable (fun t => (r t).e * x t) volume 0 T := hr.integrable_mul 1 hT h.continuous_x
  have h1 := h.integrable_x hr hT
  have h2 := h.integrable_y hr hT
  have h3 := h.integrable_turnover hr hT
  have h4 := intervalIntegral.integral_mono_on hT (((hie.const_mul K).add h3).add (h1.add h2))
    (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => by
      obtain ⟨hd0, he0, he1, hf0, hf1, hg0, hKe⟩ := hallowed t
      have hcov := h.coverage t ht
      have h5 : K * (r t).e * x t ≤ (r t).d * x t := mul_le_mul_of_nonneg_right hKe hcov.1
      have h6 := hcov.bounds.2.2.2
      simp only [turnover, velocityX, velocityY]
      linarith
  rw [intervalIntegral.integral_add ((hie.const_mul K).add h3) (h1.add h2),
    intervalIntegral.integral_add (hie.const_mul K) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, h.integral_x hT, h.integral_y hT] at h4
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h4
  linarith

end Solution

lemma bellmanCap_eq (b K : ℝ) : bellmanCap b K = price b K + (1 + b) / K := by
  unfold bellmanCap price capC; ring

lemma bellmanCap_pos {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K) : 0 < bellmanCap b K := by
  rw [bellmanCap_eq]
  have := (rho_pos hb).trans_le (rho_le_price hb hK)
  positivity

theorem theorem_5_1_all_waveforms_proof (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (r : ℝ → Rates)
    (hr : IsProtocol r) (hallowed : ∀ t, r t ∈ allowedRates K) (T : ℝ) (hT : 0 < T) (x y : ℝ → ℝ)
    (hsol : IsPeriodic 1 b r T x y) : meanTurnover b r T x y ≤ bellmanCap b K := by
  obtain ⟨h, hx, hy⟩ := hsol
  have h1 := h.bellman hb hK hr hallowed hT.le
  have h2 := h.strip hr hallowed hT.le
  rw [hx, hy] at h1 h2
  unfold meanTurnover
  rw [inv_mul_le_iff₀ hT]
  set I := ∫ t in (0 : ℝ)..T, turnover b (r t) (x t) (y t)
  rcases le_or_gt I 0 with hI | hI
  · exact hI.trans (mul_nonneg hT.le (bellmanCap_pos hb hK).le)
  set E := ∫ t in (0 : ℝ)..T, (r t).e * x t
  have h3 : E ≤ T / K := by rw [le_div_iff₀ hK]; linarith
  have h4 : (1 + b) * E ≤ (1 + b) * (T / K) := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [bellmanCap_eq]
  have h5 : T * (price b K + (1 + b) / K) = price b K * T + (1 + b) * (T / K) := by ring
  linarith

theorem theorem_5_1_long_run_proof (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (r : ℝ → Rates) (hr : IsProtocol r)
    (hallowed : ∀ t, r t ∈ allowedRates K) (x y : ℝ → ℝ)
    (hsol : ∀ T, 0 < T → IsSolution 1 b r T x y) :
    (∃ B, ∀ T, 0 < T → |meanTurnover b r T x y| ≤ B) ∧
      limsup (fun T => meanTurnover b r T x y) atTop ≤ bellmanCap b K := by
  have hbound : ∀ T, 0 < T → |meanTurnover b r T x y| ≤ 1 + b := by
    intro T hT
    have h1 : ‖∫ t in (0 : ℝ)..T, turnover b (r t) (x t) (y t)‖ ≤ (1 + b) * |T - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le hT.le] at ht
      obtain ⟨hd0, he0, he1, hf0, hf1, hg0, hKe⟩ := hallowed t
      have hcov := (hsol T hT).coverage t (Ioc_subset_Icc_self ht)
      obtain ⟨hx1, hy1, hv0, hv1⟩ := hcov.bounds
      have h2 : (r t).e * y t ≤ 1 * 1 := mul_le_mul he1 hy1 hcov.2.1 zero_le_one
      have h3 := mul_nonneg he0 hcov.2.1
      have h4 : b * (1 - x t - y t) ≤ b * 1 := mul_le_mul_of_nonneg_left hv1 hb
      have h5 := mul_nonneg hb hv0
      rw [Real.norm_eq_abs, turnover, abs_le]; constructor <;> linarith
    rw [sub_zero, abs_of_pos hT, Real.norm_eq_abs] at h1
    unfold meanTurnover
    rw [abs_mul, abs_of_pos (inv_pos.2 hT), inv_mul_le_iff₀ hT]
    linarith
  refine ⟨⟨1 + b, hbound⟩, ?_⟩
  set C := 1 + (1 + b) * (2 / K) with hC
  have hC0 : 0 ≤ C := by positivity
  have hle : ∀ T, 0 < T → meanTurnover b r T x y ≤ bellmanCap b K + C * T⁻¹ := by
    intro T hT
    have h := hsol T hT
    have h1 := h.bellman hb hK hr hallowed hT.le
    have h2 := h.strip hr hallowed hT.le
    have hΛ : 0 < price b K := (rho_pos hb).trans_le (rho_le_price hb hK)
    have hcT := h.coverage T (right_mem_Icc.2 hT.le)
    have hc0 := h.coverage 0 (left_mem_Icc.2 hT.le)
    have h3 := envelope_nonneg hb hΛ hcT
    have h4 := envelope_le_one hb hΛ hc0
    have h5 := hc0.bounds.1
    have h6 := hc0.bounds.2.1
    have h7 := hcT.1
    have h8 := hcT.2.1
    have hcap := bellmanCap_pos hb hK
    unfold meanTurnover
    rw [inv_mul_le_iff₀ hT]
    have h9 : T * (bellmanCap b K + C * T⁻¹) = T * bellmanCap b K + C := by field_simp
    rw [h9]
    set I := ∫ t in (0 : ℝ)..T, turnover b (r t) (x t) (y t)
    set E := ∫ t in (0 : ℝ)..T, (r t).e * x t
    rcases le_or_gt I 0 with hI | hI
    · have := mul_nonneg hT.le hcap.le; linarith
    have h10 : E ≤ (T + 2) / K := by rw [le_div_iff₀ hK]; linarith
    have h11 : (1 + b) * E ≤ (1 + b) * ((T + 2) / K) := mul_le_mul_of_nonneg_left h10 (by positivity)
    rw [bellmanCap_eq, hC]
    have h12 : T * (price b K + (1 + b) / K) + (1 + (1 + b) * (2 / K)) =
        price b K * T + (1 + b) * ((T + 2) / K) + 1 := by ring
    linarith
  have hlim : Tendsto (fun T : ℝ => bellmanCap b K + C * T⁻¹) atTop (𝓝 (bellmanCap b K)) := by
    simpa using (tendsto_inv_atTop_zero.const_mul C).const_add (bellmanCap b K)
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with T hT using hle T hT
  · refine IsBoundedUnder.isCoboundedUnder_le ⟨-(1 + b), ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_gt_atTop 0] with T hT using (abs_le.1 (hbound T hT)).1

end NoPumping
