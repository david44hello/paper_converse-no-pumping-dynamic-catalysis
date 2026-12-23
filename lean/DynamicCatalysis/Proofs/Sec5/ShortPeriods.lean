-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.AllWaveforms

/-! # Theorem 5.1 (1): the limit of short periods -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-- Almost stationary states have almost at most the fast cap. -/
lemma almost_stationary (b K B : ℝ) (hb : 0 ≤ b) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ (r : Rates) (x y : ℝ), r ∈ allowedRates K → (∀ i, r i ≤ B) → IsCoverage x y →
      |velocityX 1 r x y| ≤ η → |velocityY b r x y| ≤ η → turnover b r x y ≤ fastCap b K + ε := by
  let Z : Set (Rates × ℝ × ℝ) := {z | z.1 ∈ allowedRates K ∧ (∀ i, z.1 i ≤ B) ∧ IsCoverage z.2.1 z.2.2 ∧
    fastCap b K + ε ≤ turnover b z.1 z.2.1 z.2.2}
  have hc : ∀ i, Continuous fun z : Rates × ℝ × ℝ => z.1 i := fun i => (continuous_apply i).comp continuous_fst
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have hZc : IsClosed Z := by
    have e1 : IsClosed {z : Rates × ℝ × ℝ | z.1 ∈ allowedRates K} :=
      (allowedRates_closed K).preimage continuous_fst
    have e2 : IsClosed {z : Rates × ℝ × ℝ | ∀ i, z.1 i ≤ B} := by
      rw [setOf_forall]; exact isClosed_iInter fun i => isClosed_le (hc i) continuous_const
    have e3 : IsClosed {z : Rates × ℝ × ℝ | IsCoverage z.2.1 z.2.2} := by
      have : {z : Rates × ℝ × ℝ | IsCoverage z.2.1 z.2.2} =
          {z | 0 ≤ z.2.1} ∩ ({z | 0 ≤ z.2.2} ∩ {z | z.2.1 + z.2.2 ≤ 1}) := rfl
      rw [this]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    have e4 : IsClosed {z : Rates × ℝ × ℝ | fastCap b K + ε ≤ turnover b z.1 z.2.1 z.2.2} := by
      refine isClosed_le continuous_const ?_
      simp only [turnover, Rates.e]; fun_prop
    exact e1.inter (e2.inter (e3.inter e4))
  have hZb : IsCompact Z := by
    refine ((isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := B)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).of_isClosed_subset
      hZc ?_
    rintro ⟨r, x, y⟩ ⟨hr, hrB, hxy, -⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hr
    refine ⟨fun i _ => ⟨fin4_forall (P := fun i => 0 ≤ r i) g1 g2 g4 g6 i, hrB i⟩, ⟨hxy.1, hxy.bounds.1⟩,
      hxy.2.1, hxy.bounds.2.1⟩
  have hf : Continuous fun z : Rates × ℝ × ℝ => |velocityX 1 z.1 z.2.1 z.2.2| + |velocityY b z.1 z.2.1 z.2.2| := by
    simp only [velocityX, velocityY, Rates.d, Rates.e, Rates.f, Rates.g]; fun_prop
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · refine ⟨1, one_pos, fun r x y hr hrB hxy _ _ => ?_⟩
    by_contra hcon
    have : ((r, x, y) : Rates × ℝ × ℝ) ∈ Z := ⟨hr, hrB, hxy, (not_le.1 hcon).le⟩
    rw [hZ] at this; exact this
  · obtain ⟨z₀, hz₀, hmin⟩ := hZb.exists_isMinOn hZ hf.continuousOn
    have hpos : 0 < |velocityX 1 z₀.1 z₀.2.1 z₀.2.2| + |velocityY b z₀.1 z₀.2.1 z₀.2.2| := by
      refine lt_of_le_of_ne (by positivity) fun h => ?_
      have g1 : |velocityX 1 z₀.1 z₀.2.1 z₀.2.2| = 0 := by
        linarith [abs_nonneg (velocityX 1 z₀.1 z₀.2.1 z₀.2.2), abs_nonneg (velocityY b z₀.1 z₀.2.1 z₀.2.2)]
      have g2 : |velocityY b z₀.1 z₀.2.1 z₀.2.2| = 0 := by linarith
      have g3 := (theorem_5_1_fast_proof b K hb hK).1 _ ⟨z₀.1, by rw [hull_allowedRates]; exact hz₀.1,
        z₀.2.1, z₀.2.2, ⟨hz₀.2.2.1, abs_eq_zero.1 g1, abs_eq_zero.1 g2⟩, rfl⟩
      linarith [hz₀.2.2.2]
    refine ⟨(|velocityX 1 z₀.1 z₀.2.1 z₀.2.2| + |velocityY b z₀.1 z₀.2.1 z₀.2.2|) / 3, by positivity,
      fun r x y hr hrB hxy hX hY => ?_⟩
    by_contra hcon
    have h4 := hmin (a := (r, x, y)) ⟨hr, hrB, hxy, (not_le.1 hcon).le⟩
    simp only [mem_setOf_eq] at h4
    linarith

/-- The mean of the rates. -/
noncomputable def meanRates (r : ℝ → Rates) (T : ℝ) : Rates := fun i => T⁻¹ * ∫ t in (0 : ℝ)..T, r t i

lemma mean_mono {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) (h : ∀ t, f t ≤ g t) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, f t ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, g t :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT.le hf hg fun t _ => h t) (inv_pos.2 hT).le

lemma mean_const {T : ℝ} (hT : 0 < T) (c : ℝ) : T⁻¹ * ∫ _t in (0 : ℝ)..T, c = c := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

lemma meanRates_mem {K B T : ℝ} {r : ℝ → Rates} (hr : IsProtocol r) (hT : 0 < T)
    (h : ∀ t, r t ∈ allowedRates K ∧ ∀ i, r t i ≤ B) :
    meanRates r T ∈ allowedRates K ∧ ∀ i, meanRates r T i ≤ B := by
  have hi : ∀ i, IntervalIntegrable (fun t => r t i) volume 0 T := fun i => by
    obtain ⟨hm, C, hC⟩ := hr.component i; exact intervalIntegrable_of_bounded hm hC 0 T
  have hlow : ∀ i, ∀ c : ℝ, (∀ t, c ≤ r t i) → c ≤ meanRates r T i := fun i c hc => by
    have := mean_mono hT intervalIntegrable_const (hi i) hc
    rwa [mean_const hT] at this
  have hupp : ∀ i, ∀ c : ℝ, (∀ t, r t i ≤ c) → meanRates r T i ≤ c := fun i c hc => by
    have := mean_mono hT (hi i) intervalIntegrable_const hc
    rwa [mean_const hT] at this
  refine ⟨⟨hlow 0 0 fun t => (h t).1.1, hlow 1 0 fun t => (h t).1.2.1, hupp 1 1 fun t => (h t).1.2.2.1,
    hlow 2 0 fun t => (h t).1.2.2.2.1, hupp 2 1 fun t => (h t).1.2.2.2.2.1,
    hlow 3 0 fun t => (h t).1.2.2.2.2.2.1, ?_⟩, fun i => hupp i B fun t => (h t).2 i⟩
  have := mean_mono hT ((hi 1).const_mul K) (hi 0) fun t => (h t).1.2.2.2.2.2.2
  rw [intervalIntegral.integral_const_mul] at this
  change K * (T⁻¹ * ∫ t in (0 : ℝ)..T, r t 1) ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, r t 0
  linarith

/-- The mean of a function of the solution that is affine in the rates, against its value for the mean
rates and the first coverage. -/
lemma mean_frozen {T C : ℝ} (hT : 0 < T) {r : ℝ → Rates} (hr : IsProtocol r) (c₀ : ℝ) (c : Fin 4 → ℝ)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc 0 T, |g t - (c₀ + ∑ i, r t i * c i)| ≤ C) :
    |T⁻¹ * (∫ t in (0 : ℝ)..T, g t) - (c₀ + ∑ i, meanRates r T i * c i)| ≤ C := by
  have hi : ∀ i, IntervalIntegrable (fun t => r t i) volume 0 T := fun i => by
    obtain ⟨hm, C, hC⟩ := hr.component i; exact intervalIntegrable_of_bounded hm hC 0 T
  have hsum : IntervalIntegrable (fun t => ∑ i, r t i * c i) volume 0 T := by
    have h0 := IntervalIntegrable.sum Finset.univ (f := fun i t => r t i * c i)
      fun i _ => (hi i).mul_const (c i)
    convert h0 using 1; ext t; simp
  have h1 : c₀ + ∑ i, meanRates r T i * c i = T⁻¹ * ∫ t in (0 : ℝ)..T, (c₀ + ∑ i, r t i * c i) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hsum, mul_add, mean_const hT,
      intervalIntegral.integral_finsetSum fun i _ => (hi i).mul_const (c i), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const, meanRates]; ring
  have h2 : ‖∫ t in (0 : ℝ)..T, (g t - (c₀ + ∑ i, r t i * c i))‖ ≤ C * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hT.le] at ht; exact h t (Ioc_subset_Icc_self ht)
  rw [intervalIntegral.integral_sub hg (intervalIntegrable_const.add hsum), sub_zero, abs_of_pos hT,
    Real.norm_eq_abs] at h2
  rw [h1, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hT), inv_mul_le_iff₀ hT]
  linarith

theorem theorem_5_1_short_periods_proof (b K B : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r : ℝ → Rates) (T : ℝ) (x y : ℝ → ℝ), Measurable r →
      (∀ t, r t ∈ allowedRates K ∧ ∀ i, r t i ≤ B) → 0 < T → T < δ → IsPeriodic 1 b r T x y →
      meanTurnover b r T x y ≤ fastCap b K + ε := by
  obtain ⟨η, hη, hstat⟩ := almost_stationary b K B hb hK (half_pos hε)
  -- the rate of change of the coverages and the error of freezing them
  set c := 1 + b + 3 * |B| with hc
  have hc0 : 0 < c := by positivity
  set M := (2 + 2 * b + 4 * |B|) * c with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min η (ε / 2) / M, by positivity, fun r T x y hrm hrall hT hTδ hsol => ?_⟩
  have hrB : ∀ t i, |r t i| ≤ |B| := fun t i => by
    obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7⟩, g8⟩ := hrall t
    have h0 : 0 ≤ r t i := fin4_forall (P := fun i => 0 ≤ r t i) g1 g2 g4 g6 i
    rw [abs_of_nonneg h0]; exact (g8 i).trans (le_abs_self B)
  have hr : IsProtocol r := ⟨hrm, |B|, hrB⟩
  have hTM : M * T < min η (ε / 2) := by rw [mul_comm]; exact (lt_div_iff₀ hM0).1 hTδ
  obtain ⟨hs, hxT, hyT⟩ := hsol
  have h0mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hdx : ∀ t ∈ Icc 0 T, |x t - x 0| ≤ c * T := fun t ht => by
    have h1 := lipschitz_of_eq (C := c) (hs.integrable_x hr hT.le) hs.equation_x (fun t ht => by
      linarith [(velocity_bounds zero_le_one hb (hrB t) (hs.coverage t ht)).1]) 0 h0mem t ht
    rw [sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hc0.le)
  have hdy : ∀ t ∈ Icc 0 T, |y t - y 0| ≤ c * T := fun t ht => by
    have h1 := lipschitz_of_eq (C := c) (hs.integrable_y hr hT.le) hs.equation_y (fun t ht => by
      linarith [(velocity_bounds zero_le_one hb (hrB t) (hs.coverage t ht)).2]) 0 h0mem t ht
    rw [sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hc0.le)
  have hmul : ∀ t i, ∀ d : ℝ, |d| ≤ c * T → |r t i * d| ≤ |B| * (c * T) := fun t i d hd => by
    rw [abs_mul]; exact mul_le_mul (hrB t i) hd (abs_nonneg _) (abs_nonneg _)
  have hbd : ∀ d : ℝ, |d| ≤ c * T → |b * d| ≤ b * (c * T) := fun d hd => by
    rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_left hd hb
  have hMT : M * T = 2 * (c * T) + 2 * (b * (c * T)) + 4 * (|B| * (c * T)) := by rw [hM]; ring
  have hcT : 0 ≤ c * T := by positivity
  have hbcT : 0 ≤ b * (c * T) := by positivity
  have hBcT : 0 ≤ |B| * (c * T) := by positivity
  set rb := meanRates r T with hrb
  obtain ⟨hrb1, hrb2⟩ := meanRates_mem hr hT hrall
  -- the three means
  have hX : |velocityX 1 rb (x 0) (y 0)| ≤ M * T := by
    have h1 := mean_frozen hT hr (1 - x 0 - y 0) ![-x 0, 0, -x 0, y 0] (C := M * T)
      (hs.integrable_x hr hT.le) fun t ht => by
        have k1 := abs_le.1 (hdx t ht)
        have k2 := abs_le.1 (hdy t ht)
        have k3 := abs_le.1 (hmul t 0 _ (hdx t ht))
        have k4 := abs_le.1 (hmul t 2 _ (hdx t ht))
        have k5 := abs_le.1 (hmul t 3 _ (hdy t ht))
        have k6 : velocityX 1 (r t) (x t) (y t) - (1 - x 0 - y 0 + ∑ i, r t i * ![-x 0, 0, -x 0, y 0] i) =
            -(x t - x 0) - (y t - y 0) - r t 0 * (x t - x 0) - r t 2 * (x t - x 0) + r t 3 * (y t - y 0) := by
          simp only [velocityX, Fin.sum_univ_four, Rates.d, Rates.f, Rates.g, Matrix.cons_val]; ring
        rw [k6, hMT, abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
    rw [hs.integral_x hT.le, hxT, sub_self, mul_zero, zero_sub, abs_neg] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1; simp only [velocityX, Fin.sum_univ_four, Rates.d, Rates.f, Rates.g, Matrix.cons_val]; ring
  have hY : |velocityY b rb (x 0) (y 0)| ≤ M * T := by
    have h1 := mean_frozen hT hr (b * (1 - x 0 - y 0)) ![0, -y 0, x 0, -y 0] (C := M * T)
      (hs.integrable_y hr hT.le) fun t ht => by
        have k1 := abs_le.1 (hbd _ (hdx t ht))
        have k2 := abs_le.1 (hbd _ (hdy t ht))
        have k3 := abs_le.1 (hmul t 1 _ (hdy t ht))
        have k4 := abs_le.1 (hmul t 2 _ (hdx t ht))
        have k5 := abs_le.1 (hmul t 3 _ (hdy t ht))
        have k6 : velocityY b (r t) (x t) (y t) -
            (b * (1 - x 0 - y 0) + ∑ i, r t i * ![0, -y 0, x 0, -y 0] i) =
            -(b * (x t - x 0)) - b * (y t - y 0) - r t 1 * (y t - y 0) + r t 2 * (x t - x 0) -
              r t 3 * (y t - y 0) := by
          simp only [velocityY, Fin.sum_univ_four, Rates.e, Rates.f, Rates.g, Matrix.cons_val]; ring
        rw [k6, hMT, abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]
    rw [hs.integral_y hT.le, hyT, sub_self, mul_zero, zero_sub, abs_neg] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1; simp only [velocityY, Fin.sum_univ_four, Rates.e, Rates.f, Rates.g, Matrix.cons_val]; ring
  have hJ : |meanTurnover b r T x y - turnover b rb (x 0) (y 0)| ≤ M * T := by
    have h1 := mean_frozen hT hr (-(b * (1 - x 0 - y 0))) ![0, y 0, 0, 0] (C := M * T)
      (hs.integrable_turnover hr hT.le) fun t ht => by
        have k1 := abs_le.1 (hbd _ (hdx t ht))
        have k2 := abs_le.1 (hbd _ (hdy t ht))
        have k3 := abs_le.1 (hmul t 1 _ (hdy t ht))
        have k6 : turnover b (r t) (x t) (y t) - (-(b * (1 - x 0 - y 0)) + ∑ i, r t i * ![0, y 0, 0, 0] i) =
            b * (x t - x 0) + b * (y t - y 0) + r t 1 * (y t - y 0) := by
          simp only [turnover, Fin.sum_univ_four, Rates.e, Matrix.cons_val]; ring
        rw [k6, hMT, abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
    refine le_trans (le_of_eq ?_) h1
    congr 2; simp only [turnover, Fin.sum_univ_four, Rates.e, Matrix.cons_val]; ring
  have h1 := hstat rb (x 0) (y 0) hrb1 hrb2 (hs.coverage 0 h0mem)
    (hX.trans (hTM.le.trans (min_le_left _ _))) (hY.trans (hTM.le.trans (min_le_left _ _)))
  have h2 := (abs_le.1 hJ).2
  have h3 := min_le_right η (ε / 2)
  linarith

end NoPumping
