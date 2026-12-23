-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec6.Cap

/-! # Section 6: the numbers of the benchmark -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-! ## Decimal bounds for the exponential function -/

/-- The Taylor polynomial of degree nine. -/
noncomputable def taylor9 (s : ℝ) : ℝ :=
  1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720 + s ^ 7 / 5040 + s ^ 8 / 40320 +
    s ^ 9 / 362880

lemma abs_exp_sub_taylor9 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |Real.exp s - taylor9 s| ≤ s ^ 10 * (11 / 36288000) := by
  have h := Real.exp_bound (x := s) (by rw [abs_of_nonneg h0]; exact h1) (n := 10) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have h2 : ∑ m ∈ Finset.range 10, s ^ m / (m.factorial : ℝ) = taylor9 s := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, taylor9]
    norm_num
  rw [h2] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

/-- A lower bound for `exp q` from `n + s ≤ q`. -/
lemma exp_lower {q : ℝ} (n : ℕ) (s L : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : (n : ℝ) + s ≤ q)
    (hL : L ≤ 2.7182818283 ^ n * (taylor9 s - s ^ 10 * (11 / 36288000))) : L ≤ Real.exp q := by
  have h2 : taylor9 s - s ^ 10 * (11 / 36288000) ≤ Real.exp s := by
    have := (abs_le.1 (abs_exp_sub_taylor9 h0 h1)).1; linarith
  have h3 : (2.7182818283 : ℝ) ^ n ≤ Real.exp 1 ^ n :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  calc L ≤ 2.7182818283 ^ n * Real.exp s := hL.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ Real.exp 1 ^ n * Real.exp s := mul_le_mul_of_nonneg_right h3 (Real.exp_pos s).le
    _ = Real.exp (n + s) := by rw [← Real.exp_nat_mul, mul_one, Real.exp_add]
    _ ≤ Real.exp q := Real.exp_le_exp.2 hq

/-- An upper bound for `exp q` from `q ≤ n + s`. -/
lemma exp_upper {q : ℝ} (n : ℕ) (s L : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : q ≤ (n : ℝ) + s)
    (hL : 2.7182818286 ^ n * (taylor9 s + s ^ 10 * (11 / 36288000)) ≤ L) : Real.exp q ≤ L := by
  have h2 : Real.exp s ≤ taylor9 s + s ^ 10 * (11 / 36288000) := by
    have := (abs_le.1 (abs_exp_sub_taylor9 h0 h1)).2; linarith
  have h3 : Real.exp 1 ^ n ≤ (2.7182818286 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n
  calc Real.exp q ≤ Real.exp (n + s) := Real.exp_le_exp.2 hq
    _ = Real.exp 1 ^ n * Real.exp s := by rw [← Real.exp_nat_mul, mul_one, Real.exp_add]
    _ ≤ 2.7182818286 ^ n * Real.exp s := mul_le_mul_of_nonneg_right h3 (Real.exp_pos s).le
    _ ≤ L := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hL

/-! ## The place of the static optimum -/

/-- The derivative of the reciprocal flux. -/
noncomputable def recipDeriv (a b α E : ℝ) : ℝ :=
  Real.exp ((α - 2) * kap * E + (bet + 1.4 * (1 - α) * kap)) * ((α - 2) * kap) +
    (a + b) * Real.exp (2 * kap * E + (-lam13 - 1.4 * kap)) * (2 * kap) +
    a * Real.exp (α * kap * E + (bet - lam13 - 1.4 * α * kap)) * (α * kap) +
    (a + b) * Real.exp (kap * E + -lam13) * kap +
    b * Real.exp ((α - 1) * kap * E + (bet - lam13 - 1.4 * (α - 1) * kap)) * ((α - 1) * kap)

lemma exp_tangent (m k E E' : ℝ) :
    Real.exp (m * E + k) + Real.exp (m * E + k) * m * (E' - E) ≤ Real.exp (m * E' + k) := by
  have h1 : Real.exp (m * E' + k) = Real.exp (m * E + k) * Real.exp (m * (E' - E)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m * (E' - E))) (Real.exp_pos (m * E + k)).le]

lemma exp_tangent_lt {m : ℝ} (hm : m ≠ 0) (k : ℝ) {E E' : ℝ} (h : E' ≠ E) :
    Real.exp (m * E + k) + Real.exp (m * E + k) * m * (E' - E) < Real.exp (m * E' + k) := by
  have h1 : Real.exp (m * E' + k) = Real.exp (m * E + k) * Real.exp (m * (E' - E)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  nlinarith [mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero hm (sub_ne_zero.2 h)))
    (Real.exp_pos (m * E + k))]

/-- The reciprocal flux lies above its tangents. -/
lemma recip_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) {E E' : ℝ} (h : E' ≠ E) :
    recip a b α E + recipDeriv a b α E * (E' - E) < recip a b α E' := by
  have h1 := exp_tangent ((α - 2) * kap) (bet + 1.4 * (1 - α) * kap) E E'
  have h2 := mul_le_mul_of_nonneg_left (exp_tangent (2 * kap) (-lam13 - 1.4 * kap) E E') (add_pos ha hb).le
  have h3 := mul_le_mul_of_nonneg_left (exp_tangent (α * kap) (bet - lam13 - 1.4 * α * kap) E E') ha.le
  have h4 := mul_lt_mul_of_pos_left (exp_tangent_lt kap_pos.ne' (-lam13) h) (add_pos ha hb)
  have h5 := mul_le_mul_of_nonneg_left
    (exp_tangent ((α - 1) * kap) (bet - lam13 - 1.4 * (α - 1) * kap) E E') hb.le
  unfold recip recipDeriv
  linarith

lemma continuous_recipDeriv (a b α : ℝ) : Continuous (recipDeriv a b α) := by
  unfold recipDeriv; fun_prop

lemma exp_sub_lam13 (q : ℝ) : Real.exp (q - lam13) = Real.exp q / 10 ^ 13 := by
  rw [Real.exp_sub, exp_lam13]

/-- The derivative with the powers of ten taken out. -/
lemma recipDeriv_eq (a b α E : ℝ) : recipDeriv a b α E = kap / 10 ^ 13 *
    ((α - 2) * 10 ^ 13 * Real.exp ((α - 2) * kap * E + (bet + 1.4 * (1 - α) * kap)) +
      2 * (a + b) * Real.exp (2 * kap * E - 1.4 * kap) +
      α * a * Real.exp (α * kap * E + (bet - 1.4 * α * kap)) + (a + b) * Real.exp (kap * E) +
      (α - 1) * b * Real.exp ((α - 1) * kap * E + (bet - 1.4 * (α - 1) * kap))) := by
  have e2 : 2 * kap * E + (-lam13 - 1.4 * kap) = 2 * kap * E - 1.4 * kap - lam13 := by ring
  have e3 : α * kap * E + (bet - lam13 - 1.4 * α * kap) =
      α * kap * E + (bet - 1.4 * α * kap) - lam13 := by ring
  have e4 : kap * E + -lam13 = kap * E - lam13 := by ring
  have e5 : (α - 1) * kap * E + (bet - lam13 - 1.4 * (α - 1) * kap) =
      (α - 1) * kap * E + (bet - 1.4 * (α - 1) * kap) - lam13 := by ring
  unfold recipDeriv
  rw [e2, e3, e4, e5, exp_sub_lam13, exp_sub_lam13, exp_sub_lam13, exp_sub_lam13]
  ring

lemma recipDeriv_left : recipDeriv (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6 1.04418 < 0 := by
  rw [recipDeriv_eq]
  refine mul_neg_of_pos_of_neg (div_pos kap_pos (by norm_num)) ?_
  have h1 := Real.exp_pos ((0.6 - 2) * kap * 1.04418 + (bet + 1.4 * (1 - 0.6) * kap))
  have h2 : Real.exp (2 * kap * 1.04418 - 1.4 * kap) ≤ 1981470489 :=
    exp_upper 21 0.407105076 _ (by norm_num) (by norm_num)
      (by unfold kap thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h3 : Real.exp (0.6 * kap * 1.04418 + (bet - 1.4 * 0.6 * kap)) ≤ 248064900300 :=
    exp_upper 26 0.236956242 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h4 : Real.exp (kap * 1.04418) ≤ 126675086500000 :=
    exp_upper 32 0.472646548 _ (by norm_num) (by norm_num)
      (by unfold kap thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h5 : 15858748690000000 ≤ Real.exp ((0.6 - 1) * kap * 1.04418 + (bet - 1.4 * (0.6 - 1) * kap)) :=
    exp_lower 37 0.302497713 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  linarith

lemma recipDeriv_right : 0 < recipDeriv (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6 1.0442 := by
  rw [recipDeriv_eq]
  refine mul_pos (div_pos kap_pos (by norm_num)) ?_
  have h1 : Real.exp ((0.6 - 2) * kap * 1.0442 + (bet + 1.4 * (1 - 0.6) * kap)) ≤ 125.0833611 :=
    exp_upper 4 0.828980403 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h2 := Real.exp_pos (2 * kap * 1.0442 - 1.4 * kap)
  have h3 : 248157490300 ≤ Real.exp (0.6 * kap * 1.0442 + (bet - 1.4 * 0.6 * kap)) :=
    exp_lower 26 0.237329425 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h4 : 126753898900000 ≤ Real.exp (kap * 1.0442) :=
    exp_lower 32 0.473268521 _ (by norm_num) (by norm_num)
      (by unfold kap thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h5 : Real.exp ((0.6 - 1) * kap * 1.0442 + (bet - 1.4 * (0.6 - 1) * kap)) ≤ 15854803770000000 :=
    exp_upper 37 0.302248924 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  linarith

/-- The minimum of the reciprocal flux of the benchmark. -/
lemma exists_recip_min : ∃ E, |E - 1.04419| < 0.00001 ∧
    ∀ E', E' ≠ E → recip (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6 E < recip (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6 E' := by
  obtain ⟨E, hE, h0⟩ := intermediate_value_Ioo (by norm_num : (1.04418 : ℝ) ≤ 1.0442)
    (continuous_recipDeriv (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6).continuousOn
    ⟨recipDeriv_left, recipDeriv_right⟩
  refine ⟨E, abs_lt.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩, fun E' hne => ?_⟩
  have h1 := recip_tangent (by norm_num : (0 : ℝ) < 98 * 10 ^ 6) (by norm_num : (0 : ℝ) < 2 * 10 ^ 6) 0.6 hne
  rw [h0] at h1
  linarith

lemma recip_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α E : ℝ) : 0 < recip a b α E := by
  unfold recip; positivity

lemma flux_eq_recip {a b : ℝ} (hb : 0 < b) (hab : b < a) (α E : ℝ) :
    staticFlux a b (foleyRates α E) = (a - b) / recip a b α E := by
  rw [← one_div_one_div (staticFlux a b (foleyRates α E)), inv_flux hb hab, one_div_div]

theorem theorem_6_1_convex_proof :
    (∀ a b α : ℝ, 0 < b → b < a → α ∈ Ioo 0 1 →
      StrictConvexOn ℝ univ fun E => 1 / staticFlux a b (foleyRates α E)) ∧
    ∃ E, |E - 1.04419| < 0.00001 ∧ ∀ E', E' ≠ E →
      staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E') <
        staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E) := by
  refine ⟨fun a b α hb hab _ => strictConvexOn_inv_flux hb hab α, ?_⟩
  obtain ⟨E, hE, hmin⟩ := exists_recip_min
  refine ⟨E, hE, fun E' hne => ?_⟩
  rw [flux_eq_recip (by norm_num) (by norm_num), flux_eq_recip (by norm_num) (by norm_num)]
  exact div_lt_div_of_pos_left (by norm_num) (recip_pos (by norm_num) (by norm_num) _ _) (hmin E' hne)

/-- Below the optimum the static flux grows with `E`. -/
lemma flux_le_endpoint {E : ℝ} (hE : E ≤ 1.03) :
    staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E) ≤
      staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 1.03) := by
  obtain ⟨Es, hEs, hmin⟩ := exists_recip_min
  have h1 : (1.03 : ℝ) ≤ Es := by have := (abs_lt.1 hEs).1; linarith
  have h2 := (strictConvexOn_recip (by norm_num : (0 : ℝ) < 98 * 10 ^ 6) (by norm_num : (0 : ℝ) < 2 * 10 ^ 6)
    0.6).convexOn.le_max_of_mem_Icc (mem_univ E) (mem_univ Es) ⟨hE, h1⟩
  have h3 : recip (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6 Es ≤ recip (98 * 10 ^ 6) (2 * 10 ^ 6) 0.6 E := by
    by_cases h : E = Es
    · rw [h]
    · exact (hmin E h).le
  rw [max_eq_left h3] at h2
  rw [flux_eq_recip (by norm_num) (by norm_num), flux_eq_recip (by norm_num) (by norm_num)]
  exact div_le_div_of_nonneg_left (by norm_num) (recip_pos (by norm_num) (by norm_num) _ _) h2

/-! ## The clipped benchmark -/

lemma flux_endpoint_gt : 8.911 * (10 : ℝ)⁻¹ ^ 5 <
    staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 1.03) := by
  rw [flux_eq_recip (by norm_num) (by norm_num),
    lt_div_iff₀ (recip_pos (by norm_num) (by norm_num) _ _)]
  have e2 : 2 * kap * 1.03 + (-lam13 - 1.4 * kap) = 2 * kap * 1.03 - 1.4 * kap - lam13 := by ring
  have e3 : 0.6 * kap * 1.03 + (bet - lam13 - 1.4 * 0.6 * kap) =
      0.6 * kap * 1.03 + (bet - 1.4 * 0.6 * kap) - lam13 := by ring
  have e4 : kap * 1.03 + -lam13 = kap * 1.03 - lam13 := by ring
  have e5 : (0.6 - 1) * kap * 1.03 + (bet - lam13 - 1.4 * (0.6 - 1) * kap) =
      (0.6 - 1) * kap * 1.03 + (bet - 1.4 * (0.6 - 1) * kap) - lam13 := by ring
  unfold recip
  rw [e2, e3, e4, e5, exp_sub_lam13, exp_sub_lam13, exp_sub_lam13, exp_sub_lam13]
  have h1 : Real.exp ((0.6 - 2) * kap * 1.03 + (bet + 1.4 * (1 - 0.6) * kap)) ≤ 1000 :=
    exp_upper 6 0 _ le_rfl zero_le_one (by unfold kap bet thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  have h2 : Real.exp (2 * kap * 1.03 - 1.4 * kap) ≤ 10 ^ 10 :=
    exp_upper 21 0 _ le_rfl zero_le_one (by unfold kap thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  have h3 : Real.exp (0.6 * kap * 1.03 + (bet - 1.4 * 0.6 * kap)) ≤ 10 ^ 12 :=
    exp_upper 26 0 _ le_rfl zero_le_one (by unfold kap bet thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  have h4 : Real.exp (kap * 1.03) ≤ 10 ^ 15 :=
    exp_upper 33 0 _ le_rfl zero_le_one (by unfold kap thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  have h5 : Real.exp ((0.6 - 1) * kap * 1.03 + (bet - 1.4 * (0.6 - 1) * kap)) ≤ 10 ^ 17 :=
    exp_upper 38 0 _ le_rfl zero_le_one (by unfold kap bet thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  norm_num at h1 h2 h3 h4 h5 ⊢
  linarith

lemma clip_inactive : (foleyRates 0.6 1.03).d ≤ 10 ^ 7 := by
  have h2 : 10 ^ 7 ≤ Real.exp (2 * kap * 1.03 - 1.4 * kap) :=
    exp_lower 20 0 _ le_rfl zero_le_one (by unfold kap thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  have h3 : (foleyRates 0.6 1.03).d = 10 ^ 13 / Real.exp (2 * kap * 1.03 - 1.4 * kap) := by
    rw [foley_d, ← exp_lam13, ← Real.exp_sub]; congr 1; ring
  rw [h3, div_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- The tangents of `D e²` at `z ≤ 10⁶` stay below the clip. -/
lemma clipped_tangent {z E : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 10 ^ 6) (hE : 0.1 ≤ E) :
    coefD * (2 * z * (foleyRates 0.6 E).e - z ^ 2) ≤ (clippedRates 0.6 E).d := by
  rw [clipped_d]
  have hD : 0 < coefD := Real.exp_pos _
  have he : 0 < (foleyRates 0.6 E).e := foley_pos 0.6 E 1
  refine le_min ?_ ?_
  · rw [foley_d_power]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((foleyRates 0.6 E).e - z)]) hD.le
  · have h1 : coefD * (foleyRates 0.6 E).e ≤ 10 ^ 18 := by
      have h2 : coefD * (foleyRates 0.6 E).e = Real.exp (1.4 * kap - kap * E) := by
        rw [coefD, foley_e, ← Real.exp_add]; congr 1; ring
      rw [h2]
      refine exp_upper 41 0 _ le_rfl zero_le_one ?_ (by unfold taylor9; norm_num)
      have h3 : 1.4 * kap - kap * E ≤ 1.3 * kap := by nlinarith [kap_pos]
      refine h3.trans ?_
      unfold kap thermalEnergy; norm_num
    have h4 : coefD * (2 * z * (foleyRates 0.6 E).e - z ^ 2) ≤ 2 * z * 10 ^ 18 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hz0, mul_nonneg hD.le (sq_nonneg z)]
    refine h4.trans ?_
    norm_num at hz ⊢
    linarith

lemma hull_clipped_tangent {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 10 ^ 6) :
    ∀ r ∈ closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03)),
      coefD * (2 * z * r.e - z ^ 2) ≤ r.d := by
  intro r hr
  have h := hull_ineq (S := clippedRates 0.6 '' Icc 0.1 1.03) convex_univ isClosed_univ
    (φ := fun x => coefD * (2 * z * x - z ^ 2)) ?_ (by fun_prop) (coord 0) ?_ r hr
  · exact h.2
  · refine ⟨convex_univ, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (coefD * z ^ 2) * hpq
  · rintro _ ⟨E, hE, rfl⟩
    exact ⟨mem_univ _, clipped_tangent hz0 hz hE.1⟩

/-- `ln 10¹³ = 13 ln 10`. -/
lemma lam13_eq : lam13 = 13 * Real.log 10 := by
  unfold lam13; rw [Real.log_pow]; norm_num

/-- The bound for all mixtures with mean `e ≥ 10⁶`. -/
lemma large_mean_bound : 98 * 10 ^ 6 * (coefF 0.6 * (10 ^ 6 : ℝ) ^ ((0.6 : ℝ) - 1)) / (coefD * 10 ^ 6) <
    8.911 * (10 : ℝ)⁻¹ ^ 5 := by
  set y := Real.exp (9.8 * Real.log 10) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have h10 : Real.exp (Real.log 10) = 10 := Real.exp_log (by norm_num)
  have hy5 : y ^ 5 = 10 ^ 49 := by
    rw [hy, ← Real.exp_nat_mul]
    have : ((5 : ℕ) : ℝ) * (9.8 * Real.log 10) = ((49 : ℕ) : ℝ) * Real.log 10 := by push_cast; ring
    rw [this, Real.exp_nat_mul, h10]
  have hy1 : y ≤ 6309573500 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [hy5]; norm_num
  have h6 : (10 ^ 6 : ℝ) = Real.exp (6 * Real.log 10) := by
    have : 6 * Real.log 10 = ((6 : ℕ) : ℝ) * Real.log 10 := by push_cast; ring
    rw [this, Real.exp_nat_mul, h10]
  have h7 : coefF 0.6 * (10 ^ 6 : ℝ) ^ ((0.6 : ℝ) - 1) / (coefD * 10 ^ 6) =
      y / Real.exp (bet + 0.56 * kap) := by
    rw [h6, coefF, coefD, lam13_eq, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, hy,
      ← Real.exp_sub]
    congr 1; ring
  have h8 : 6939775159000000000000 ≤ Real.exp (bet + 0.56 * kap) :=
    exp_lower 50 0.291556332 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  rw [mul_div_assoc, h7, ← mul_div_assoc, div_lt_iff₀ (Real.exp_pos _)]
  norm_num
  linarith

/-- All facts on the closed convex hull of the clipped rates. -/
lemma hull_clipped {r : Rates} (hr : r ∈ closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03))) :
    (∀ i, 0 < r i) ∧ (foleyRates 0.6 1.03).e ≤ r.e ∧ r.f ≤ coefF 0.6 * r.e ^ (0.6 : ℝ) ∧
      coefG 0.6 * r.e ^ ((0.6 : ℝ) - 1) ≤ r.g := by
  have hcomp : IsCompact (clippedRates 0.6 '' Icc 0.1 1.03) :=
    isCompact_Icc.image (continuous_clipped 0.6)
  have h1 := hull_powers (α := 0.6) (e₀ := (foleyRates 0.6 1.03).e) (e₁ := (foleyRates 0.6 0.1).e)
    ⟨by norm_num, by norm_num⟩ (foley_pos 0.6 1.03 1) (S := clippedRates 0.6 '' Icc 0.1 1.03) (by
      rintro _ ⟨E', hE', rfl⟩
      exact ⟨⟨foley_e_anti 0.6 hE'.2, foley_e_anti 0.6 hE'.1⟩, (foley_f_power 0.6 E').le,
        (foley_g_power 0.6 E').ge⟩) r hr
  exact ⟨fun i => hull_pos hcomp (i := i) (by rintro _ ⟨E', -, rfl⟩; exact clipped_pos 0.6 E' i) r hr,
    h1.1.1, h1.2.1, h1.2.2⟩

/-- Mixtures with mean `e ≥ 10⁶` have a small turnover. -/
lemma turnover_large_mean {r : Rates} (hr : r ∈ closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03)))
    (he : 10 ^ 6 ≤ r.e) {x y : ℝ} (hst : IsStationary (98 * 10 ^ 6) (2 * 10 ^ 6) r x y) :
    turnover (2 * 10 ^ 6) r x y < 8.911 * (10 : ℝ)⁻¹ ^ 5 := by
  obtain ⟨hpos, -, hf, -⟩ := hull_clipped hr
  have hD : 0 < coefD := Real.exp_pos _
  have r0 : 0 < r.d := hpos 0
  have r1 : 0 < r.e := hpos 1
  have r2 : 0 < r.f := hpos 2
  have r3 : 0 < r.g := hpos 3
  have hd : coefD * 10 ^ 6 * r.e ≤ r.d := by
    refine le_trans ?_ (hull_clipped_tangent (z := 10 ^ 6) (by norm_num) le_rfl r hr)
    nlinarith [mul_nonneg hD.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 6) (sub_nonneg.2 he))]
  obtain ⟨⟨hx, hy, hxy⟩, h1, h2⟩ := hst
  simp only [velocityX, velocityY] at h1 h2
  rw [turnover]
  set J := r.e * y - 2 * 10 ^ 6 * (1 - x - y) with hJ
  have hJf : J ≤ r.f * x := by nlinarith [mul_nonneg r3.le hy]
  rcases le_or_gt J 0 with hJ0 | hJ0
  · exact hJ0.trans_lt (by norm_num)
  have hdx : r.d * x ≤ 98 * 10 ^ 6 := by nlinarith
  have hJd : J * r.d ≤ 98 * 10 ^ 6 * r.f := by
    calc J * r.d ≤ r.f * x * r.d := mul_le_mul_of_nonneg_right hJf r0.le
      _ = r.f * (r.d * x) := by ring
      _ ≤ r.f * (98 * 10 ^ 6) := mul_le_mul_of_nonneg_left hdx r2.le
      _ = _ := by ring
  refine lt_of_le_of_lt ?_ large_mean_bound
  have hpow : r.e ^ (0.6 : ℝ) = r.e ^ ((0.6 : ℝ) - 1) * r.e := by
    rw [Real.rpow_sub_one r1.ne', div_mul_cancel₀ _ r1.ne']
  have hanti : r.e ^ ((0.6 : ℝ) - 1) ≤ (10 ^ 6 : ℝ) ^ ((0.6 : ℝ) - 1) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) he (by norm_num)
  have hF : 0 < coefF 0.6 := Real.exp_pos _
  rw [le_div_iff₀ (by positivity)]
  have h3 : J * (coefD * 10 ^ 6 * r.e) ≤ J * r.d := mul_le_mul_of_nonneg_left hd hJ0.le
  have h4 : r.f ≤ coefF 0.6 * (10 ^ 6 : ℝ) ^ ((0.6 : ℝ) - 1) * r.e := by
    refine hf.trans ?_
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hanti r1.le) hF.le
  have h5 : J * (coefD * 10 ^ 6) * r.e ≤
      98 * 10 ^ 6 * (coefF 0.6 * (10 ^ 6 : ℝ) ^ ((0.6 : ℝ) - 1)) * r.e := by
    calc J * (coefD * 10 ^ 6) * r.e = J * (coefD * 10 ^ 6 * r.e) := by ring
      _ ≤ 98 * 10 ^ 6 * r.f := h3.trans hJd
      _ ≤ 98 * 10 ^ 6 * (coefF 0.6 * (10 ^ 6 : ℝ) ^ ((0.6 : ℝ) - 1) * r.e) :=
        mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h5 r1

theorem theorem_6_1_clipped_proof :
    IsGreatest (stationaryTurnovers (98 * 10 ^ 6) (2 * 10 ^ 6)
        (closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03))))
      (staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 1.03)) ∧
    8.911 * (10 : ℝ)⁻¹ ^ 5 < staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 1.03) ∧
    ∀ r ∈ closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03)), 10 ^ 6 ≤ r.e →
      ∀ x y, IsStationary (98 * 10 ^ 6) (2 * 10 ^ 6) r x y →
        turnover (2 * 10 ^ 6) r x y < 8.911 * (10 : ℝ)⁻¹ ^ 5 := by
  refine ⟨⟨?_, ?_⟩, flux_endpoint_gt, fun r hr he x y hst => turnover_large_mean hr he hst⟩
  · refine staticFlux_mem (by norm_num) (by norm_num) (subset_closure (subset_convexHull ℝ _
      ⟨1.03, ⟨by norm_num, le_rfl⟩, clipped_eq (clip_inactive.trans (by norm_num))⟩)) (foley_pos 0.6 1.03)
  · rintro J ⟨r, hr, x, y, hst, rfl⟩
    rcases le_total (10 ^ 6) r.e with he | he
    · exact ((turnover_large_mean hr he hst).trans flux_endpoint_gt).le
    obtain ⟨hpos, hemin, hf, hg⟩ := hull_clipped hr
    have r1 : 0 < r.e := hpos 1
    rw [turnover_eq_staticFlux (balanceDet_pos (by norm_num) (by norm_num) hpos).ne' hst.2.1 hst.2.2]
    have hd := hull_clipped_tangent r1.le he r hr
    have hd' : coefD * r.e ^ 2 ≤ r.d := by
      refine le_trans (le_of_eq ?_) hd; ring
    obtain ⟨E, hE⟩ := exists_energy 0.6 r1
    have hE1 : E ≤ 1.03 := energy_le_of_e (α := 0.6) (by rw [hE]; exact hemin)
    exact (flux_le_of_powers (by norm_num) (by norm_num) hE hd' hf (hpos 2) hg).trans (flux_le_endpoint hE1)

/-! ## The value of the cap -/

/-- At `d = 4.2 · 10⁷` the rate `f` is `604.6524` up to a relative error of `10⁻⁷`. -/
lemma f_at_optimum {E : ℝ} (hE : (foleyRates 0.6 E).d = 4.2 * 10 ^ 7) :
    604.6523 < (foleyRates 0.6 E).f ∧ (foleyRates 0.6 E).f < 604.6525 := by
  set w := Real.exp (0.7 * lam13 + 0.3 * Real.log (4.2 * 10 ^ 7)) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw10 : w ^ 10 = 10 ^ 91 * (4.2 * 10 ^ 7) ^ 3 := by
    rw [hw, ← Real.exp_nat_mul]
    have h1 : ((10 : ℕ) : ℝ) * (0.7 * lam13 + 0.3 * Real.log (4.2 * 10 ^ 7)) =
        ((7 : ℕ) : ℝ) * lam13 + ((3 : ℕ) : ℝ) * Real.log (4.2 * 10 ^ 7) := by push_cast; ring
    rw [h1, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_lam13, Real.exp_log (by norm_num)]
    norm_num
  have hw1 : 243766929500 ≤ w := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hw0.le ?_
    rw [hw10]; norm_num
  have hw2 : w ≤ 243766929700 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_
    rw [hw10]; norm_num
  have hlog : lam13 + 1.4 * kap - 2 * kap * E = Real.log (4.2 * 10 ^ 7) := by
    rw [← hE, foley_d, Real.log_exp]
  have hf : (foleyRates 0.6 E).f = w / Real.exp (bet - 0.42 * kap) := by
    rw [foley_f, hw, ← Real.exp_sub, ← hlog]; congr 1; ring
  have h1 : 403152186 ≤ Real.exp (bet - 0.42 * kap) :=
    exp_lower 19 0.814824718 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  have h2 : Real.exp (bet - 0.42 * kap) ≤ 403152202 :=
    exp_upper 19 0.814824719 _ (by norm_num) (by norm_num)
      (by unfold kap bet thermalEnergy; norm_num) (by unfold taylor9; norm_num)
  rw [hf, lt_div_iff₀ (Real.exp_pos _), div_lt_iff₀ (Real.exp_pos _)]
  constructor <;> linarith

/-- The rate `f` decreases in `E`, and at `E = 0.1` it is below `10¹³ / 2900`. -/
lemma f_upper {E : ℝ} (hE : 0.1 ≤ E) : (foleyRates 0.6 E).f ≤ 10 ^ 13 / 2900 := by
  have h1 : 2900 ≤ Real.exp (bet - 0.6 * 1.3 * kap) :=
    exp_lower 8 0 _ le_rfl zero_le_one (by unfold kap bet thermalEnergy; norm_num)
      (by unfold taylor9; norm_num)
  have h2 : (foleyRates 0.6 E).f ≤ 10 ^ 13 / Real.exp (bet - 0.6 * 1.3 * kap) := by
    rw [foley_f, ← exp_lam13, ← Real.exp_sub]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hE kap_pos.le])
  exact h2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1)

theorem theorem_6_1_benchmark_proof :
    (∀ E ∈ Icc (0.1 : ℝ) 1.03, 10 ^ 25 ≤ (foleyRates 0.6 E).d →
      capFunction (98 * 10 ^ 6) (clippedRates 0.6 E) ≤ (10 : ℝ)⁻¹ ^ 6) ∧
    ∃ U, IsGreatest ((fun E => capFunction (98 * 10 ^ 6) (clippedRates 0.6 E)) '' Icc 0.1 1.03) U ∧
      423.254 < U ∧ U < 423.255 := by
  have hclip : ∀ E ∈ Icc (0.1 : ℝ) 1.03, 10 ^ 25 ≤ (foleyRates 0.6 E).d →
      capFunction (98 * 10 ^ 6) (clippedRates 0.6 E) ≤ (10 : ℝ)⁻¹ ^ 6 := by
    intro E hE hd
    have h1 : (clippedRates 0.6 E).d = 10 ^ 25 := by rw [clipped_d]; exact min_eq_right hd
    have h2 : (clippedRates 0.6 E).f = (foleyRates 0.6 E).f := rfl
    have h3 : 0 < (foleyRates 0.6 E).f := foley_pos 0.6 E 2
    have h4 := f_upper hE.1
    unfold capFunction
    rw [h1, h2, div_le_iff₀ (by positivity)]
    norm_num at h4 ⊢
    linarith
  refine ⟨hclip, ?_⟩
  obtain ⟨⟨E, hE, hmax⟩, -⟩ := theorem_6_1_maximizer_proof (98 * 10 ^ 6) 0.6 (by norm_num)
    ⟨by norm_num, by norm_num⟩
  have hE' : (foleyRates 0.6 E).d = 4.2 * 10 ^ 7 := by rw [hE]; norm_num
  have hval : capFunction (98 * 10 ^ 6) (foleyRates 0.6 E) =
      98 * 10 ^ 6 * (foleyRates 0.6 E).f / (98 * 10 ^ 6 + 4.2 * 10 ^ 7 + (foleyRates 0.6 E).f) := by
    unfold capFunction; rw [hE']
  obtain ⟨hf1, hf2⟩ := f_at_optimum hE'
  have hfpos : 0 < 98 * 10 ^ 6 + 4.2 * 10 ^ 7 + (foleyRates 0.6 E).f := by linarith
  have hlow : 423.254 < capFunction (98 * 10 ^ 6) (foleyRates 0.6 E) := by
    rw [hval, lt_div_iff₀ hfpos]; norm_num; linarith
  have hupp : capFunction (98 * 10 ^ 6) (foleyRates 0.6 E) < 423.255 := by
    rw [hval, div_lt_iff₀ hfpos]; norm_num; linarith
  have hmem : E ∈ Icc (0.1 : ℝ) 1.03 := by
    constructor
    · refine energy_le_of_d (α := 0.6) ?_
      rw [hE', foley_d]
      have h1 : (10 : ℝ) ^ 13 ≤ Real.exp (lam13 + 1.4 * kap - 2 * kap * 0.1) := by
        rw [← exp_lam13]; exact Real.exp_le_exp.2 (by nlinarith [kap_pos])
      refine le_trans ?_ h1; norm_num
    · refine energy_le_of_d (α := 0.6) ?_
      rw [hE']; exact clip_inactive.trans (by norm_num)
  have hEclip : clippedRates 0.6 E = foleyRates 0.6 E := clipped_eq (by rw [hE']; norm_num)
  refine ⟨capFunction (98 * 10 ^ 6) (foleyRates 0.6 E), ⟨⟨E, hmem, by simp only [hEclip]⟩, ?_⟩, hlow, hupp⟩
  rintro _ ⟨E', hE'm, rfl⟩
  rcases le_total (10 ^ 25) (foleyRates 0.6 E').d with h | h
  · refine (hclip E' hE'm h).trans (le_trans ?_ hlow.le); norm_num
  · simp only [clipped_eq h]
    by_cases hne : E' = E
    · rw [hne]
    · exact (hmax E' hne).le

end NoPumping
