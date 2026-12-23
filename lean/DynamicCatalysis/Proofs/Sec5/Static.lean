-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Caratheodory

/-! # Section 5: stationary states, fast mixtures and short periods -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

lemma fin4_ext {p q : Fin 4 → ℝ} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ## The set of allowed rates -/

lemma allowedRates_convex (K : ℝ) : Convex ℝ (allowedRates K) := by
  intro r hr s hs α β hα hβ hαβ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hs
  simp only [Rates.d, Rates.e, Rates.f, Rates.g] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Rates.d, Rates.e, Rates.f, Rates.g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · positivity
  · positivity
  · nlinarith
  · positivity
  · nlinarith
  · positivity
  · nlinarith

lemma allowedRates_closed (K : ℝ) : IsClosed (allowedRates K) := by
  have h : allowedRates K = {r : Rates | 0 ≤ r 0} ∩ {r | 0 ≤ r 1} ∩ {r | r 1 ≤ 1} ∩ {r | 0 ≤ r 2} ∩
      {r | r 2 ≤ 1} ∩ {r | 0 ≤ r 3} ∩ {r | K * r 1 ≤ r 0} := by
    ext r; simp only [allowedRates, Rates.d, Rates.e, Rates.f, Rates.g, mem_setOf_eq, mem_inter_iff]; tauto
  rw [h]
  refine ((((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_) <;> fun_prop

lemma hull_allowedRates (K : ℝ) : closure (convexHull ℝ (allowedRates K)) = allowedRates K := by
  rw [(allowedRates_convex K).convexHull_eq, (allowedRates_closed K).closure_eq]

/-! ## The fast cap -/

/-- The balance inequality behind the fast cap. -/
lemma fast_balance {b K J : ℝ} {r : Rates} {x y : ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    (hr : r ∈ allowedRates K) (hst : IsStationary 1 b r x y) (hJ : J = turnover b r x y) (hpos : 0 < J) :
    0 < r.e ∧ J * (2 * r.e + b * K * r.e + K * r.e ^ 2 + (1 + b)) ≤ r.e := by
  obtain ⟨hd0, he0, he1, hf0, hf1, hg0, hKe⟩ := hr
  obtain ⟨⟨hx, hy, hxy⟩, h1, h2⟩ := hst
  simp only [velocityX, velocityY, turnover, one_mul] at h1 h2 hJ
  set v := 1 - x - y with hv
  have hv0 : 0 ≤ v := by linarith
  have hey : 0 < r.e * y := by nlinarith [mul_nonneg hb hv0]
  have he : 0 < r.e := by
    rcases eq_or_lt_of_le he0 with h | h
    · rw [← h] at hey; simp at hey
    · exact h
  refine ⟨he, ?_⟩
  have hfx : r.f * x = J + r.g * y := by linarith
  have hxJ : J ≤ x := by nlinarith [mul_nonneg hg0 hy]
  have hvJ : (1 + K * r.e) * J ≤ v := by
    have h3 : v = J + r.d * x := by linarith
    have h4 : K * r.e * J ≤ r.d * x :=
      mul_le_mul hKe hxJ hpos.le hd0
    linarith
  have hey2 : r.e * y = J + b * v := by linarith
  have h5 : b * ((1 + K * r.e) * J) ≤ b * v := mul_le_mul_of_nonneg_left hvJ hb
  have h6 : r.e * J ≤ r.e * x := mul_le_mul_of_nonneg_left hxJ he.le
  have h7 : r.e * ((1 + K * r.e) * J) ≤ r.e * v := mul_le_mul_of_nonneg_left hvJ he.le
  have h8 : r.e = r.e * x + r.e * v + r.e * y := by rw [hv]; ring
  nlinarith

lemma fastCap_pos {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K) : 0 < fastCap b K := by
  unfold fastCap; positivity

/-- The state that attains the caps: `f = 1`, `g = 0`, `d = K e`. -/
lemma cap_state {b K e : ℝ} (hb : 0 ≤ b) (hK : 0 < K) (he : 0 < e) (he1 : e ≤ 1) :
    1 / (2 + b * K + K * e + (1 + b) / e) ∈ stationaryTurnovers 1 b (allowedRates K) := by
  set J := 1 / (2 + b * K + K * e + (1 + b) / e) with hJ
  have hD : 0 < 2 + b * K + K * e + (1 + b) / e := by positivity
  have hJ0 : 0 < J := by positivity
  have hJD : J * (2 + b * K + K * e + (1 + b) / e) = 1 := by rw [hJ]; field_simp
  have hsum : 1 - J - ((1 + b) / e + b * K) * J = (1 + K * e) * J := by linear_combination -hJD
  refine ⟨![K * e, e, 1, 0], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, J, ((1 + b) / e + b * K) * J,
    ⟨⟨hJ0.le, by positivity, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    (try simp only [Rates.d, Rates.e, Rates.f, Rates.g, velocityX, velocityY, turnover,
      Matrix.cons_val])
  · positivity
  · exact he.le
  · exact he1
  · exact zero_le_one
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · have : 0 ≤ (1 + K * e) * J := by positivity
    linarith
  · rw [hsum]; ring
  · rw [hsum]; field_simp; ring
  · rw [hsum]; field_simp; ring

theorem theorem_5_1_fast_proof (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) :
    (∀ J ∈ stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))), J ≤ fastCap b K) ∧
    (1 + b ≤ K → IsGreatest (stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))))
      (fastCap b K)) ∧
    (K ≤ 1 + b → IsGreatest (stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))))
      (1 / (3 + b + (1 + b) * K))) := by
  rw [hull_allowedRates]
  have hbound : ∀ J ∈ stationaryTurnovers 1 b (allowedRates K), J ≤ fastCap b K := by
    rintro J ⟨r, hr, x, y, hst, hJ⟩
    rcases le_or_gt J 0 with h0 | h0
    · exact h0.trans (fastCap_pos hb hK).le
    obtain ⟨he, h1⟩ := fast_balance hb hK hr hst hJ h0
    set s := Real.sqrt ((1 + b) * K) with hs
    have hs2 : s ^ 2 = (1 + b) * K := Real.sq_sqrt (by positivity)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    rw [fastCap, le_div_iff₀ (by positivity)]
    have h2 : 2 * s * r.e ≤ K * r.e ^ 2 + (1 + b) := by
      have h3 : 0 ≤ (K * r.e - s) ^ 2 := sq_nonneg _
      have h4 : K * (2 * s * r.e) ≤ K * (K * r.e ^ 2 + (1 + b)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hK
    have h5 : J * (2 + b * K + 2 * s) * r.e ≤ 1 * r.e := by nlinarith
    exact le_of_mul_le_mul_right h5 he
  refine ⟨hbound, fun h => ⟨?_, hbound⟩, fun h => ⟨?_, ?_⟩⟩
  · have h1 : 0 < (1 + b) / K := by positivity
    have h2 : Real.sqrt ((1 + b) / K) ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hK).2 h)
    have h3 := cap_state hb hK (Real.sqrt_pos.2 h1) h2
    have h4 : 2 + b * K + K * Real.sqrt ((1 + b) / K) + (1 + b) / Real.sqrt ((1 + b) / K) =
        2 + b * K + 2 * Real.sqrt ((1 + b) * K) := by
      have h5 : Real.sqrt ((1 + b) * K) = K * Real.sqrt ((1 + b) / K) := by
        rw [show (1 + b) * K = K ^ 2 * ((1 + b) / K) by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hK.le]
      have h6 : (1 + b) / Real.sqrt ((1 + b) / K) = K * Real.sqrt ((1 + b) / K) := by
        rw [div_eq_iff (Real.sqrt_pos.2 h1).ne', mul_assoc, Real.mul_self_sqrt h1.le]; field_simp
      rw [h5, h6]; ring
    rwa [h4] at h3
  · have h3 := cap_state (e := 1) hb hK one_pos le_rfl
    have h4 : 2 + b * K + K * 1 + (1 + b) / 1 = 3 + b + (1 + b) * K := by ring
    rwa [h4] at h3
  · rintro J ⟨r, hr, x, y, hst, hJ⟩
    rcases le_or_gt J 0 with h0 | h0
    · exact h0.trans (by positivity)
    obtain ⟨he, h1⟩ := fast_balance hb hK hr hst hJ h0
    rw [le_div_iff₀ (by positivity)]
    have he1 : r.e ≤ 1 := hr.2.2.1
    have h2 : (K + (1 + b)) * r.e ≤ K * r.e ^ 2 + (1 + b) := by
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (sub_nonneg.2 (show K * r.e ≤ 1 + b by nlinarith))]
    have h5 : J * (3 + b + (1 + b) * K) * r.e ≤ 1 * r.e := by nlinarith
    exact le_of_mul_le_mul_right h5 he

/-! ## Stationary states in closed form -/

/-- The determinant of the balance equations. -/
def balanceDet (a b : ℝ) (r : Rates) : ℝ :=
  r.d * r.e + r.d * r.g + r.f * r.e + a * (r.g + r.e + r.f) + b * (r.d + r.f + r.g)

lemma stationary_solution {a b : ℝ} {r : Rates} {x y : ℝ} (hD : balanceDet a b r ≠ 0)
    (h1 : velocityX a r x y = 0) (h2 : velocityY b r x y = 0) :
    x = (a * (r.e + r.g) + b * r.g) / balanceDet a b r ∧
      y = (a * r.f + b * (r.d + r.f)) / balanceDet a b r := by
  simp only [velocityX, velocityY] at h1 h2
  constructor
  · rw [eq_div_iff hD]; unfold balanceDet
    linear_combination (-(b + r.e + r.g)) * h1 + (a - r.g) * h2
  · rw [eq_div_iff hD]; unfold balanceDet
    linear_combination (b - r.f) * h1 - (a + r.d + r.f) * h2

lemma stationary_exists_of_nonneg {a b : ℝ} {r : Rates} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : ∀ i, 0 ≤ r i)
    (hD : 0 < balanceDet a b r) : IsStationary a b r ((a * (r.e + r.g) + b * r.g) / balanceDet a b r)
      ((a * r.f + b * (r.d + r.f)) / balanceDet a b r) := by
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have h3 := hr 3
  have hv : 1 - (a * (r.e + r.g) + b * r.g) / balanceDet a b r -
      (a * r.f + b * (r.d + r.f)) / balanceDet a b r =
      (r.d * r.e + r.d * r.g + r.f * r.e) / balanceDet a b r := by
    field_simp; unfold balanceDet; ring
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine div_nonneg ?_ hD.le
    simp only [Rates.e, Rates.g]; positivity
  · refine div_nonneg ?_ hD.le
    simp only [Rates.d, Rates.f]; positivity
  · have h4 : 0 ≤ (r.d * r.e + r.d * r.g + r.f * r.e) / balanceDet a b r := by
      refine div_nonneg ?_ hD.le
      simp only [Rates.d, Rates.e, Rates.f, Rates.g]; positivity
    linarith
  · rw [velocityX, hv]; field_simp; ring
  · rw [velocityY, hv]; field_simp; ring

lemma turnover_eq_staticFlux {a b : ℝ} {r : Rates} {x y : ℝ} (hD : balanceDet a b r ≠ 0)
    (h1 : velocityX a r x y = 0) (h2 : velocityY b r x y = 0) : turnover b r x y = staticFlux a b r := by
  obtain ⟨hx, hy⟩ := stationary_solution hD h1 h2
  have h3 : staticFlux a b r = (a * r.f * r.e - b * r.d * r.g) / balanceDet a b r := rfl
  rw [h3, turnover, hx, hy]
  field_simp
  unfold balanceDet; ring

lemma balanceDet_pos {a b : ℝ} {r : Rates} (ha : 0 < a) (hb : 0 ≤ b) (hr : ∀ i, 0 < r i) :
    0 < balanceDet a b r := by
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have h3 := hr 3
  simp only [balanceDet, Rates.d, Rates.e, Rates.f, Rates.g]
  positivity

/-! ## The BEP rates and the mixture -/

theorem theorem_5_2_rates_proof (K : ℝ) (hK : 1 ≤ K) (q : ℝ) (hq : q ∈ Icc 1 K) :
    bepRates K K q ∈ allowedRates K ∧ (∀ i, 0 < bepRates K K q i) ∧
      (bepRates K K q).f * (bepRates K K q).e = (bepRates K K q).d * (bepRates K K q).g := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hK0 : 0 < K := by linarith
  have h2 : 1 ≤ q ^ 2 := one_le_pow₀ hq.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i => ?_, ?_⟩
  · simp only [bepRates, Rates.d, Matrix.cons_val]; positivity
  · simp only [bepRates, Rates.e, Matrix.cons_val]; positivity
  · simp only [bepRates, Rates.e, Matrix.cons_val]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.1)
  · simp only [bepRates, Rates.f, Matrix.cons_val]; positivity
  · simp only [bepRates, Rates.f, Matrix.cons_val]
    exact (div_le_one hK0).2 hq.2
  · simp only [bepRates, Rates.g, Matrix.cons_val]; positivity
  · simp only [bepRates, Rates.d, Rates.e, Matrix.cons_val]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hK0.le (by positivity) (pow_le_pow_right₀ hq.1 (by norm_num))
  · refine fin4_forall (P := fun i => 0 < bepRates K K q i) ?_ ?_ ?_ ?_ i <;>
      simp only [bepRates, Matrix.cons_val] <;> positivity
  · simp only [bepRates, Rates.d, Rates.e, Rates.f, Rates.g, Matrix.cons_val]
    field_simp

lemma mixture_weight {b K : ℝ} (hb : 0 ≤ b) (hK : 1 + b < K) :
    0 < Real.sqrt ((1 + b) / K) ∧ Real.sqrt ((1 + b) / K) < 1 := by
  have hK0 : 0 < K := by linarith
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact (div_lt_one hK0).2 hK

lemma bepMixture_pos {b K : ℝ} (hb : 0 ≤ b) (hK : 1 + b < K) (i : Fin 4) : 0 < bepMixture b K i := by
  obtain ⟨h0, h1⟩ := mixture_weight hb hK
  have hK1 : 1 ≤ K := by linarith
  have h2 := (theorem_5_2_rates_proof K hK1 1 ⟨le_rfl, hK1⟩).2.1 i
  have h3 := (theorem_5_2_rates_proof K hK1 K ⟨hK1, le_rfl⟩).2.1 i
  simp only [bepMixture, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h4 : 0 < 1 - Real.sqrt ((1 + b) / K) := by linarith
  positivity

/-- The quotient of the turnover of the mixture and the cap as a function of `u = 1/√K`. -/
lemma mixture_limit {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun K => staticFlux 1 b (bepMixture b K) / fastCap b K) atTop (𝓝 1) := by
  set c := Real.sqrt (1 + b) with hc
  have hc2 : c ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hu : Tendsto (fun K : ℝ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  -- the rates in terms of `u`
  let E : ℝ → ℝ := fun u => c + (1 - c * u) * u ^ 7
  let D : ℝ → ℝ := fun u => c + (1 - c * u) * u ^ 3
  let f : ℝ → ℝ := fun u => 1 - c * u + c * u ^ 3
  let g : ℝ → ℝ := fun u => c * u ^ 5 + (1 - c * u) * u ^ 6
  have hrates : ∀ K : ℝ, 0 < K → ∀ u, u = (Real.sqrt K)⁻¹ →
      bepMixture b K = ![D u / u, E u * u, f u, g u] ∧ 0 < u ∧
        fastCap b K = 1 / (2 + b / u ^ 2 + 2 * c / u) := by
    intro K hK u hu'
    have hs0 : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
    have hu0 : 0 < u := by rw [hu']; positivity
    have hKu : K = 1 / u ^ 2 := by
      rw [hu', inv_pow, Real.sq_sqrt hK.le, one_div, inv_inv]
    have hw : Real.sqrt ((1 + b) / K) = c * u := by
      rw [Real.sqrt_div (by linarith), hu', div_eq_mul_inv]
    refine ⟨?_, hu0, ?_⟩
    · rw [bepMixture, hw]
      refine fin4_ext ?_ ?_ ?_ ?_ <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bepRates, hKu,
          Matrix.cons_val, D, E, f, g] <;> field_simp
      all_goals ring
    · have h1 : Real.sqrt ((1 + b) * K) = c / u := by
        rw [Real.sqrt_mul (by linarith), hu', div_inv_eq_mul]
      rw [fastCap, h1, hKu]; congr 1; ring
  rcases eq_or_lt_of_le hb with h0 | h0
  · -- `b = 0`
    have hc1 : c = 1 := by rw [hc, ← h0]; simp
    let G : ℝ → ℝ := fun u => f u * E u * (2 * u + 2 * c) /
      (D u * E u + D u * (g u / u) + f u * E u * u + (g u + E u * u + f u))
    have hG : ∀ K : ℝ, 0 < K → G (Real.sqrt K)⁻¹ = staticFlux 1 b (bepMixture b K) / fastCap b K := by
      intro K hK
      obtain ⟨h1, hu0, h2⟩ := hrates K hK _ rfl
      set u := (Real.sqrt K)⁻¹
      rw [h1, h2, ← h0]
      simp only [staticFlux, Rates.d, Rates.e, Rates.f, Rates.g, Matrix.cons_val, G]
      have hne := hu0.ne'
      rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div]
      congr 1
      · field_simp; ring
      · field_simp; ring
    have hG' : ∀ u, u ≠ 0 → G u = f u * E u * (2 * u + 2 * c) /
      (D u * E u + D u * (c * u ^ 4 + (1 - c * u) * u ^ 5) + f u * E u * u + (g u + E u * u + f u)) := by
      intro u hu
      have : g u / u = c * u ^ 4 + (1 - c * u) * u ^ 5 := by simp only [g]; field_simp
      simp only [G, this]
    have hcont : ContinuousAt (fun u => f u * E u * (2 * u + 2 * c) /
      (D u * E u + D u * (c * u ^ 4 + (1 - c * u) * u ^ 5) + f u * E u * u +
        (g u + E u * u + f u))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [f, E, D, g, hc1]; norm_num
    have hlim := hcont.tendsto.comp hu
    have hval : f 0 * E 0 * (2 * 0 + 2 * c) / (D 0 * E 0 + D 0 * (c * 0 ^ 4 + (1 - c * 0) * 0 ^ 5) +
        f 0 * E 0 * 0 + (g 0 + E 0 * 0 + f 0)) = 1 := by
      simp only [f, E, D, g, hc1]; norm_num
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← hG K hK]
    exact (hG' _ (inv_ne_zero (Real.sqrt_pos.2 hK).ne')).symm
  · -- `b > 0`
    have hcont : ContinuousAt (fun u => (f u * E u - b * D u * (c * u ^ 3 + (1 - c * u) * u ^ 4)) *
        (2 * u ^ 2 + b + 2 * c * u) / (u * (D u * E u + D u * (c * u ^ 4 + (1 - c * u) * u ^ 5) +
          f u * E u * u + (g u + E u * u + f u)) + b * (D u + u * f u + u * g u))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp only [f, E, D, g]
      have : b * c ≠ 0 := by positivity
      simpa using this
    have hlim := hcont.tendsto.comp hu
    have hval : (f 0 * E 0 - b * D 0 * (c * 0 ^ 3 + (1 - c * 0) * 0 ^ 4)) *
        (2 * 0 ^ 2 + b + 2 * c * 0) / (0 * (D 0 * E 0 + D 0 * (c * 0 ^ 4 + (1 - c * 0) * 0 ^ 5) +
          f 0 * E 0 * 0 + (g 0 + E 0 * 0 + f 0)) + b * (D 0 + 0 * f 0 + 0 * g 0)) = 1 := by
      simp only [f, E, D, g]
      norm_num
      field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    obtain ⟨h1, hu0, h2⟩ := hrates K hK _ rfl
    simp only [Function.comp_def]
    set u := (Real.sqrt K)⁻¹
    rw [h1, h2]
    simp only [staticFlux, Rates.d, Rates.e, Rates.f, Rates.g, Matrix.cons_val, one_mul]
    have hg : g u = u * (c * u ^ 4 + (1 - c * u) * u ^ 5) := by simp only [g]; ring
    rw [hg]
    have hne := hu0.ne'
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div]
    refine Eq.trans ?_ (mul_div_mul_left _ _ hne)
    congr 1
    · field_simp
    · field_simp

theorem theorem_5_2_mixture_proof (b : ℝ) (hb : 0 ≤ b) :
    (∀ K, 1 + b < K → ∃ x y, IsStationary 1 b (bepMixture b K) x y ∧
      turnover b (bepMixture b K) x y = staticFlux 1 b (bepMixture b K) ∧
      ∀ x' y', IsStationary 1 b (bepMixture b K) x' y' → x' = x ∧ y' = y) ∧
    Tendsto (fun K => staticFlux 1 b (bepMixture b K) / fastCap b K) atTop (𝓝 1) := by
  refine ⟨fun K hK => ?_, mixture_limit hb⟩
  have hpos := bepMixture_pos hb hK
  have hD := balanceDet_pos one_pos hb hpos
  have hst := stationary_exists_of_nonneg zero_le_one hb (fun i => (hpos i).le) hD
  refine ⟨_, _, hst, turnover_eq_staticFlux hD.ne' hst.2.1 hst.2.2, fun x' y' h => ?_⟩
  exact stationary_solution hD.ne' h.2.1 h.2.2

end NoPumping
