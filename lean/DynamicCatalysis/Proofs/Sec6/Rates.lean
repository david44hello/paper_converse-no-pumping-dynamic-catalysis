-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.Static

/-! # Section 6: the rates as exponentials, fast mixtures and the convex reciprocal flux -/

@[expose] public section

namespace NoPumping

open MeasureTheory Set Filter Topology

/-! ## The four rates as exponentials of affine functions -/

/-- `κ = F / (R_gas T)`, per eV. -/
noncomputable def kap : ℝ := 96485 / thermalEnergy

/-- `β / (R_gas T)`. -/
noncomputable def bet : ℝ := 102000 / thermalEnergy

/-- `ln 10¹³`. -/
noncomputable def lam13 : ℝ := Real.log (10 ^ 13)

lemma thermalEnergy_pos : 0 < thermalEnergy := by unfold thermalEnergy; norm_num

lemma kap_pos : 0 < kap := div_pos (by norm_num) thermalEnergy_pos

lemma exp_lam13 : Real.exp lam13 = 10 ^ 13 := Real.exp_log (by norm_num)

lemma foley_d (α E : ℝ) : (foleyRates α E).d = Real.exp (lam13 + 1.4 * kap - 2 * kap * E) := by
  have h := thermalEnergy_pos.ne'
  change 10 ^ 13 * Real.exp _ = _
  rw [← exp_lam13, ← Real.exp_add]; congr 1; unfold kap; field_simp; ring

lemma foley_e (α E : ℝ) : (foleyRates α E).e = Real.exp (lam13 - kap * E) := by
  have h := thermalEnergy_pos.ne'
  change 10 ^ 13 * Real.exp _ = _
  rw [← exp_lam13, ← Real.exp_add]; congr 1; unfold kap; field_simp; ring

lemma foley_f (α E : ℝ) :
    (foleyRates α E).f = Real.exp (lam13 - bet + 1.4 * α * kap - α * kap * E) := by
  have h := thermalEnergy_pos.ne'
  change 10 ^ 13 * Real.exp _ = _
  rw [← exp_lam13, ← Real.exp_add]; congr 1; unfold kap bet; field_simp; ring

lemma foley_g (α E : ℝ) :
    (foleyRates α E).g = Real.exp (lam13 - bet + 1.4 * (α - 1) * kap - (α - 1) * kap * E) := by
  have h := thermalEnergy_pos.ne'
  change 10 ^ 13 * Real.exp _ = _
  rw [← exp_lam13, ← Real.exp_add]; congr 1; unfold kap bet; field_simp; ring

lemma foley_pos (α E : ℝ) (i : Fin 4) : 0 < foleyRates α E i := by
  refine fin4_forall (P := fun i => 0 < foleyRates α E i) ?_ ?_ ?_ ?_ i
  · exact lt_of_lt_of_eq (Real.exp_pos _) (foley_d α E).symm
  · exact lt_of_lt_of_eq (Real.exp_pos _) (foley_e α E).symm
  · exact lt_of_lt_of_eq (Real.exp_pos _) (foley_f α E).symm
  · exact lt_of_lt_of_eq (Real.exp_pos _) (foley_g α E).symm

lemma foley_balance (α E : ℝ) :
    (foleyRates α E).d * (foleyRates α E).g = (foleyRates α E).f * (foleyRates α E).e := by
  rw [foley_d, foley_e, foley_f, foley_g, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The constants `D`, `F₀`, `G₀` of the power laws. -/
noncomputable def coefD : ℝ := Real.exp (1.4 * kap - lam13)
/-- `F₀`. -/
noncomputable def coefF (α : ℝ) : ℝ := Real.exp (lam13 - bet + 1.4 * α * kap - α * lam13)
/-- `G₀`. -/
noncomputable def coefG (α : ℝ) : ℝ :=
  Real.exp (lam13 - bet + 1.4 * (α - 1) * kap - (α - 1) * lam13)

lemma foley_d_power (α E : ℝ) : (foleyRates α E).d = coefD * (foleyRates α E).e ^ 2 := by
  rw [foley_d, foley_e, coefD, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

lemma foley_f_power (α E : ℝ) : (foleyRates α E).f = coefF α * (foleyRates α E).e ^ α := by
  rw [foley_f, foley_e, coefF, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring

lemma foley_g_power (α E : ℝ) : (foleyRates α E).g = coefG α * (foleyRates α E).e ^ (α - 1) := by
  rw [foley_g, foley_e, coefG, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring

theorem theorem_6_1_rates_proof (α : ℝ) :
    ∃ D F₀ G₀ : ℝ, 0 < D ∧ 0 < F₀ ∧ 0 < G₀ ∧ ∀ E, 0 < (foleyRates α E).e ∧
      (foleyRates α E).d = D * (foleyRates α E).e ^ 2 ∧
      (foleyRates α E).f = F₀ * (foleyRates α E).e ^ α ∧
      (foleyRates α E).g = G₀ * (foleyRates α E).e ^ (α - 1) ∧
      (foleyRates α E).d * (foleyRates α E).g = (foleyRates α E).f * (foleyRates α E).e ∧
      Real.log (foleyRates α E).e = Real.log (10 ^ 13) - 96485 / thermalEnergy * E :=
  ⟨coefD, coefF α, coefG α, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, fun E =>
    ⟨foley_pos α E 1, foley_d_power α E, foley_f_power α E, foley_g_power α E, foley_balance α E, by
      rw [foley_e, Real.log_exp]; rfl⟩⟩

lemma continuous_foley (α : ℝ) : Continuous (foleyRates α) := by
  refine continuous_pi fun i => ?_
  refine fin4_forall (P := fun i => Continuous fun E => foleyRates α E i) ?_ ?_ ?_ ?_ i
  · exact (by fun_prop : Continuous fun E => Real.exp (lam13 + 1.4 * kap - 2 * kap * E)).congr
      fun E => (foley_d α E).symm
  · exact (by fun_prop : Continuous fun E => Real.exp (lam13 - kap * E)).congr
      fun E => (foley_e α E).symm
  · exact (by fun_prop : Continuous fun E =>
      Real.exp (lam13 - bet + 1.4 * α * kap - α * kap * E)).congr fun E => (foley_f α E).symm
  · exact (by fun_prop : Continuous fun E =>
      Real.exp (lam13 - bet + 1.4 * (α - 1) * kap - (α - 1) * kap * E)).congr
      fun E => (foley_g α E).symm

lemma foley_e_anti (α : ℝ) {E E' : ℝ} (h : E ≤ E') : (foleyRates α E').e ≤ (foleyRates α E).e := by
  rw [foley_e, foley_e]
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h kap_pos.le])

lemma foley_d_anti (α : ℝ) {E E' : ℝ} (h : E ≤ E') : (foleyRates α E').d ≤ (foleyRates α E).d := by
  rw [foley_d, foley_d]
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h kap_pos.le])

/-- Every positive value of `e` belongs to exactly one binding energy. -/
lemma exists_energy (α : ℝ) {z : ℝ} (hz : 0 < z) : ∃ E, (foleyRates α E).e = z := by
  refine ⟨(lam13 - Real.log z) / kap, ?_⟩
  rw [foley_e, mul_div_cancel₀ _ kap_pos.ne', sub_sub_cancel, Real.exp_log hz]

lemma energy_le_of_e {α E E' : ℝ} (h : (foleyRates α E').e ≤ (foleyRates α E).e) : E ≤ E' := by
  rw [foley_e, foley_e, Real.exp_le_exp] at h
  exact le_of_mul_le_mul_left (by linarith) kap_pos

/-! ## Monotonicity of the static flux -/

/-- The static flux grows if `d` and `g` go down and `f` goes up, as long as it is positive. -/
lemma staticFlux_mono {a b : ℝ} {r s : Rates} (ha : 0 < a) (hb : 0 ≤ b) (hr : ∀ i, 0 < r i)
    (hs : ∀ i, 0 < s i) (he : s.e = r.e) (hd : s.d ≤ r.d) (hg : s.g ≤ r.g) (hf : r.f ≤ s.f)
    (hpos : 0 < staticFlux a b r) : staticFlux a b r ≤ staticFlux a b s := by
  have r0 : 0 < r.d := hr 0
  have r1 : 0 < r.e := hr 1
  have r2 : 0 < r.f := hr 2
  have r3 : 0 < r.g := hr 3
  have s0 : 0 < s.d := hs 0
  have s2 : 0 < s.f := hs 2
  have s3 : 0 < s.g := hs 3
  have hDr : 0 < r.d * r.e + r.d * r.g + r.f * r.e + a * (r.g + r.e + r.f) + b * (r.d + r.f + r.g) := by
    positivity
  have hNr : 0 < a * r.f * r.e - b * r.d * r.g := (div_pos_iff_of_pos_right hDr).1 hpos
  unfold staticFlux
  rw [he]
  have hDm : 0 < s.d * r.e + s.d * s.g + r.f * r.e + a * (s.g + r.e + r.f) + b * (s.d + r.f + s.g) := by
    positivity
  have hDs : 0 < s.d * r.e + s.d * s.g + s.f * r.e + a * (s.g + r.e + s.f) + b * (s.d + s.f + s.g) := by
    positivity
  have hdg : s.d * s.g ≤ r.d * r.g := mul_le_mul hd hg s3.le r0.le
  have hbdg : b * (s.d * s.g) ≤ b * (r.d * r.g) := mul_le_mul_of_nonneg_left hdg hb
  refine le_trans (b := (a * r.f * r.e - b * s.d * s.g) /
    (s.d * r.e + s.d * s.g + r.f * r.e + a * (s.g + r.e + r.f) + b * (s.d + r.f + s.g))) ?_ ?_
  · have h1 : s.d * r.e ≤ r.d * r.e := mul_le_mul_of_nonneg_right hd r1.le
    have h2 : a * s.g ≤ a * r.g := mul_le_mul_of_nonneg_left hg ha.le
    have h3 : b * s.d ≤ b * r.d := mul_le_mul_of_nonneg_left hd hb
    have h4 : b * s.g ≤ b * r.g := mul_le_mul_of_nonneg_left hg hb
    exact div_le_div₀ (by linarith) (by linarith) hDm (by linarith)
  · rw [div_le_div_iff₀ hDm hDs]
    have h5 : 0 ≤ (s.f - r.f) * (a * r.e * (s.d * r.e + s.d * s.g + a * s.g + a * r.e + b * s.d + b * s.g) +
        b * s.d * s.g * (r.e + a + b)) :=
      mul_nonneg (sub_nonneg.2 hf) (by positivity)
    linarith

/-! ## Closed convex hulls and Jensen's inequality -/

/-- A convex inequality between the rate `e` and a linear function of the rates passes to the closed
convex hull. -/
lemma hull_ineq {S : Set Rates} {I : Set ℝ} (hI : Convex ℝ I) (hIc : IsClosed I) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) (hφc : ContinuousOn φ I) (L : Rates →L[ℝ] ℝ)
    (hS : ∀ r ∈ S, r 1 ∈ I ∧ φ (r 1) ≤ L r) :
    ∀ r ∈ closure (convexHull ℝ S), r 1 ∈ I ∧ φ (r 1) ≤ L r := by
  have hcl : IsClosed {r : Rates | r 1 ∈ I ∧ φ (r 1) ≤ L r} := by
    have h1 : IsClosed {r : Rates | r 1 ∈ I} := hIc.preimage (continuous_apply 1)
    exact h1.isClosed_le (hφc.comp (continuous_apply 1).continuousOn fun r hr => hr)
      L.continuous.continuousOn
  have hcv : Convex ℝ {r : Rates | r 1 ∈ I ∧ φ (r 1) ≤ L r} := by
    intro r hr s hs p q hp hq hpq
    refine ⟨hI hr.1 hs.1 hp hq hpq, ?_⟩
    have h1 := hφ.2 hr.1 hs.1 hp hq hpq
    rw [map_add, map_smul, map_smul]
    refine h1.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hr.2 hp) (mul_le_mul_of_nonneg_left hs.2 hq)
  exact closure_minimal (convexHull_min hS hcv) hcl

/-- The coordinate `i` of the rates as a continuous linear map. -/
noncomputable def coord (i : Fin 4) : Rates →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma coord_apply (i : Fin 4) (r : Rates) : coord i r = r i := rfl

/-- `x ↦ x^p` is convex on the positive numbers for `p ≤ 0`. -/
lemma convexOn_rpow_nonpos {p : ℝ} (hp : p ≤ 0) : ConvexOn ℝ (Ioi 0) fun x : ℝ => x ^ p := by
  have h1 : ConvexOn ℝ (Ioi 0) fun x : ℝ => p * Real.log x := by
    have h2 := (strictConcaveOn_log_Ioi.concaveOn.neg).smul (neg_nonneg.2 hp)
    refine h2.congr fun x _ => ?_
    simp
  refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
  have h2 := h1.2 hx hy hs ht hst
  have h3 := convexOn_exp.2 (mem_univ (p * Real.log x)) (mem_univ (p * Real.log y)) hs ht hst
  have key : ∀ z : ℝ, 0 < z → z ^ p = Real.exp (p * Real.log z) := fun z hz => by
    rw [Real.rpow_def_of_pos hz, mul_comm]
  have hz : 0 < s • x + t • y := (convex_Ioi (0 : ℝ)) hx hy hs ht hst
  change (s • x + t • y) ^ p ≤ s • x ^ p + t • y ^ p
  rw [key _ hz, key x hx, key y hy]
  exact (Real.exp_le_exp.2 h2).trans h3

/-- The three Jensen inequalities for the closed convex hull of rates that lie on the power laws with
`e` in a closed interval `[e₀, e₁]`, `e₀ > 0`. -/
lemma hull_powers {α e₀ e₁ : ℝ} (hα : α ∈ Ioo 0 1) (he₀ : 0 < e₀) {S : Set Rates}
    (hS : ∀ r ∈ S, r.e ∈ Icc e₀ e₁ ∧ r.f ≤ coefF α * r.e ^ α ∧ coefG α * r.e ^ (α - 1) ≤ r.g) :
    ∀ r ∈ closure (convexHull ℝ S), r.e ∈ Icc e₀ e₁ ∧ r.f ≤ coefF α * r.e ^ α ∧
      coefG α * r.e ^ (α - 1) ≤ r.g := by
  intro r hr
  have hsub : Icc e₀ e₁ ⊆ Ioi 0 := fun x hx => he₀.trans_le hx.1
  have hcont : ∀ p : ℝ, ContinuousOn (fun x : ℝ => x ^ p) (Icc e₀ e₁) := fun p =>
    continuousOn_id.rpow_const fun x hx => Or.inl (hsub hx).ne'
  have h1 := hull_ineq (S := S) (convex_Icc e₀ e₁) isClosed_Icc (φ := fun x => coefG α * x ^ (α - 1))
    (((convexOn_rpow_nonpos (by linarith [hα.2])).subset hsub (convex_Icc _ _)).smul (Real.exp_pos _).le)
    ((hcont _).const_smul (coefG α)) (coord 3) (fun s hs => ⟨(hS s hs).1, (hS s hs).2.2⟩) r hr
  have h2 := hull_ineq (S := S) (convex_Icc e₀ e₁) isClosed_Icc (φ := fun x => -(coefF α * x ^ α))
    ((((Real.concaveOn_rpow hα.1.le hα.2.le).subset (fun x hx => (hsub hx).le) (convex_Icc _ _)).smul
      (Real.exp_pos _).le).neg) ((hcont _).const_smul (coefF α)).neg (-coord 2)
    (fun s hs => ⟨(hS s hs).1, neg_le_neg (hS s hs).2.1⟩) r hr
  exact ⟨h1.1, neg_le_neg_iff.1 h2.2, h1.2⟩

/-- `d ≥ D e²` passes to the closed convex hull. -/
lemma hull_square {S : Set Rates} (hS : ∀ r ∈ S, coefD * r.e ^ 2 ≤ r.d) :
    ∀ r ∈ closure (convexHull ℝ S), coefD * r.e ^ 2 ≤ r.d := by
  intro r hr
  have h := hull_ineq (S := S) convex_univ isClosed_univ (φ := fun x => coefD * x ^ 2)
    ((even_two.convexOn_pow).smul (Real.exp_pos _).le) (by fun_prop) (coord 0)
    (fun s hs => ⟨mem_univ _, hS s hs⟩) r hr
  exact h.2

/-! ## Static states of the rates (6.1) -/

lemma foley_flux_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) (α E : ℝ) :
    0 < staticFlux a b (foleyRates α E) := by
  have h0 : 0 < (foleyRates α E).d := foley_pos α E 0
  have h1 : 0 < (foleyRates α E).e := foley_pos α E 1
  have h2 : 0 < (foleyRates α E).f := foley_pos α E 2
  have h3 : 0 < (foleyRates α E).g := foley_pos α E 3
  have ha : 0 < a := hb.trans hab
  refine div_pos ?_ (by positivity)
  have h4 : a * (foleyRates α E).f * (foleyRates α E).e - b * (foleyRates α E).d * (foleyRates α E).g =
      (a - b) * ((foleyRates α E).f * (foleyRates α E).e) := by
    linear_combination (-b) * foley_balance α E
  rw [h4]
  exact mul_pos (sub_pos.2 hab) (mul_pos h2 h1)

lemma continuous_foley_flux {a b : ℝ} (hb : 0 < b) (hab : b < a) (α : ℝ) :
    Continuous fun E => staticFlux a b (foleyRates α E) := by
  have hc : ∀ i, Continuous fun E => foleyRates α E i := fun i =>
    (continuous_apply i).comp (continuous_foley α)
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have ha : 0 < a := hb.trans hab
  refine Continuous.div ?_ ?_ fun E => ?_
  · simp only [Rates.d, Rates.e, Rates.f, Rates.g]; fun_prop
  · simp only [Rates.d, Rates.e, Rates.f, Rates.g]; fun_prop
  · exact (balanceDet_pos (r := foleyRates α E) ha hb.le (foley_pos α E)).ne'

/-- The static state of positive rates belongs to the stationary turnovers. -/
lemma staticFlux_mem {a b : ℝ} {S : Set Rates} {r : Rates} (ha : 0 < a) (hb : 0 ≤ b) (hrS : r ∈ S)
    (hr : ∀ i, 0 < r i) : staticFlux a b r ∈ stationaryTurnovers a b S := by
  have hD := balanceDet_pos ha hb hr
  have hst := stationary_exists_of_nonneg ha.le hb (fun i => (hr i).le) hD
  exact ⟨r, hrS, _, _, hst, (turnover_eq_staticFlux hD.ne' hst.2.1 hst.2.2).symm⟩

/-- Rates that lie on the right side of the power laws have at most the static flux of the same `e`. -/
lemma flux_le_of_powers {a b α E : ℝ} (hb : 0 < b) (hab : b < a) {r : Rates} (he : (foleyRates α E).e = r.e)
    (hd : coefD * r.e ^ 2 ≤ r.d) (hf : r.f ≤ coefF α * r.e ^ α) (hf0 : 0 < r.f)
    (hg : coefG α * r.e ^ (α - 1) ≤ r.g) : staticFlux a b r ≤ staticFlux a b (foleyRates α E) := by
  rcases le_or_gt (staticFlux a b r) 0 with h | h
  · exact h.trans (foley_flux_pos hb hab α E).le
  have hs := foley_pos α E
  have h0 : (foleyRates α E).d ≤ r.d := by rw [foley_d_power, he]; exact hd
  have h2 : r.f ≤ (foleyRates α E).f := by rw [foley_f_power, he]; exact hf
  have h3 : (foleyRates α E).g ≤ r.g := by rw [foley_g_power, he]; exact hg
  have hr : ∀ i, 0 < r i := fun i => fin4_forall (P := fun i => 0 < r i)
    ((hs 0).trans_le h0) (lt_of_lt_of_eq (hs 1) he) hf0 ((hs 3).trans_le h3) i
  exact staticFlux_mono (hb.trans hab) hb.le hr hs he h0 h3 h2 h

/-- Positive coordinates stay positive in the closed convex hull of a compact set. -/
lemma hull_pos {S : Set Rates} (hS : IsCompact S) {i : Fin 4} (hpos : ∀ r ∈ S, 0 < r i) :
    ∀ r ∈ closure (convexHull ℝ S), 0 < r i := by
  intro r hr
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at hr
  obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn hne (continuous_apply i).continuousOn
  have h1 : r ∈ {r : Rates | s i ≤ r i} := by
    refine closure_minimal (convexHull_min (fun q hq => hmin hq) ?_) ?_ hr
    · exact convex_halfSpace_ge (f := fun r : Rates => r i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
    · exact isClosed_le continuous_const (continuous_apply i)
  exact (hpos s hs).trans_le h1

theorem theorem_6_1_fast_static_proof (a b α : ℝ) (hb : 0 < b) (hab : b < a) (hα : α ∈ Ioo 0 1)
    (E₀ E₁ : ℝ) (hE : E₀ ≤ E₁) :
    (∀ r : Rates, (∀ i, 0 < r i) → ∀ x y, IsStationary a b r x y →
      turnover b r x y = staticFlux a b r) ∧
    ∃ E ∈ Icc E₀ E₁, 0 < staticFlux a b (foleyRates α E) ∧
      (∀ E' ∈ Icc E₀ E₁, staticFlux a b (foleyRates α E') ≤ staticFlux a b (foleyRates α E)) ∧
      IsGreatest (stationaryTurnovers a b
        (closure (convexHull ℝ (foleyRates α '' Icc E₀ E₁)))) (staticFlux a b (foleyRates α E)) := by
  have ha : 0 < a := hb.trans hab
  refine ⟨fun r hr x y hst =>
    turnover_eq_staticFlux (balanceDet_pos ha hb.le hr).ne' hst.2.1 hst.2.2, ?_⟩
  obtain ⟨E, hEmem, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hE)
    (continuous_foley_flux hb hab α).continuousOn
  refine ⟨E, hEmem, foley_flux_pos hb hab α E, fun E' hE' => hmax hE', ?_, ?_⟩
  · exact staticFlux_mem ha hb.le (subset_closure (subset_convexHull ℝ _ ⟨E, hEmem, rfl⟩)) (foley_pos α E)
  · rintro J ⟨r, hr, x, y, hst, rfl⟩
    have hcomp : IsCompact (foleyRates α '' Icc E₀ E₁) := isCompact_Icc.image (continuous_foley α)
    have hpos : ∀ i, 0 < r i := fun i =>
      hull_pos hcomp (i := i) (by rintro _ ⟨E', -, rfl⟩; exact foley_pos α E' i) r hr
    rw [turnover_eq_staticFlux (balanceDet_pos ha hb.le hpos).ne' hst.2.1 hst.2.2]
    have h1 := hull_powers (α := α) (e₀ := (foleyRates α E₁).e) (e₁ := (foleyRates α E₀).e) hα
      (foley_pos α E₁ 1) (S := foleyRates α '' Icc E₀ E₁) (by
        rintro _ ⟨E', hE', rfl⟩
        exact ⟨⟨foley_e_anti α hE'.2, foley_e_anti α hE'.1⟩, (foley_f_power α E').le,
          (foley_g_power α E').ge⟩) r hr
    have h2 := hull_square (S := foleyRates α '' Icc E₀ E₁) (by
      rintro _ ⟨E', hE', rfl⟩; exact (foley_d_power α E').ge) r hr
    obtain ⟨E', hE'⟩ := exists_energy α (z := r.e) (hpos 1)
    have hmem : E' ∈ Icc E₀ E₁ := by
      constructor
      · exact energy_le_of_e (α := α) (by rw [hE']; exact h1.1.2)
      · exact energy_le_of_e (α := α) (by rw [hE']; exact h1.1.1)
    exact (flux_le_of_powers hb hab hE' h2 h1.2.1 (hpos 2) h1.2.2).trans (hmax hmem)

/-! ## The reciprocal static flux is a sum of exponentials -/

/-- `(a - b) / J` as a sum of exponentials of affine functions of `E`. -/
noncomputable def recip (a b α E : ℝ) : ℝ :=
  Real.exp ((α - 2) * kap * E + (bet + 1.4 * (1 - α) * kap)) + 2 +
    (a + b) * Real.exp (2 * kap * E + (-lam13 - 1.4 * kap)) +
    a * Real.exp (α * kap * E + (bet - lam13 - 1.4 * α * kap)) +
    (a + b) * Real.exp (kap * E + -lam13) +
    b * Real.exp ((α - 1) * kap * E + (bet - lam13 - 1.4 * (α - 1) * kap))

lemma inv_flux {a b : ℝ} (hb : 0 < b) (hab : b < a) (α E : ℝ) :
    1 / staticFlux a b (foleyRates α E) = recip a b α E / (a - b) := by
  have h0 : 0 < (foleyRates α E).d := foley_pos α E 0
  have h1 : 0 < (foleyRates α E).e := foley_pos α E 1
  have h2 : 0 < (foleyRates α E).f := foley_pos α E 2
  have h3 : 0 < (foleyRates α E).g := foley_pos α E 3
  have hab' : 0 < a - b := sub_pos.2 hab
  have hbal := foley_balance α E
  have e1 : Real.exp ((α - 2) * kap * E + (bet + 1.4 * (1 - α) * kap)) =
      (foleyRates α E).d / (foleyRates α E).f := by
    rw [foley_d, foley_f, ← Real.exp_sub]; congr 1; ring
  have e2 : Real.exp (2 * kap * E + (-lam13 - 1.4 * kap)) = 1 / (foleyRates α E).d := by
    rw [foley_d, one_div, ← Real.exp_neg]; congr 1; ring
  have e3 : Real.exp (α * kap * E + (bet - lam13 - 1.4 * α * kap)) = 1 / (foleyRates α E).f := by
    rw [foley_f, one_div, ← Real.exp_neg]; congr 1; ring
  have e4 : Real.exp (kap * E + -lam13) = 1 / (foleyRates α E).e := by
    rw [foley_e α, one_div, ← Real.exp_neg]; congr 1; ring
  have e5 : Real.exp ((α - 1) * kap * E + (bet - lam13 - 1.4 * (α - 1) * kap)) =
      1 / (foleyRates α E).g := by
    rw [foley_g, one_div, ← Real.exp_neg]; congr 1; ring
  unfold recip staticFlux
  rw [e1, e2, e3, e4, e5]
  set d := (foleyRates α E).d
  set e := (foleyRates α E).e
  set f := (foleyRates α E).f
  set g := (foleyRates α E).g
  have hd : d = f * e / g := by rw [eq_div_iff h3.ne']; exact hbal
  have hN : a * f * e - b * d * g = (a - b) * (f * e) := by linear_combination (-b) * hbal
  rw [hN, hd]
  field_simp
  ring

lemma convexOn_exp_affine {c : ℝ} (hc : 0 ≤ c) (m k : ℝ) :
    ConvexOn ℝ univ fun E : ℝ => c * Real.exp (m * E + k) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  have h := convexOn_exp.2 (mem_univ (m * x + k)) (mem_univ (m * y + k)) hp hq hpq
  simp only [smul_eq_mul] at h ⊢
  have h1 : m * (p * x + q * y) + k = p * (m * x + k) + q * (m * y + k) := by
    linear_combination (-k) * hpq
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h hc]

lemma strictConvexOn_exp_affine {c : ℝ} (hc : 0 < c) {m : ℝ} (hm : m ≠ 0) (k : ℝ) :
    StrictConvexOn ℝ univ fun E : ℝ => c * Real.exp (m * E + k) := by
  refine ⟨convex_univ, fun x _ y _ hxy p q hp hq hpq => ?_⟩
  have hne : m * x + k ≠ m * y + k := fun h => hxy (mul_left_cancel₀ hm (by linarith))
  have h := strictConvexOn_exp.2 (mem_univ (m * x + k)) (mem_univ (m * y + k)) hne hp hq hpq
  simp only [smul_eq_mul] at h ⊢
  have h1 : m * (p * x + q * y) + k = p * (m * x + k) + q * (m * y + k) := by
    linear_combination (-k) * hpq
  rw [h1]
  nlinarith [mul_lt_mul_of_pos_left h hc]

lemma strictConvexOn_recip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    StrictConvexOn ℝ univ (recip a b α) := by
  have h1 := convexOn_exp_affine zero_le_one ((α - 2) * kap) (bet + 1.4 * (1 - α) * kap)
  have h2 := convexOn_exp_affine (add_pos ha hb).le (2 * kap) (-lam13 - 1.4 * kap)
  have h3 := convexOn_exp_affine ha.le (α * kap) (bet - lam13 - 1.4 * α * kap)
  have h4 := strictConvexOn_exp_affine (add_pos ha hb) kap_pos.ne' (-lam13)
  have h5 := convexOn_exp_affine hb.le ((α - 1) * kap) (bet - lam13 - 1.4 * (α - 1) * kap)
  have h6 := (((((h1.add (convexOn_const 2 convex_univ)).add h2).add h3).add_strictConvexOn h4).add_convexOn
    h5)
  refine h6.congr fun E _ => ?_
  simp only [Pi.add_apply, recip, one_mul]

lemma strictConvexOn_inv_flux {a b : ℝ} (hb : 0 < b) (hab : b < a) (α : ℝ) :
    StrictConvexOn ℝ univ fun E => 1 / staticFlux a b (foleyRates α E) := by
  have h := strictConvexOn_recip (hb.trans hab) hb α
  have hc : 0 < (a - b)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  refine ⟨convex_univ, fun x hx y hy hxy p q hp hq hpq => ?_⟩
  have h1 := h.2 hx hy hxy hp hq hpq
  simp only [inv_flux hb hab, smul_eq_mul, div_eq_mul_inv] at h1 ⊢
  nlinarith [mul_lt_mul_of_pos_right h1 hc]

end NoPumping
