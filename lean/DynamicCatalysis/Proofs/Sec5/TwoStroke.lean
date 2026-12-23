-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec5.CycleChain

/-! # Theorem 5.2 (1): the two-stroke square wave

All errors are at most a constant times `ε = 1/K`. The constants depend on `b`, `t` and `s` only. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

/-! ## Relaxation with a small error -/

lemma relax_le {z k : ℝ → ℝ} {lam S ε : ℝ} (hS : 0 ≤ S) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hd : ∀ τ ∈ Icc 0 S, HasDerivAt z (-(lam * z τ) + k τ) τ) (hk : ∀ τ ∈ Icc 0 S, k τ ≤ ε) :
    z S ≤ Real.exp (-(lam * S)) * z 0 + ε * S := by
  have hg : ∀ τ ∈ Icc 0 S, HasDerivAt (fun τ => Real.exp (lam * τ) * z τ - Real.exp (lam * S) * ε * τ)
      (Real.exp (lam * τ) * k τ - Real.exp (lam * S) * ε) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ : ℝ => lam * τ) lam τ := by simpa using (hasDerivAt_id τ).const_mul lam
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (lam * S) * ε * τ) (Real.exp (lam * S) * ε) τ := by
      simpa using (hasDerivAt_id τ).const_mul (Real.exp (lam * S) * ε)
    exact ((h1.exp.mul (hd τ hτ)).sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn (fun τ => Real.exp (lam * τ) * z τ - Real.exp (lam * S) * ε * τ) (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 S)
      (fun τ hτ => (hg τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hg τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    have hτ' := interior_subset hτ
    rw [(hg τ hτ').deriv]
    have h3 : Real.exp (lam * τ) ≤ Real.exp (lam * S) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ'.2 hlam)
    calc _ ≤ Real.exp (lam * τ) * ε - Real.exp (lam * S) * ε := by
          linarith [mul_le_mul_of_nonneg_left (hk τ hτ') (Real.exp_pos (lam * τ)).le]
      _ ≤ 0 := by linarith [mul_le_mul_of_nonneg_right h3 hε]
  have h4 := hanti (left_mem_Icc.2 hS) (right_mem_Icc.2 hS) hS
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(lam * S))).le
  have h6 : Real.exp (-(lam * S)) * Real.exp (lam * S) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h7 : Real.exp (-(lam * S)) * (Real.exp (lam * S) * z S - Real.exp (lam * S) * ε * S) =
      z S - ε * S := by linear_combination (z S - ε * S) * h6
  linarith

/-- The error of `z' = -λ z + k` against pure relaxation. -/
lemma relax {z k : ℝ → ℝ} {lam S ε : ℝ} (hS : 0 ≤ S) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hd : ∀ τ ∈ Icc 0 S, HasDerivAt z (-(lam * z τ) + k τ) τ) (hk : ∀ τ ∈ Icc 0 S, |k τ| ≤ ε) :
    |z S - Real.exp (-(lam * S)) * z 0| ≤ ε * S := by
  have h1 := relax_le hS hlam hε hd fun τ hτ => (abs_le.1 (hk τ hτ)).2
  have h2 := relax_le (z := fun τ => -z τ) (k := fun τ => -k τ) hS hlam hε
    (fun τ hτ => ((hd τ hτ).neg).congr_deriv (by ring)) fun τ hτ => by linarith [(abs_le.1 (hk τ hτ)).1]
  rw [abs_le]; constructor <;> linarith

/-! ## The two strokes -/

section Phases

variable {b ε K : ℝ} {r : Rates}

lemma phase_facts (hb : 0 ≤ b) (hr : ∀ i, 0 ≤ r i) {p : Vec 3} (hp : IsProb p) {τ : ℝ} (hτ : 0 ≤ τ) :
    let u := flow (cycleGen b r) τ p
    (0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2) ∧ (u 0 ≤ 1 ∧ u 1 ≤ 1 ∧ u 2 ≤ 1) ∧ u 0 + u 1 + u 2 = 1 := by
  intro u
  have h := (isGenerator_cycle hb hr).flow_prob hτ hp
  have h2 := h.2
  rw [Fin.sum_univ_three] at h2
  have h3 := h.1 0
  have h4 := h.1 1
  have h5 := h.1 2
  exact ⟨⟨h3, h4, h5⟩, ⟨by linarith, by linarith, by linarith⟩, h2⟩

lemma phase_deriv (b : ℝ) (r : Rates) (p : Vec 3) (τ : ℝ) :
    HasDerivAt (fun τ => flow (cycleGen b r) τ p 0) (-((1 + b) * flow (cycleGen b r) τ p 0) +
      r.d * flow (cycleGen b r) τ p 1 + r.e * flow (cycleGen b r) τ p 2) τ ∧
    HasDerivAt (fun τ => flow (cycleGen b r) τ p 1) (flow (cycleGen b r) τ p 0 -
      (r.d + r.f) * flow (cycleGen b r) τ p 1 + r.g * flow (cycleGen b r) τ p 2) τ ∧
    HasDerivAt (fun τ => flow (cycleGen b r) τ p 2) (b * flow (cycleGen b r) τ p 0 +
      r.f * flow (cycleGen b r) τ p 1 - (r.e + r.g) * flow (cycleGen b r) τ p 2) τ := by
  have h := hasDerivAt_pi.1 (hasDerivAt_flow (cycleGen b r) p τ)
  rw [cycle_mulVec] at h
  exact ⟨h 0, h 1, h 2⟩

/-- A product of a number in `[0, ε]` and one in `[0, 1]`. -/
lemma small_mul {a c ε : ℝ} (ha : 0 ≤ a) (haε : a ≤ ε) (hc : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ a * c ∧ a * c ≤ ε :=
  ⟨mul_nonneg ha hc, by nlinarith⟩

/-- **The strong stroke:** `d, e, g ≤ ε` and `f = 1`. -/
lemma strong_stroke (hb : 0 ≤ b) (hε : 0 ≤ ε) (hr : ∀ i, 0 ≤ r i) (hd : r.d ≤ ε) (he : r.e ≤ ε)
    (hf : r.f = 1) (hg : r.g ≤ ε) {t : ℝ} (ht : 0 ≤ t) {p : Vec 3} (hp : IsProb p) :
    |flow (cycleGen b r) t p 0 - Real.exp (-((1 + b) * t)) * p 0| ≤ 2 * ε * t ∧
    |flow (cycleGen b r) t p 1 - p 0 * inflow b t - Real.exp (-t) * p 1| ≤ (2 * ε * t + ε) * t := by
  have h0 : 0 ≤ r.d := hr 0
  have h1 : 0 ≤ r.e := hr 1
  have h3 : 0 ≤ r.g := hr 3
  have hv : ∀ τ, 0 ≤ τ → |flow (cycleGen b r) τ p 0 - Real.exp (-((1 + b) * τ)) * p 0| ≤ 2 * ε * τ := by
    intro τ hτ
    have h4 := relax (z := fun τ => flow (cycleGen b r) τ p 0)
      (k := fun τ => r.d * flow (cycleGen b r) τ p 1 + r.e * flow (cycleGen b r) τ p 2)
      (lam := 1 + b) (S := τ) (ε := 2 * ε) hτ (by positivity) (by positivity)
      (fun σ _ => (phase_deriv b r p σ).1.congr_deriv (by ring)) fun σ hσ => by
        obtain ⟨⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩, -⟩ := phase_facts hb hr hp hσ.1
        have k1 := small_mul h0 hd a1 c1
        have k2 := small_mul h1 he a2 c2
        rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    simpa [flow_zero] using h4
  refine ⟨hv t ht, ?_⟩
  have hI : ∀ τ, HasDerivAt (inflow b) (-inflow b τ + Real.exp (-((1 + b) * τ))) τ := fun τ => by
    refine HasDerivAt.congr_deriv (f := inflow b) ((hasDerivAt_exp_neg τ).mul (hasDerivAt_iexp b τ)) ?_
    rw [exp_split]; unfold inflow; ring
  have h5 := relax (z := fun τ => flow (cycleGen b r) τ p 1 - p 0 * inflow b τ)
    (k := fun τ => (flow (cycleGen b r) τ p 0 - Real.exp (-((1 + b) * τ)) * p 0) -
      r.d * flow (cycleGen b r) τ p 1 + r.g * flow (cycleGen b r) τ p 2)
    (lam := 1) (S := t) (ε := 2 * ε * t + ε) ht zero_le_one (by positivity)
    (fun σ _ => ((phase_deriv b r p σ).2.1.sub ((hI σ).const_mul (p 0))).congr_deriv (by rw [hf]; ring))
    fun σ hσ => by
      obtain ⟨⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩, -⟩ := phase_facts hb hr hp hσ.1
      have k1 := small_mul h0 hd a1 c1
      have k2 := small_mul h3 hg a2 c2
      have k3 := abs_le.1 (hv σ hσ.1)
      have k4 : 2 * ε * σ ≤ 2 * ε * t := mul_le_mul_of_nonneg_left hσ.2 (by positivity)
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  simp only [flow_zero, one_mul] at h5
  have h6 : inflow b 0 = 0 := by simp [inflow, iexp]
  rw [h6, mul_zero, sub_zero] at h5
  exact h5

/-- **The weak stroke:** `d = K`, `e = 1`, `f, g ≤ ε`, `K ε = 1`. -/
lemma weak_stroke (hb : 0 ≤ b) (hε : 0 < ε) (hε1 : ε ≤ 1) (hKε : K * ε = 1) (hr : ∀ i, 0 ≤ r i)
    (hd : r.d = K) (he : r.e = 1) (hf : r.f = ε) (hg : r.g ≤ ε) {s : ℝ} (hs : 0 < s) {p : Vec 3}
    (hp : IsProb p) :
    flow (cycleGen b r) s p 1 ≤ (2 + 1 / s) * ε ∧
    |(1 - flow (cycleGen b r) s p 0) - b / (1 + b) - Real.exp (-((1 + b) * s)) * (p 2 - b / (1 + b))| ≤
      ((2 + 3 * b + (1 + b) * b) * s + b + (2 + 1 / s)) * ε := by
  have h3 : 0 ≤ r.g := hr 3
  have hK : 0 < K := by
    by_contra h; have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε.le; linarith
  have hr1 : (0 : ℝ) < 1 + b := by positivity
  -- the first coverage
  have hx : flow (cycleGen b r) s p 1 ≤ (2 + 1 / s) * ε := by
    have h4 := relax_le (z := fun τ => flow (cycleGen b r) τ p 1 - 2 * ε)
      (k := fun τ => flow (cycleGen b r) τ p 0 - ε * flow (cycleGen b r) τ p 1 +
        r.g * flow (cycleGen b r) τ p 2 - 2) (lam := K) (S := s) (ε := 0) hs.le hK.le le_rfl
      (fun σ _ => ((phase_deriv b r p σ).2.1.sub_const (2 * ε)).congr_deriv (by
        rw [hd, hf]; linear_combination -2 * hKε)) fun σ hσ => by
        obtain ⟨⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩, -⟩ := phase_facts hb hr hp hσ.1
        have k1 := small_mul hε.le le_rfl a1 c1
        have k2 := small_mul h3 hg a2 c2
        linarith [k1.1, k2.2]
    simp only [flow_zero, zero_mul, add_zero] at h4
    have h5 : Real.exp (-(K * s)) ≤ 1 / s * ε := by
      have h6 := Real.add_one_le_exp (K * s)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      have h7 : (1 / s * ε)⁻¹ = K * s :=
        inv_eq_of_mul_eq_one_right (by field_simp; linarith)
      rw [h7]; linarith
    have h8 : p 1 ≤ 1 := by
      have := hp.2; rw [Fin.sum_univ_three] at this; linarith [hp.1 0, hp.1 2]
    have h9 : Real.exp (-(K * s)) * (p 1 - 2 * ε) ≤ Real.exp (-(K * s)) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    linarith
  refine ⟨hx, ?_⟩
  -- the second coverage, corrected by a multiple of the first
  have h4 := relax (z := fun τ => flow (cycleGen b r) τ p 2 - b * ε * flow (cycleGen b r) τ p 1 - b / (1 + b))
    (k := fun τ => ε * flow (cycleGen b r) τ p 1 - r.g * flow (cycleGen b r) τ p 2 -
      b * ε * flow (cycleGen b r) τ p 0 + b * ε * ε * flow (cycleGen b r) τ p 1 -
      b * ε * r.g * flow (cycleGen b r) τ p 2 - (1 + b) * b * ε * flow (cycleGen b r) τ p 1)
    (lam := 1 + b) (S := s) (ε := (2 + 3 * b + (1 + b) * b) * ε) hs.le hr1.le (by positivity)
    (fun σ hσ => ((((phase_deriv b r p σ).2.2).sub (((phase_deriv b r p σ).2.1).const_mul (b * ε))).sub_const
      (b / (1 + b))).congr_deriv (by
        have h5 := (phase_facts hb hr hp hσ.1).2.2
        have h6 : (1 + b) * (b / (1 + b)) = b := by field_simp
        rw [hd, he, hf]
        linear_combination b * h5 - h6 + b * flow (cycleGen b r) σ p 1 * hKε)) fun σ hσ => by
      obtain ⟨⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩, -⟩ := phase_facts hb hr hp hσ.1
      have k1 := small_mul hε.le le_rfl a1 c1
      have k2 := small_mul h3 hg a2 c2
      have k3 := small_mul hε.le le_rfl a0 c0
      have k4 := small_mul k1.1 k1.2 hε.le hε1
      have k5 := small_mul k2.1 k2.2 hε.le hε1
      have m3 := mul_le_mul_of_nonneg_left k3.2 hb
      have m3' := mul_nonneg hb k3.1
      have m4 := mul_le_mul_of_nonneg_left k4.2 hb
      have m4' := mul_nonneg hb k4.1
      have m5 := mul_le_mul_of_nonneg_left k5.2 hb
      have m5' := mul_nonneg hb k5.1
      have m6 := mul_le_mul_of_nonneg_left k1.2 (mul_nonneg hr1.le hb)
      have m6' := mul_nonneg (mul_nonneg hr1.le hb) k1.1
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  simp only [flow_zero] at h4
  obtain ⟨⟨a0, a1, a2⟩, ⟨c0, c1, c2⟩, hsum⟩ := phase_facts hb hr hp hs.le
  have hp1 : 0 ≤ p 1 := hp.1 1
  have hp1' : p 1 ≤ 1 := by
    have := hp.2; rw [Fin.sum_univ_three] at this; linarith [hp.1 0, hp.1 2]
  have hw0 := (Real.exp_pos (-((1 + b) * s))).le
  have hw1 : Real.exp (-((1 + b) * s)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  set w := Real.exp (-((1 + b) * s))
  set u0 := flow (cycleGen b r) s p 0
  set u1 := flow (cycleGen b r) s p 1
  set u2 := flow (cycleGen b r) s p 2
  have k1 := small_mul hε.le le_rfl hp1 hp1'
  have k2 := small_mul k1.1 k1.2 hw0 hw1
  have k3 := small_mul hε.le le_rfl a1 c1
  have m2 := mul_le_mul_of_nonneg_left k2.2 hb
  have m2' := mul_nonneg hb k2.1
  have m3 := mul_le_mul_of_nonneg_left k3.2 hb
  have m3' := mul_nonneg hb k3.1
  obtain ⟨e1, e2⟩ := abs_le.1 h4
  have hid : (1 - u0) - b / (1 + b) - w * (p 2 - b / (1 + b)) =
      (u2 - b * ε * u1 - b / (1 + b) - w * (p 2 - b * ε * p 1 - b / (1 + b))) + u1 + b * (ε * u1) -
        b * (ε * p 1 * w) := by linear_combination -hsum
  rw [hid, abs_le]
  constructor <;> nlinarith

end Phases

end NoPumping
