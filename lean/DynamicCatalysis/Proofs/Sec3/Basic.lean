-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Words
public import DynamicCatalysis.Proofs.Core.Caratheodory

/-! # Theorem 3.1, parts (1) and (2): destination-rate generators -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ}

/-! ## Destination-rate generators -/

lemma destGen_mulVec (q v : Vec n) : destGen q *ᵥ v = (∑ i, v i) • q - (∑ i, q i) • v := by
  ext j
  simp only [destGen, mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j), mul_comm]

lemma edgeCurrent_apply (A : Matrix (Fin n) (Fin n) ℝ) (p : Vec n) (i j : Fin n) :
    edgeCurrent A p i j = p i * A j i - p j * A i j := rfl

lemma edgeCurrent_destGen (q p : Vec n) : edgeCurrent (destGen q) p = wedge p q := by
  ext i j
  rw [edgeCurrent_apply, wedge]
  by_cases h : i = j
  · subst h; ring
  · simp [destGen, h, Ne.symm h]

lemma isGenerator_destGen {q : Vec n} (hq : ∀ i, 0 ≤ q i) : IsGenerator (destGen q) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · simp only [destGen, Matrix.of_apply, ite_eq_right h, sub_zero]; exact hq j
  · simp [destGen, Finset.sum_sub_distrib]

lemma isIrreducible_destGen {q : Vec n} (hq : ∀ i, 0 < q i) : IsIrreducible (destGen q) := by
  intro i j
  by_cases h : i = j
  · subst h; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨h, ?_⟩
    simp only [destGen, Matrix.of_apply, ite_eq_right h, sub_zero]; exact hq j

lemma logLinear_pos (n : ℕ) (u : ℝ) (j : Fin n) : 0 < logLinear n u j := Real.exp_pos _

lemma gaussian_sum_pos (hn : 1 ≤ n) (u : ℝ) :
    0 < ∑ r : Fin n, Real.exp (Real.log (16 * n) * (2 * ((r : ℝ) + 1) * u - ((r : ℝ) + 1) ^ 2)) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma one_le_of_fin (j : Fin n) : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j.2)

lemma gaussian_pos (n : ℕ) (u : ℝ) (j : Fin n) : 0 < gaussian n u j :=
  div_pos (Real.exp_pos _) (gaussian_sum_pos (one_le_of_fin j) u)

lemma gaussian_sum (hn : 1 ≤ n) (u : ℝ) : ∑ j, gaussian n u j = 1 := by
  simp only [gaussian, ← Finset.sum_div]
  exact div_self (gaussian_sum_pos hn u).ne'

lemma gaussian_prob (hn : 1 ≤ n) (u : ℝ) : IsProb (gaussian n u) :=
  ⟨fun j => (gaussian_pos n u j).le, gaussian_sum hn u⟩

lemma family_pos {q : ℝ → Vec n} (hq : q = logLinear n ∨ q = gaussian n) (u : ℝ) (j : Fin n) :
    0 < q u j := by
  rcases hq with rfl | rfl
  · exact logLinear_pos n u j
  · exact gaussian_pos n u j

lemma sum_pos_of_pos {q : Vec n} (hn : 1 ≤ n) (hq : ∀ j, 0 < q j) : 0 < ∑ j, q j :=
  Finset.sum_pos (fun j _ => hq j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma equilibrium_prob {q : Vec n} (hn : 1 ≤ n) (hq : ∀ j, 0 < q j) : IsProb (equilibrium q) := by
  refine ⟨fun j => (div_pos (hq j) (sum_pos_of_pos hn hq)).le, ?_⟩
  simp only [equilibrium, ← Finset.sum_div]
  exact div_self (sum_pos_of_pos hn hq).ne'

lemma smul_equilibrium {q : Vec n} (hZ : ∑ i, q i ≠ 0) : (∑ i, q i) • equilibrium q = q := by
  ext j; simp only [Pi.smul_apply, smul_eq_mul, equilibrium]; field_simp

lemma equilibrium_of_sum_one {q : Vec n} (h : ∑ i, q i = 1) : equilibrium q = q := by
  ext j; simp [equilibrium, h]

/-- The flow of a destination-rate generator. -/
lemma flow_destGen {q : Vec n} (hZ : ∑ i, q i ≠ 0) (t : ℝ) (p : Vec n) :
    flow (destGen q) t p = Real.exp (-((∑ i, q i) * t)) • p +
      ((1 - Real.exp (-((∑ i, q i) * t))) * ∑ i, p i) • equilibrium q := by
  set Z := ∑ i, q i with hZdef
  have hE : ∑ i, equilibrium q i = 1 := by
    simp only [equilibrium, ← Finset.sum_div]; exact div_self hZ
  let g : ℝ → Vec n := fun t => Real.exp (-(Z * t)) • p +
    ((1 - Real.exp (-(Z * t))) * ∑ i, p i) • equilibrium q
  have hexp : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-(Z * t))) (-Z * Real.exp (-(Z * t))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -(Z * t)) (-Z) t := by
      simpa [neg_mul] using (hasDerivAt_id t).const_mul (-Z)
    simpa [mul_comm] using h1.exp
  have hsum : ∀ t, ∑ i, g t i = ∑ i, p i := by
    intro t
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hE]
    ring
  have hg : ∀ t, HasDerivAt g (destGen q *ᵥ g t) t := by
    intro t
    have h1 := ((hexp t).smul_const p).add
      ((((hexp t).const_sub 1).mul_const (∑ i, p i)).smul_const (equilibrium q))
    have h2 : destGen q *ᵥ g t = (-Z * Real.exp (-(Z * t))) • p +
        (-(-Z * Real.exp (-(Z * t))) * ∑ i, p i) • equilibrium q := by
      rw [destGen_mulVec, hsum, ← hZdef]
      ext j
      simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, equilibrium, ← hZdef]
      field_simp
      ring
    rw [h2]; exact h1
  have h0 : g 0 = p := by simp [g]
  have := eq_flow_of_hasDerivAt (destGen q) g hg t
  rw [h0] at this
  exact this.symm

lemma flow_destGen_prob {q : Vec n} (hZ : ∑ i, q i ≠ 0) (t : ℝ) {p : Vec n} (hp : ∑ i, p i = 1) :
    flow (destGen q) t p = Real.exp (-((∑ i, q i) * t)) • p +
      (1 - Real.exp (-((∑ i, q i) * t))) • equilibrium q := by
  rw [flow_destGen hZ, hp, mul_one]

/-- The current of one hold. -/
lemma holdCurrent {q : Vec n} (hZ : ∑ i, q i ≠ 0) (t : ℝ) {p : Vec n} (hp : ∑ i, p i = 1) :
    ∫ s in (0 : ℝ)..t, edgeCurrent (destGen q) (flow (destGen q) s p) =
      (1 - Real.exp (-((∑ i, q i) * t))) • wedge p (equilibrium q) := by
  set Z := ∑ i, q i with hZdef
  have h1 : ∀ s, edgeCurrent (destGen q) (flow (destGen q) s p) =
      (Z * Real.exp (-(Z * s))) • wedge p (equilibrium q) := by
    intro s
    rw [edgeCurrent_destGen, flow_destGen_prob hZ s hp, ← hZdef]
    ext i j
    simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, equilibrium, ← hZdef]
    field_simp
    ring
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => -Real.exp (-(Z * s))) (Z * Real.exp (-(Z * s))) s := by
    intro s _
    have h2 : HasDerivAt (fun t : ℝ => -(Z * t)) (-Z) s := by
      simpa [neg_mul] using (hasDerivAt_id s).const_mul (-Z)
    have h3 := h2.exp.neg
    convert h3 using 1; ring
  simp only [h1]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => Z * Real.exp (-(Z * s))).intervalIntegrable _ _)]
  congr 1
  simp; ring

/-! ## Static settings and fast mixtures -/

/-- `q ↦ destGen q` as a linear map. -/
def destGenL (n : ℕ) : Vec n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := destGen
  map_add' p q := by
    ext i j
    simp only [destGen, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c q := by
    ext i j
    simp only [destGen, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, RingHom.id_apply]
    split_ifs <;> ring

theorem theorem_3_1_fast_proof (q : ℝ → Vec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ closure (convexHull ℝ (range fun u => destGen (q u)))) (p : Vec n) (hp : IsProb p)
    (hstat : A *ᵥ p = 0) : edgeCurrent A p = 0 := by
  have h1 : closure (convexHull ℝ (range fun u => destGen (q u))) ⊆
      (LinearMap.range (destGenL n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    refine closure_minimal (convexHull_min ?_ (Submodule.convex _))
      (Submodule.closed_of_finiteDimensional _)
    rintro _ ⟨u, rfl⟩
    exact ⟨q u, rfl⟩
  obtain ⟨v, rfl⟩ := h1 hA
  change destGen v *ᵥ p = 0 at hstat
  change edgeCurrent (destGen v) p = 0
  rw [destGen_mulVec, hp.2, one_smul, sub_eq_zero] at hstat
  rw [edgeCurrent_destGen]
  ext i j
  have hi := congrFun hstat i
  have hj := congrFun hstat j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  simp only [wedge, Pi.zero_apply, hi, hj]
  ring

/-! ## The area law -/

lemma area_law_aux {q₁ q₂ q₃ : Vec n} (h₁ : ∀ i, 0 < q₁ i) (h₂ : ∀ i, 0 < q₂ i) (h₃ : ∀ i, 0 < q₃ i)
    {U : Type*} (Q : U → Vec n) (u₁ u₂ u₃ : U) (hu₁ : Q u₁ = q₁) (hu₂ : Q u₂ = q₂) (hu₃ : Q u₃ = q₃)
    (t₁ t₂ t₃ : Ioi (0 : ℝ)) {p : Vec n} (hp : IsProb p)
    (hper : finalState (fun u => destGen (Q u)) [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = p) :
    totalOutput (fun u => destGen (Q u)) (fun u => edgeCurrent (destGen (Q u)))
        [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p =
      ((1 - Real.exp (-((∑ r, q₁ r) * t₁))) * (1 - Real.exp (-((∑ r, q₂ r) * t₂))) *
        (1 - Real.exp (-((∑ r, q₃ r) * t₃))) /
        (1 - Real.exp (-((∑ r, q₁ r) * t₁)) * Real.exp (-((∑ r, q₂ r) * t₂)) *
          Real.exp (-((∑ r, q₃ r) * t₃)))) •
      wedge (equilibrium q₁ - equilibrium q₃) (equilibrium q₂ - equilibrium q₃) := by
  subst hu₁ hu₂ hu₃
  have hn : 1 ≤ n := by
    by_contra hcon
    have h0 : n = 0 := by omega
    subst h0
    have := hp.2
    simp at this
  have hZ₁ := sum_pos_of_pos hn h₁
  have hZ₂ := sum_pos_of_pos hn h₂
  have hZ₃ := sum_pos_of_pos hn h₃
  have hlt : ∀ (Z : ℝ) (t : Ioi (0 : ℝ)), 0 < Z → Real.exp (-(Z * t)) < 1 := fun Z t hZ => by
    rw [Real.exp_lt_one_iff]; have := mul_pos hZ t.2; linarith
  set a := Real.exp (-((∑ r, Q u₁ r) * t₁)) with ha
  set b := Real.exp (-((∑ r, Q u₂ r) * t₂)) with hb
  set c := Real.exp (-((∑ r, Q u₃ r) * t₃)) with hc
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hc0 : 0 < c := Real.exp_pos _
  have ha1 : a < 1 := hlt _ _ hZ₁
  have hb1 : b < 1 := hlt _ _ hZ₂
  have hc1 : c < 1 := hlt _ _ hZ₃
  set A := equilibrium (Q u₁) with hA
  set B := equilibrium (Q u₂) with hB
  set C := equilibrium (Q u₃) with hC
  have hAp : IsProb A := equilibrium_prob hn h₁
  have hBp : IsProb B := equilibrium_prob hn h₂
  have hCp : IsProb C := equilibrium_prob hn h₃
  set p₁ := flow (destGen (Q u₁)) t₁ p with hp₁
  set p₂ := flow (destGen (Q u₂)) t₂ p₁ with hp₂
  have e1 : p₁ = a • p + (1 - a) • A := flow_destGen_prob hZ₁.ne' _ hp.2
  have s1 : ∑ i, p₁ i = 1 := by rw [hp₁, sum_flow (isGenerator_destGen fun i => (h₁ i).le).column_sum, hp.2]
  have e2 : p₂ = b • p₁ + (1 - b) • B := flow_destGen_prob hZ₂.ne' _ s1
  have s2 : ∑ i, p₂ i = 1 := by rw [hp₂, sum_flow (isGenerator_destGen fun i => (h₂ i).le).column_sum, s1]
  have e3 : p = c • p₂ + (1 - c) • C := by
    have h4 : flow (destGen (Q u₃)) t₃ p₂ = p := hper
    rw [← flow_destGen_prob hZ₃.ne' _ s2, h4]
  have htot : totalOutput (fun u => destGen (Q u)) (fun u => edgeCurrent (destGen (Q u)))
      [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p =
      (1 - a) • wedge p A + ((1 - b) • wedge p₁ B + (1 - c) • wedge p₂ C) := by
    simp only [totalOutput, add_zero]
    rw [holdCurrent hZ₁.ne' _ hp.2, holdCurrent hZ₂.ne' _ s1, holdCurrent hZ₃.ne' _ s2]
  have hD : 1 - a * b * c ≠ 0 := by
    have h5 : a * b < 1 := by nlinarith
    have h6 : a * b * c < 1 := by nlinarith [mul_pos ha0 hb0]
    linarith
  have hsol : ∀ i, p i = (b * c * (1 - a) * A i + c * (1 - b) * B i + (1 - c) * C i) / (1 - a * b * c) := by
    intro i
    have f1 := congrFun e1 i
    have f2 := congrFun e2 i
    have f3 := congrFun e3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2 f3
    rw [eq_div_iff hD]
    rw [f1] at f2; rw [f2] at f3
    linear_combination f3
  rw [htot]
  ext i j
  have f1 : ∀ i, p₁ i = a * p i + (1 - a) * A i := fun i => by rw [e1]; rfl
  have f2 : ∀ i, p₂ i = b * p₁ i + (1 - b) * B i := fun i => by rw [e2]; rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wedge, Pi.sub_apply, f2, f1, hsol i, hsol j]
  field_simp
  ring

theorem theorem_3_1_area_law_proof (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (u₁ u₂ u₃ : ℝ) (t₁ t₂ t₃ : Ioi (0 : ℝ)) (p p' : Vec n) (hp : IsProb p) (hp' : IsProb p')
    (hper : finalState (fun u => destGen (q u)) [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = p)
    (hper' : finalState (fun u => destGen (q u)) [(u₃, t₃), (u₂, t₂), (u₁, t₁)] p' = p') :
    let a := Real.exp (-((∑ r, q u₁ r) * t₁))
    let b := Real.exp (-((∑ r, q u₂ r) * t₂))
    let c := Real.exp (-((∑ r, q u₃ r) * t₃))
    let J := ((1 - a) * (1 - b) * (1 - c) / (1 - a * b * c)) •
      wedge (equilibrium (q u₁) - equilibrium (q u₃)) (equilibrium (q u₂) - equilibrium (q u₃))
    totalOutput (fun u => destGen (q u)) (fun u => edgeCurrent (destGen (q u)))
        [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = J ∧
      totalOutput (fun u => destGen (q u)) (fun u => edgeCurrent (destGen (q u)))
        [(u₃, t₃), (u₂, t₂), (u₁, t₁)] p' = -J := by
  intro a b c J
  have hpos := fun u j => family_pos hq u j
  refine ⟨area_law_aux (hpos u₁) (hpos u₂) (hpos u₃) q u₁ u₂ u₃ rfl rfl rfl t₁ t₂ t₃ hp hper, ?_⟩
  rw [area_law_aux (hpos u₃) (hpos u₂) (hpos u₁) q u₃ u₂ u₁ rfl rfl rfl t₃ t₂ t₁ hp' hper']
  change ((1 - c) * (1 - b) * (1 - a) / (1 - c * b * a)) • _ = -J
  have h1 : (1 - c) * (1 - b) * (1 - a) / (1 - c * b * a) =
      (1 - a) * (1 - b) * (1 - c) / (1 - a * b * c) := by congr 1 <;> ring
  rw [h1]
  ext i j
  simp only [J, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, wedge, Pi.sub_apply]
  ring

/-! ## Two levels -/

theorem theorem_3_1_two_levels_proof (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (u₁ u₂ : ℝ) (u : ℝ → ℝ) (hu : Measurable u) (hval : ∀ t, u t = u₁ ∨ u t = u₂) (T : ℝ) (hT : 0 < T)
    (p : ℝ → Vec n) (hp : IsPeriodicSolution (fun t => destGen (q (u t))) T p) (i j : Fin n) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, edgeCurrent (destGen (q (u t))) (p t) i j = 0 := by
  have hn : 1 ≤ n := one_le_of_fin i
  have hpos := fun u j => family_pos hq u j
  refine mul_eq_zero_of_right _ ?_
  -- measurability and bounds for functions of the two-valued control
  have hmeas : ∀ f : ℝ → ℝ, Measurable fun t => f (u t) := by
    intro f
    have h1 : (fun t => f (u t)) = fun t => if u t = u₁ then f u₁ else f u₂ := by
      ext t
      split_ifs with h
      · rw [h]
      · rw [(hval t).resolve_left h]
    rw [h1]
    exact Measurable.ite (hu (measurableSet_singleton u₁)) measurable_const measurable_const
  have hbd : ∀ f : ℝ → ℝ, ∀ t, |f (u t)| ≤ |f u₁| + |f u₂| := by
    intro f t
    rcases hval t with h | h <;> rw [h] <;> linarith [abs_nonneg (f u₁), abs_nonneg (f u₂)]
  set Z : ℝ → ℝ := fun v => ∑ r, q v r with hZ
  have hZpos : ∀ v, 0 < Z v := fun v => sum_pos_of_pos hn (hpos v)
  have hcont : ∀ k, ContinuousOn (fun t => p t k) (Icc 0 T) := fun k =>
    (continuous_apply k).comp_continuousOn hp.continuous
  have hcont' : ∀ k, ContinuousOn (fun t => p t k) (uIcc 0 T) := fun k => by
    rw [uIcc_of_le hT.le]; exact hcont k
  have hint : ∀ k, IntervalIntegrable (fun s => q (u s) k - Z (u s) * p s k) volume 0 T := fun k =>
    (intervalIntegrable_of_bounded (hmeas fun v => q v k) (hbd fun v => q v k) 0 T).sub
      ((intervalIntegrable_of_bounded (hmeas Z) (hbd Z) 0 T).mul_continuousOn (hcont' k))
  -- the equation for one coordinate
  have hvec : ∀ s ∈ Icc 0 T, destGen (q (u s)) *ᵥ p s = fun k => q (u s) k - Z (u s) * p s k := by
    intro s hs
    rw [destGen_mulVec, (hp.prob s hs).2, one_smul]; rfl
  have hintv : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => destGen (q (u s)) *ᵥ p s) volume 0 t := by
    intro t ht
    have h1 : IntervalIntegrable (fun s => fun k => q (u s) k - Z (u s) * p s k) volume 0 t := by
      rw [intervalIntegrable_iff]
      refine Integrable.of_eval fun k => ?_
      exact intervalIntegrable_iff.1 ((hint k).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2))
    refine h1.congr fun s hs => ?_
    rw [uIoc_of_le ht.1] at hs
    exact (hvec s ⟨hs.1.le, hs.2.trans ht.2⟩).symm
  have heq : ∀ k, ∀ t ∈ Icc 0 T, p t k = p 0 k + ∫ s in (0 : ℝ)..t, (q (u s) k - Z (u s) * p s k) := by
    intro k t ht
    have h1 := congrFun (hp.equation t ht) k
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).intervalIntegral_comp_comm
      (hintv t ht)
    rw [h1, Pi.add_apply]
    congr 1
    refine Eq.trans h2.symm (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le ht.1] at hs
    exact congrFun (hvec s ⟨hs.1, hs.2.trans ht.2⟩) k
  have hzero : ∀ k, ∫ s in (0 : ℝ)..T, (q (u s) k - Z (u s) * p s k) = 0 := by
    intro k
    have h1 := heq k T ⟨hT.le, le_rfl⟩
    rw [hp.periodic] at h1; linarith
  set A := equilibrium (q u₁) with hA
  set B := equilibrium (q u₂) with hB
  have hA' : ∀ k, q u₁ k = Z u₁ * A k := fun k => by
    rw [hA, equilibrium]; have := (hZpos u₁).ne'; simp only [hZ] at *; field_simp
  have hB' : ∀ k, q u₂ k = Z u₂ * B k := fun k => by
    rw [hB, equilibrium]; have := (hZpos u₂).ne'; simp only [hZ] at *; field_simp
  -- the orbit lies on the line through `A` and `B`
  have hline : ∀ k l, ∀ t ∈ Icc 0 T, (B k - A k) * (p t l - A l) - (B l - A l) * (p t k - A k) = 0 := by
    intro k l
    refine periodic_decay_eq_zero (z := fun t => Z (u t)) hT ?_ (hmeas Z) (hbd Z)
      (lt_min (hZpos u₁) (hZpos u₂)) (fun t => ?_) (fun t ht => ?_) (by rw [hp.periodic])
    · exact (continuousOn_const.mul ((hcont l).sub continuousOn_const)).sub
        (continuousOn_const.mul ((hcont k).sub continuousOn_const))
    · rcases hval t with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    · have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2
      have h1 : ∀ s, -(Z (u s) * ((B k - A k) * (p s l - A l) - (B l - A l) * (p s k - A k))) =
          (B k - A k) * (q (u s) l - Z (u s) * p s l) - (B l - A l) * (q (u s) k - Z (u s) * p s k) := by
        intro s
        rcases hval s with h | h <;> rw [h]
        · rw [hA' l, hA' k]; ring
        · rw [hB' l, hB' k]; ring
      simp only [h1]
      rw [intervalIntegral.integral_sub (((hint l).mono_set hsub).const_mul _)
        (((hint k).mono_set hsub).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, heq l t ht, heq k t ht]
      ring
  have hcur : ∀ t, edgeCurrent (destGen (q (u t))) (p t) i j = p t i * q (u t) j - p t j * q (u t) i :=
    fun t => by rw [edgeCurrent_destGen]; rfl
  simp only [hcur]
  by_cases hAB : ∃ k, B k - A k ≠ 0
  · obtain ⟨k, hk⟩ := hAB
    have h1 : ∀ t ∈ uIcc 0 T, p t i * q (u t) j - p t j * q (u t) i =
        ((A i * B j - A j * B i) / (B k - A k)) * (q (u t) k - Z (u t) * p t k) := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      have hi := hline k i t ht
      have hj := hline k j t ht
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      rcases hval t with h | h <;> rw [h]
      · rw [hA' i, hA' j, hA' k]
        linear_combination (Z u₁ * A j) * hi - (Z u₁ * A i) * hj
      · rw [hB' i, hB' j, hB' k]
        linear_combination (Z u₂ * B j) * hi - (Z u₂ * B i) * hj
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul, hzero, mul_zero]
  · push Not at hAB
    have hBA : ∀ k, B k = A k := fun k => by linarith [hAB k]
    have hst : ∀ k, ∀ t ∈ Icc 0 T, p t k - A k = 0 := by
      intro k
      refine periodic_decay_eq_zero (z := fun t => Z (u t)) hT ((hcont k).sub continuousOn_const)
        (hmeas Z) (hbd Z) (lt_min (hZpos u₁) (hZpos u₂)) (fun t => ?_) (fun t ht => ?_)
        (by rw [hp.periodic])
      · rcases hval t with h | h <;> rw [h]
        · exact min_le_left _ _
        · exact min_le_right _ _
      · have h1 : ∀ s, -(Z (u s) * (p s k - A k)) = q (u s) k - Z (u s) * p s k := by
          intro s
          rcases hval s with h | h <;> rw [h]
          · rw [hA' k]; ring
          · rw [hB' k, hBA k]; ring
        simp only [h1]
        rw [heq k t ht]; ring
    have h1 : ∀ t ∈ uIcc 0 T, p t i * q (u t) j - p t j * q (u t) i = 0 := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      have hi := hst i t ht
      have hj := hst j t ht
      rcases hval t with h | h <;> rw [h]
      · rw [hA' i, hA' j]; linear_combination (Z u₁ * A j) * hi - (Z u₁ * A i) * hj
      · rw [hB' i, hB' j, hBA i, hBA j]; linear_combination (Z u₂ * A j) * hi - (Z u₂ * A i) * hj
    rw [intervalIntegral.integral_congr h1]; simp

end NoPumping
