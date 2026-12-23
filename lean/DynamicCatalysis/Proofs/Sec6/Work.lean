-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Hausdorff
public import DynamicCatalysis.Proofs.Sec5.CycleChain
public import DynamicCatalysis.Proofs.Sec6.Frontier

/-! # Section 6.2: work, the second law and the work–turnover frontier -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U : Type*}

/-! ## Summation by parts -/

/-- The integral of `G · Q p` over a hold is `G` times the change of the state. -/
lemma integral_energy (A : Matrix (Fin n) (Fin n) ℝ) (g p : Vec n) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, g ⬝ᵥ (A *ᵥ flow A s p) = g ⬝ᵥ (flow A t p - p) := by
  have hd : ∀ s, HasDerivAt (fun s => g ⬝ᵥ flow A s p) (g ⬝ᵥ (A *ᵥ flow A s p)) s := by
    intro s
    simp only [dotProduct]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 (hasDerivAt_flow A p s) i).const_mul (g i)
  have hc : Continuous fun s => g ⬝ᵥ (A *ᵥ flow A s p) :=
    continuous_const.dotProduct (continuous_const.matrix_mulVec (continuous_flow A p))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _), flow_zero,
    dotProduct_sub]

/-- The sum of `G · Δp` over the holds. -/
noncomputable def energySum (Q : U → Matrix (Fin n) (Fin n) ℝ) (G : U → Vec n) : Word U → Vec n → ℝ
  | [], _ => 0
  | a :: w, p => G a.1 ⬝ᵥ (flow (Q a.1) a.2 p - p) + energySum Q G w (flow (Q a.1) a.2 p)

lemma jumpSum_eq (Q : U → Matrix (Fin n) (Fin n) ℝ) (G : U → Vec n) (w : Word U) (hw : w ≠ []) (u : U)
    (p : Vec n) : jumpSum Q G u w p =
      G (w.getLast hw).1 ⬝ᵥ finalState Q w p - G u ⬝ᵥ p - energySum Q G w p := by
  induction w generalizing u p with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    have h1 : p ⬝ᵥ (G a.1 - G u) = G a.1 ⬝ᵥ p - G u ⬝ᵥ p := by rw [dotProduct_comm, sub_dotProduct]
    rw [jumpSum, energySum, finalState, h1, dotProduct_sub]
    by_cases h : w = []
    · subst h
      rw [jumpSum, energySum, finalState, List.getLast_singleton]; ring
    · rw [ih h, List.getLast_cons h]; ring

/-! ## The cycle -/

lemma velocity_eq (b : ℝ) (r : Rates) (p : Vec 3) :
    (cycleGen b r *ᵥ p) 0 = (r.e * p 2 - b * p 0) - (p 0 - r.d * p 1) ∧
      (cycleGen b r *ᵥ p) 1 = (p 0 - r.d * p 1) - (r.f * p 1 - r.g * p 2) ∧
      (cycleGen b r *ᵥ p) 2 = (r.f * p 1 - r.g * p 2) - (r.e * p 2 - b * p 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cycleGen, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma log_term_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 ≤ (s - t) * (Real.log s - Real.log t) := by
  rcases le_total s t with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Real.log_le_log hs h])
  · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log ht h])

/-- The entropy production: work, turnover and the change of `∑ pᵢ ln pᵢ`. -/
lemma entropy_production {b : ℝ} (hb : 0 < b) {r : Rates} (hr : ∀ i, 0 < r i) (hcyc : r.f * r.e = r.d * r.g)
    {p : Vec 3} (hp : ∀ i, 0 < p i) :
    ∑ i, (cycleGen b r *ᵥ p) i * Real.log (p i) ≤
      (workOutput b r p).2 - (workOutput b r p).1 * Real.log b := by
  have hd : 0 < r.d := hr 0
  have he : 0 < r.e := hr 1
  have hf : 0 < r.f := hr 2
  have hg : 0 < r.g := hr 3
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have hlog : Real.log r.f + Real.log r.e = Real.log r.d + Real.log r.g := by
    rw [← Real.log_mul hf.ne' he.ne', ← Real.log_mul hd.ne' hg.ne', hcyc]
  have e1 := log_term_nonneg h0 (mul_pos hd h1)
  have e2 := log_term_nonneg (mul_pos hf h1) (mul_pos hg h2)
  have e3 := log_term_nonneg (mul_pos he h2) (mul_pos hb h0)
  rw [Real.log_mul hd.ne' h1.ne'] at e1
  rw [Real.log_mul hf.ne' h1.ne', Real.log_mul hg.ne' h2.ne'] at e2
  rw [Real.log_mul he.ne' h2.ne', Real.log_mul hb.ne' h0.ne'] at e3
  obtain ⟨v0, v1, v2⟩ := velocity_eq b r p
  have hW : (workOutput b r p).2 = -(Real.log r.d * (cycleGen b r *ᵥ p) 1 + Real.log r.e * (cycleGen b r *ᵥ p) 2) := by
    simp [workOutput, freeEnergy, dotProduct, Fin.sum_univ_three]
  have hJ : (workOutput b r p).1 = r.e * p 2 - b * p 0 := rfl
  rw [hW, hJ, Fin.sum_univ_three, v0, v1, v2, show Real.log r.f = Real.log r.d + Real.log r.g - Real.log r.e by linarith] at *
  nlinarith [e1, e2, e3]

lemma flow_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {p : Vec n} (hp : ∀ i, 0 < p i) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin n) : 0 < flow A t p j := by
  have hR : ∀ i, -A i i ≤ ∑ i, |A i i| := fun i => (neg_le_abs _).trans
    (Finset.single_le_sum (f := fun i => |A i i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hp j)) (flow_lower hA hR (fun i => (hp i).le) ht j)

/-- One hold: the entropy `∑ pᵢ ln pᵢ` grows by at most the integral of `W - J ln b`. -/
lemma hold_entropy {b : ℝ} (hb : 0 < b) {r : Rates} (hr : ∀ i, 0 < r i) (hcyc : r.f * r.e = r.d * r.g)
    {p : Vec 3} (hp : ∀ i, 0 < p i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, flow (cycleGen b r) t p i * Real.log (flow (cycleGen b r) t p i) - ∑ i, p i * Real.log (p i) ≤
      ∫ s in (0 : ℝ)..t, ((workOutput b r (flow (cycleGen b r) s p)).2 -
        (workOutput b r (flow (cycleGen b r) s p)).1 * Real.log b) := by
  set A := cycleGen b r with hA
  have hgen : IsGenerator A := isGenerator_cycle hb.le fun i => (hr i).le
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < flow A s p i := fun s hs i => flow_pos hgen hp hs i
  have hc : Continuous fun s => (workOutput b r (flow A s p)).2 - (workOutput b r (flow A s p)).1 * Real.log b := by
    have h := continuous_comp_flow A (workOutput b r) p
    exact (continuous_snd.comp h).sub ((continuous_fst.comp h).mul continuous_const)
  have hS : ∀ s, 0 ≤ s → HasDerivAt (fun s => ∑ i, flow A s p i * Real.log (flow A s p i))
      (∑ i, (A *ᵥ flow A s p) i * Real.log (flow A s p i)) s := by
    intro s hs
    have h1 : ∀ i, HasDerivAt (fun s => flow A s p i * Real.log (flow A s p i))
        ((Real.log (flow A s p i) + 1) * (A *ᵥ flow A s p) i) s := fun i => by
      have h2 := hasDerivAt_pi.1 (hasDerivAt_flow A p s) i
      refine (h2.mul (h2.log (hpos s hs i).ne')).congr_deriv ?_
      have h3 := (hpos s hs i).ne'
      field_simp
    refine (HasDerivAt.fun_sum fun i _ => h1 i).congr_deriv ?_
    have h2 := hgen.sum_mulVec (flow A s p)
    simp only [add_mul, one_mul, Finset.sum_add_distrib, h2, add_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hI : ∀ s, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, ((workOutput b r (flow A s p)).2 -
      (workOutput b r (flow A s p)).1 * Real.log b)) ((workOutput b r (flow A s p)).2 -
        (workOutput b r (flow A s p)).1 * Real.log b) s := fun s => (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hmono : MonotoneOn (fun t => (∫ s in (0 : ℝ)..t, ((workOutput b r (flow A s p)).2 -
      (workOutput b r (flow A s p)).1 * Real.log b)) - ∑ i, flow A t p i * Real.log (flow A t p i)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => ((hI s).sub (hS s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hI s).sub (hS s (interior_subset hs))).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have h1 : HasDerivAt (fun t => (∫ s in (0 : ℝ)..t, ((workOutput b r (flow A s p)).2 -
        (workOutput b r (flow A s p)).1 * Real.log b)) - ∑ i, flow A t p i * Real.log (flow A t p i)) _ s :=
      (hI s).sub (hS s (interior_subset hs))
    rw [h1.deriv]
    exact sub_nonneg.2 (entropy_production hb hr hcyc (hpos s (interior_subset hs)))
  have h3 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [intervalIntegral.integral_same, flow_zero] at h3
  linarith

section Setting

variable {b : ℝ} {r : U → Rates}

/-- A word: the same inequality. -/
lemma word_entropy (hb : 0 < b) (hpos : ∀ u i, 0 < r u i) (hcycle : ∀ u, (r u).f * (r u).e = (r u).d * (r u).g)
    (w : Word U) {p : Vec 3} (hp : ∀ i, 0 < p i) :
    ∑ i, finalState (fun u => cycleGen b (r u)) w p i *
        Real.log (finalState (fun u => cycleGen b (r u)) w p i) - ∑ i, p i * Real.log (p i) ≤
      (totalOutput (fun u => cycleGen b (r u)) (fun u => workOutput b (r u)) w p).2 -
        (totalOutput (fun u => cycleGen b (r u)) (fun u => workOutput b (r u)) w p).1 * Real.log b := by
  induction w generalizing p with
  | nil => simp [finalState, totalOutput]
  | cons a w ih =>
    have ha : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    have h1 := hold_entropy hb (hpos a.1) (hcycle a.1) hp ha
    have h2 := ih (p := flow (cycleGen b (r a.1)) a.2 p) fun i =>
      flow_pos (isGenerator_cycle hb.le fun i => (hpos a.1 i).le) hp ha i
    have hc := continuous_comp_flow (cycleGen b (r a.1)) (workOutput b (r a.1)) p
    have hint := hc.intervalIntegrable (μ := volume) 0 (a.2 : ℝ)
    have hf : (∫ s in (0 : ℝ)..a.2, workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).1 =
        ∫ s in (0 : ℝ)..a.2, (workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint).symm
    have hs : (∫ s in (0 : ℝ)..a.2, workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).2 =
        ∫ s in (0 : ℝ)..a.2, (workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint).symm
    have i1 : IntervalIntegrable (fun s => (workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).2)
        volume 0 a.2 := (continuous_snd.comp hc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => (workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).1 *
        Real.log b) volume 0 a.2 := ((continuous_fst.comp hc).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const] at h1
    simp only [finalState, totalOutput, Prod.fst_add, Prod.snd_add, hf, hs]
    linarith

/-- The work of a word is minus the sum of `G · Δp`. -/
lemma totalOutput_work (w : Word U) (p : Vec 3) :
    (totalOutput (fun u => cycleGen b (r u)) (fun u => workOutput b (r u)) w p).2 =
      -energySum (fun u => cycleGen b (r u)) (fun u => freeEnergy (r u)) w p := by
  induction w generalizing p with
  | nil => simp [totalOutput, energySum]
  | cons a w ih =>
    have hc := continuous_comp_flow (cycleGen b (r a.1)) (workOutput b (r a.1)) p
    have hs : (∫ s in (0 : ℝ)..a.2, workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).2 =
        ∫ s in (0 : ℝ)..a.2, (workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
    have h1 : ∫ s in (0 : ℝ)..a.2, (workOutput b (r a.1) (flow (cycleGen b (r a.1)) s p)).2 =
        -(freeEnergy (r a.1) ⬝ᵥ (flow (cycleGen b (r a.1)) a.2 p - p)) := by
      rw [← integral_energy, ← intervalIntegral.integral_neg]; rfl
    rw [totalOutput, energySum, Prod.snd_add, ih, hs, h1]; ring

variable [MetricSpace U] [CompactSpace U] [Nonempty U]

omit [MetricSpace U] [CompactSpace U] [Nonempty U] in
theorem work_identity_aux (hb : 0 < b) (hpos : ∀ u i, 0 < r u i)
    (hcycle : ∀ u, (r u).f * (r u).e = (r u).d * (r u).g) :
    (∀ (w : Word U) (hw : w ≠ []) (p : Vec 3), IsProb p → finalState (fun u => cycleGen b (r u)) w p = p →
      ((duration w)⁻¹ • totalOutput (fun u => cycleGen b (r u)) (fun u => workOutput b (r u)) w p).2 =
        (duration w)⁻¹ * jumpSum (fun u => cycleGen b (r u)) (fun u => freeEnergy (r u))
          (w.getLast hw).1 w p) ∧
    ∀ y ∈ region (fun u => cycleGen b (r u)) (fun u => workOutput b (r u)), 0 ≤ y.2 - y.1 * Real.log b := by
  have hgen : ∀ u, IsGenerator (cycleGen b (r u)) := fun u => isGenerator_cycle hb.le fun i => (hpos u i).le
  have hirr : ∀ u, IsIrreducible (cycleGen b (r u)) := fun u => isIrreducible_cycle (hpos u)
  refine ⟨fun w hw p _ hper => ?_, fun y hy => ?_⟩
  · rw [Prod.smul_snd, smul_eq_mul, totalOutput_work, jumpSum_eq _ _ w hw, hper, sub_self, zero_sub]
  · refine closure_minimal (t := {y : ℝ × ℝ | 0 ≤ y.2 - y.1 * Real.log b}) ?_
      (isClosed_le continuous_const (by fun_prop)) hy
    rintro _ ⟨w, p, hw, -, hp, hper, rfl⟩
    have hpp : ∀ i, 0 < p i := by
      intro i
      rw [← hper, finalState_eq]
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 by rw [hp.2]; exact one_ne_zero)
      simp only [mulVec, dotProduct]
      exact Finset.sum_pos' (fun l _ => mul_nonneg (propagator_pos hgen hirr hw i l).le (hp.1 l))
        ⟨j, Finset.mem_univ j, mul_pos (propagator_pos hgen hirr hw i j) (lt_of_le_of_ne (hp.1 j) (Ne.symm hj))⟩
    have h1 := word_entropy hb hpos hcycle w hpp
    rw [hper, sub_self] at h1
    change 0 ≤ (duration w)⁻¹ * _ - (duration w)⁻¹ * _ * Real.log b
    rw [mul_assoc, ← mul_sub]
    exact mul_nonneg (inv_nonneg.2 (duration_nonneg w)) h1

theorem work_identity_proof (b : ℝ) (hb : 0 < b) (r : U → Rates) (hr : Continuous r)
    (hpos : ∀ u i, 0 < r u i) (hcycle : ∀ u, (r u).f * (r u).e = (r u).d * (r u).g) :
    let Q := fun u => cycleGen b (r u)
    let C := fun u => workOutput b (r u)
    (∀ (w : Word U) (hw : w ≠ []) (p : Vec 3), IsProb p → finalState Q w p = p →
      ((duration w)⁻¹ • totalOutput Q C w p).2 =
        (duration w)⁻¹ * jumpSum Q (fun u => freeEnergy (r u)) (w.getLast hw).1 w p) ∧
    ∀ y ∈ region Q C, 0 ≤ y.2 - y.1 * Real.log b := work_identity_aux hb hpos hcycle

/-! ## The frontier -/

theorem work_frontier_proof (b : ℝ) (hb : 0 < b) (r : U → Rates) (hr : Continuous r)
    (hpos : ∀ u i, 0 < r u i) (w : ℝ) :
    let K := region (fun u => cycleGen b (r u)) (fun u => workOutput b (r u))
    IsCompact K ∧ Convex ℝ K ∧ ((∃ y ∈ K, y.2 ≤ w) →
      ∃ m, IsGreatest {J | ∃ W ≤ w, (J, W) ∈ K} m ∧
        IsGLB {v | ∃ lam s, 0 ≤ lam ∧ IsGreatest ((fun y => y.1 - lam * y.2) '' K) s ∧ v = lam * w + s} m) := by
  intro K
  have hgen : ∀ u, IsGenerator (cycleGen b (r u)) := fun u => isGenerator_cycle hb.le fun i => (hpos u i).le
  have hirr : ∀ u, IsIrreducible (cycleGen b (r u)) := fun u => isIrreducible_cycle (hpos u)
  have hri : ∀ i, Continuous fun u => r u i := fun i => (continuous_apply i).comp hr
  have hQc : Continuous fun u => cycleGen b (r u) := by
    refine continuous_matrix fun i j => ?_
    have h0 := hri 0
    have h1 := hri 1
    have h2 := hri 2
    have h3 := hri 3
    fin_cases i <;> fin_cases j <;> simp [cycleGen, Rates.d, Rates.e, Rates.f, Rates.g] <;> fun_prop
  have hCc : ∀ v, Continuous fun u => workOutput b (r u) v := by
    intro v
    have hG : Continuous fun u => freeEnergy (r u) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact (hri 0).log fun u => (hpos u 0).ne'
      · exact (hri 1).log fun u => (hpos u 1).ne'
    exact (((hri 1).mul continuous_const).sub continuous_const).prodMk
      (hG.dotProduct (hQc.matrix_mulVec continuous_const)).neg
  borelize U
  obtain ⟨M, R, hM₀, -, hM, -⟩ := exists_bounds (fun u => cycleGen b (r u)) (fun u => workOutput b (r u)) hQc hCc
  have h1 : IsCompact K := region_isCompact hgen _ hM₀ hM
  have h2 : Convex ℝ K := region_convex (by norm_num) hgen hirr _ hM₀ hM
  exact ⟨h1, h2, exists_frontier h1 h2⟩

end Setting

end NoPumping
