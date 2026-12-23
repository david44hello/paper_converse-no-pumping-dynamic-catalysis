-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Augmented

/-! # Truncated words, uniform error of long repetitions, continuity of periodic states -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## The first `t` units of time of a word -/

open Classical in
/-- The word cut off at time `t`. -/
noncomputable def cut : Word U → ℝ → Word U
  | [], _ => []
  | a :: w, t => if h : 0 < t then (if t ≤ a.2 then [(a.1, ⟨t, h⟩)] else a :: cut w (t - a.2)) else []

lemma cut_of_nonpos (w : Word U) {t : ℝ} (ht : t ≤ 0) : cut w t = [] := by
  cases w with
  | nil => rfl
  | cons a w => rw [cut, dite_eq_right (not_lt.2 ht)]

lemma duration_cut (w : Word U) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ duration w) : duration (cut w t) = t := by
  induction w generalizing t with
  | nil => rw [duration_nil] at h1; simp [cut]; linarith
  | cons a w ih =>
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, cut_of_nonpos _ le_rfl, duration_nil]
    · rw [cut, dite_eq_left h]
      split_ifs with h2
      · simp
      · rw [duration_cons] at h1 ⊢
        rw [ih (by linarith) (by linarith)]; ring

lemma cut_append_of_le (w v : Word U) {t : ℝ} (h : t ≤ duration w) : cut (w ++ v) t = cut w t := by
  induction w generalizing t with
  | nil => rw [duration_nil] at h; rw [cut_of_nonpos _ h, cut_of_nonpos _ h]
  | cons a w ih =>
    rw [List.cons_append, cut, cut]
    split_ifs with h1 h2
    · rfl
    · rw [duration_cons] at h; rw [ih (by linarith)]
    · rfl

lemma cut_append_of_lt (w v : Word U) {t : ℝ} (h : duration w < t) :
    cut (w ++ v) t = w ++ cut v (t - duration w) := by
  induction w generalizing t with
  | nil => simp
  | cons a w ih =>
    rw [duration_cons] at h
    have ha : (0 : ℝ) < a.2 := a.2.2
    have hw := duration_nonneg w
    rw [List.cons_append, cut, dite_eq_left (by linarith), ite_eq_right (by linarith), ih (by linarith), duration_cons,
      List.cons_append]
    congr 3; ring

lemma augWord_append (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (s : ℝ) (w v : Word U) :
    augWord Q C s (w ++ v) = augWord Q C s v * augWord Q C s w := by
  induction w with
  | nil => simp [augWord]
  | cons a w ih => rw [List.cons_append, augWord, ih, augWord, mul_assoc]

lemma continuous_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E) : Continuous fun s : ℝ => NormedSpace.exp (s • B) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) B t).continuousAt

/-- State and output of the truncated word depend continuously on the time. -/
lemma continuous_augWord_cut (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (w : Word U) :
    Continuous fun t => augWord Q C 1 (cut w t) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    have ha : (0 : ℝ) < a.2 := a.2.2
    have h : (fun t => augWord Q C 1 (cut (a :: w) t)) = fun t => augWord Q C 1 (cut w (t - a.2)) *
        NormedSpace.exp ((max 0 (min t a.2)) • aug (Q a.1) (C a.1)) := by
      ext1 t
      rw [cut]
      split_ifs with h1 h2
      · rw [cut_of_nonpos w (by linarith), min_eq_left h2, max_eq_right h1.le]
        simp [augWord]
      · rw [min_eq_right (by linarith), max_eq_right ha.le, augWord, one_mul]
      · rw [cut_of_nonpos w (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]
        simp [augWord]
    rw [h]
    exact (ih.comp (continuous_id.sub continuous_const)).mul
      ((continuous_exp_clm _).comp (by fun_prop))

/-! ## The output of long repetitions -/

/-- Error constant of a word: the output of any truncated repetition differs from time times mean output
by at most this number. -/
lemma cut_error {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) (C : U → Vec n →ₗ[ℝ] F) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) {w : Word U} (hw : w ≠ []) {p : Vec n} (hp : IsProb p)
    (hfix : finalState Q w p = p) : ∃ c, 0 ≤ c ∧ ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t ≤ m * duration w →
      ∀ q, IsProb q → ‖totalOutput Q C (cut (rep m w) t) q -
        t • ((duration w)⁻¹ • totalOutput Q C w p)‖ ≤ c := by
  obtain ⟨θ, h0, h1, hc⟩ := exists_contracts hQ hirr hw
  set D := duration w with hD
  have hD0 : 0 < D := duration_pos hw
  set a := D⁻¹ • totalOutput Q C w p with ha
  have ha' : ‖a‖ ≤ M := by
    rw [ha, norm_smul, norm_inv, Real.norm_of_nonneg hD0.le, inv_mul_le_iff₀ hD0]
    have := norm_totalOutput_le hQ hM₀ hM w p
    rw [hp.l1, mul_one] at this; linarith
  have hcutle : ∀ (v : Word U) (t : ℝ), 0 ≤ t → t ≤ duration v → ∀ q,
      ‖totalOutput Q C (cut v t) q‖ ≤ M * t * l1 q := fun v t h2 h3 q => by
    have := norm_totalOutput_le hQ hM₀ hM (cut v t) q
    rwa [duration_cut v h2 h3] at this
  -- the periodic trajectory
  have hper : ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t ≤ m * D → ‖totalOutput Q C (cut (rep m w) t) p - t • a‖ ≤ 2 * M * D := by
    intro m
    induction m with
    | zero => 
      intro t h2 h3
      have : t = 0 := by simp at h3; linarith
      subst this
      rw [cut_of_nonpos _ le_rfl]; simp [totalOutput]; positivity
    | succ m ih =>
      intro t h2 h3
      rw [rep_succ]
      rcases le_or_gt t D with h4 | h4
      · rw [cut_append_of_le _ _ h4]
        have h5 := hcutle w t h2 h4 p
        rw [hp.l1, mul_one] at h5
        have h6 : ‖t • a‖ ≤ t * M := by
          rw [norm_smul, Real.norm_of_nonneg h2]; exact mul_le_mul_of_nonneg_left ha' h2
        have h7 : M * t ≤ M * D := mul_le_mul_of_nonneg_left h4 hM₀
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [cut_append_of_lt _ _ h4, totalOutput_append, hfix]
        have h5 : totalOutput Q C w p = D • a := by
          rw [ha, smul_smul, mul_inv_cancel₀ hD0.ne', one_smul]
        have h6 : totalOutput Q C w p + totalOutput Q C (cut (rep m w) (t - duration w)) p - t • a =
            totalOutput Q C (cut (rep m w) (t - D)) p - (t - D) • a := by
          rw [h5, sub_smul]; abel
        rw [h6]
        refine ih (t - D) (by linarith) ?_
        push_cast at h3; linarith
  -- the difference of two initial states
  have hdiff : ∀ (m : ℕ) (t : ℝ), 0 ≤ t → t ≤ m * D → ∀ v : Vec n, ∑ i, v i = 0 →
      ‖totalOutput Q C (cut (rep m w) t) v‖ ≤ M * D * l1 v / (1 - θ) := by
    intro m
    have hθ : 0 < 1 - θ := by linarith
    induction m with
    | zero =>
      intro t h2 h3 v _
      have : t = 0 := by simp at h3; linarith
      subst this
      rw [cut_of_nonpos _ le_rfl]
      simp only [totalOutput, norm_zero]
      have := l1_nonneg v; positivity
    | succ m ih =>
      intro t h2 h3 v hv
      rw [rep_succ, le_div_iff₀ hθ]
      have hv0 := l1_nonneg v
      rcases le_or_gt t D with h4 | h4
      · rw [cut_append_of_le _ _ h4]
        have h5 := hcutle w t h2 h4 v
        have h6 : M * t * l1 v ≤ M * D * l1 v := by gcongr
        nlinarith [norm_nonneg (totalOutput Q C (cut w t) v), mul_nonneg (mul_nonneg hM₀ hD0.le) hv0]
      · rw [cut_append_of_lt _ _ h4, totalOutput_append]
        have h5 := norm_totalOutput_le hQ hM₀ hM w v
        have h6 := ih (t - D) (by linarith) (by push_cast at h3; linarith) (finalState Q w v)
          (by rw [finalState_eq, (isStoch_propagator hQ w).sum, hv])
        have h7 : l1 (finalState Q w v) ≤ θ * l1 v := by rw [finalState_eq]; exact hc v hv
        rw [le_div_iff₀ hθ] at h6
        have h8 : M * D * l1 (finalState Q w v) ≤ M * D * (θ * l1 v) := by gcongr
        have h9 := norm_add_le (totalOutput Q C w v)
          (totalOutput Q C (cut (rep m w) (t - duration w)) (finalState Q w v))
        nlinarith
  refine ⟨2 * M * D + M * D * 2 / (1 - θ), by have : 0 < 1 - θ := by linarith
                                              positivity, fun m t h2 h3 q hq => ?_⟩
  have h4 : totalOutput Q C (cut (rep m w) t) q - t • a =
      (totalOutput Q C (cut (rep m w) t) p - t • a) + totalOutput Q C (cut (rep m w) t) (q - p) := by
    rw [← totalOutput_sub]; abel
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add (hper m t h2 h3) ((hdiff m t h2 h3 _ (hq.sub_sum hp)).trans ?_))
  have : 0 < 1 - θ := by linarith
  have := hq.l1_sub_le hp
  gcongr

/-! ## The periodic state as a continuous function of the propagator -/

/-- The matrix `1 - M + e 1ᵀ`. -/
def closing (M : Matrix (Fin n) (Fin n) ℝ) (e : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - M + Matrix.of fun i _ => e i

lemma closing_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (e v : Vec n) :
    closing M e *ᵥ v = v - M *ᵥ v + (∑ i, v i) • e := by
  rw [closing, add_mulVec, sub_mulVec, one_mulVec]
  congr 1
  ext i
  change ∑ j, e i * v j = (∑ i, v i) * e i
  rw [← Finset.mul_sum, mul_comm]

/-- Cramer's formula for the fixed probability. -/
noncomputable def fixedState (M : Matrix (Fin n) (Fin n) ℝ) (e : Vec n) : Vec n :=
  (closing M e).det⁻¹ • ((closing M e).adjugate *ᵥ e)

lemma closing_det_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {θ : ℝ} (hθ : θ < 1)
    (hc : Contracts M θ) {e : Vec n} (he : IsProb e) : (closing M e).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [closing_mulVec] at hv
  have hsum : ∑ i, v i = 0 := by
    have := congrArg (fun x : Vec n => ∑ i, x i) hv
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, hM.sum, ← Finset.mul_sum, he.2] using this
  rw [hsum, zero_smul, add_zero, sub_eq_zero] at hv
  exact hv0 (hc.unique hθ (by simpa using hsum) hv.symm (mulVec_zero _))

lemma fixedState_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {θ : ℝ} (hθ : θ < 1)
    (hc : Contracts M θ) {e p : Vec n} (he : IsProb e) (hp : IsProb p) (hfix : M *ᵥ p = p) :
    fixedState M e = p := by
  have h2 : closing M e *ᵥ p = e := by rw [closing_mulVec, hfix, hp.2, sub_self, one_smul, zero_add]
  have h1 : (closing M e).adjugate *ᵥ e = (closing M e).det • p := by
    have h3 : (closing M e).adjugate *ᵥ e = (closing M e).adjugate *ᵥ (closing M e *ᵥ p) := by rw [h2]
    rw [h3, mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec]
  rw [fixedState, h1, smul_smul, inv_mul_cancel₀ (closing_det_ne_zero hM hθ hc he), one_smul]

lemma continuousAt_fixedState {X : Type*} [TopologicalSpace X] {M : X → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) {e : Vec n} {x : X} (h : (closing (M x) e).det ≠ 0) :
    ContinuousAt (fun x => fixedState (M x) e) x := by
  have h1 : Continuous fun x => closing (M x) e := (continuous_const.sub hM).add continuous_const
  exact (h1.matrix_det.continuousAt.inv₀ h).smul
    ((h1.matrix_adjugate.matrix_mulVec continuous_const).continuousAt)

end NoPumping
