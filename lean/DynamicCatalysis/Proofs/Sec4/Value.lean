-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Contraction

/-! # Section 4.2: the value function of the words

For a scalar output `c` and a level `H` that no periodic word exceeds, `value p` is the supremum of
`output - H * duration` over all words that start in `p`. It is finite, convex and Lipschitz, and one hold
in front of a word gives the dynamic programming inequality. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {U : Type*}

/-! ## Cutting a word, with its output -/

lemma holdOutput_split (A : Matrix (Fin n) (Fin n) ℝ) (c : Vec n →ₗ[ℝ] ℝ) (p : Vec n) (t r : ℝ) :
    ∫ s in (0 : ℝ)..t + r, c (flow A s p) =
      (∫ s in (0 : ℝ)..t, c (flow A s p)) + ∫ s in (0 : ℝ)..r, c (flow A s (flow A t p)) := by
  have hc := continuous_comp_flow A c p
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t (t + r))]
  congr 1
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := r) (fun s => c (flow A s p)) t
  rw [zero_add, add_comm r t] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun s _ => by simp only [flow_add]

/-- A word can be cut at every time, and its output is the sum of the two outputs. -/
lemma exists_split_output (Q : U → Matrix (Fin n) (Fin n) ℝ) (c : U → Vec n →ₗ[ℝ] ℝ) (w : Word U) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ duration w) : ∃ w₁ w₂ : Word U, duration w₁ = t ∧
      duration w₂ = duration w - t ∧
      ∀ p, totalOutput Q c w p = totalOutput Q c w₁ p + totalOutput Q c w₂ (finalState Q w₁ p) := by
  induction w generalizing t with
  | nil =>
    rw [duration_nil] at h1
    have : t = 0 := le_antisymm h1 h0
    subst this
    exact ⟨[], [], rfl, by simp, fun p => by simp [totalOutput]⟩
  | cons a w ih =>
    rcases eq_or_lt_of_le h0 with h | h
    · subst h
      exact ⟨[], a :: w, rfl, by simp, fun p => by simp [totalOutput, finalState]⟩
    rcases le_or_gt (a.2 : ℝ) t with h2 | h2
    · rw [duration_cons] at h1
      obtain ⟨w₁, w₂, e1, e2, e3⟩ := ih (t := t - a.2) (by linarith) (by linarith)
      refine ⟨a :: w₁, w₂, by rw [duration_cons, e1]; ring, by rw [duration_cons, e2]; ring, fun p => ?_⟩
      simp only [totalOutput, finalState]
      rw [e3, add_assoc]
    · refine ⟨[(a.1, ⟨t, h⟩)], (a.1, ⟨a.2 - t, sub_pos.2 h2⟩) :: w, by simp, ?_, fun p => ?_⟩
      · rw [duration_cons, duration_cons]; simp only; ring
      · simp only [finalState, totalOutput, add_zero]
        have h3 := holdOutput_split (Q a.1) (c a.1) p t (a.2 - t)
        rw [add_sub_cancel] at h3
        rw [h3, ← flow_add, sub_add_cancel, add_assoc]

/-- The output of a vector of sum zero is bounded over all words: a geometric series. -/
lemma abs_output_le {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    {c : U → Vec n →ₗ[ℝ] ℝ} {m τ θ : ℝ} (hm₀ : 0 ≤ m) (hm : ∀ u v, ‖c u v‖ ≤ m * l1 v) (hτ : 0 < τ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v)
    (w : Word U) {v : Vec n} (hv : ∑ i, v i = 0) :
    |totalOutput Q c w v| ≤ m * τ / (1 - θ) * l1 v := by
  have h1θ : 0 < 1 - θ := by linarith
  have key : ∀ j : ℕ, ∀ w : Word U, duration w ≤ j * τ → ∀ v : Vec n, ∑ i, v i = 0 →
      |totalOutput Q c w v| ≤ m * τ / (1 - θ) * l1 v := by
    intro j
    induction j with
    | zero =>
      intro w hw v _
      have hnil : w = [] := by
        by_contra hne; have := duration_pos hne; simp at hw; linarith
      subst hnil
      simp only [totalOutput, abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg hm₀ hτ.le) h1θ.le) (l1_nonneg v)
    | succ j ih =>
      intro w hw v hv
      have hbase : ∀ w : Word U, duration w ≤ τ → |totalOutput Q c w v| ≤ m * τ * l1 v := fun w hw =>
        (norm_totalOutput_le hQ hm₀ hm w v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hm₀) (l1_nonneg v))
      have hgeo : m * τ * l1 v + m * τ / (1 - θ) * (θ * l1 v) = m * τ / (1 - θ) * l1 v := by
        field_simp; ring
      have hnn : 0 ≤ m * τ / (1 - θ) := div_nonneg (mul_nonneg hm₀ hτ.le) h1θ.le
      rcases le_or_gt (duration w) τ with h | h
      · refine (hbase w h).trans ?_
        rw [← hgeo]
        have := mul_nonneg hnn (mul_nonneg hθ₀ (l1_nonneg v))
        linarith
      · obtain ⟨w₁, w₂, e1, e2, e3⟩ := exists_split_output Q c w hτ.le h.le
        rw [e3, ← hgeo]
        refine (abs_add_le _ _).trans (add_le_add (hbase w₁ e1.le) ?_)
        have hs : ∑ i, finalState Q w₁ v i = 0 := by
          rw [finalState_eq, (isStoch_propagator hQ w₁).sum, hv]
        refine (ih w₂ (by rw [e2]; push_cast at hw; linarith) _ hs).trans ?_
        exact mul_le_mul_of_nonneg_left (hθ w₁ e1 v hv) hnn
  obtain ⟨j, hj⟩ := exists_nat_ge (duration w / τ)
  exact key j w ((div_le_iff₀ hτ).1 hj) v hv

/-! ## The value function -/

/-- What the value function needs: outputs of vectors of sum zero are bounded by `Λ`, and every word has
an initial probability vector for which the mean output is at most `H`. -/
structure IsLevel (Q : U → Matrix (Fin n) (Fin n) ℝ) (c : U → Vec n →ₗ[ℝ] ℝ) (Λ H : ℝ) : Prop where
  generator : ∀ u, IsGenerator (Q u)
  nonneg : 0 ≤ Λ
  bound : ∀ (w : Word U) (v : Vec n), ∑ i, v i = 0 → |totalOutput Q c w v| ≤ Λ * l1 v
  periodic : ∀ w : Word U, ∃ p, IsProb p ∧ totalOutput Q c w p ≤ H * duration w

/-- The output of a word above the level `H`. -/
def gain (Q : U → Matrix (Fin n) (Fin n) ℝ) (c : U → Vec n →ₗ[ℝ] ℝ) (H : ℝ) (p : Vec n) (w : Word U) : ℝ :=
  totalOutput Q c w p - H * duration w

/-- The supremum of the gains of all words from `p`. -/
def value (Q : U → Matrix (Fin n) (Fin n) ℝ) (c : U → Vec n →ₗ[ℝ] ℝ) (H : ℝ) (p : Vec n) : ℝ :=
  ⨆ w : Word U, gain Q c H p w

variable {Q : U → Matrix (Fin n) (Fin n) ℝ} {c : U → Vec n →ₗ[ℝ] ℝ} {Λ H : ℝ}

lemma IsLevel.gain_sub (h : IsLevel Q c Λ H) {p q : Vec n} (hp : IsProb p) (hq : IsProb q) (w : Word U) :
    gain Q c H p w ≤ gain Q c H q w + Λ * l1 (p - q) := by
  have h1 := h.bound w (p - q) (hp.sub_sum hq)
  rw [← totalOutput_sub] at h1
  have := (abs_le.1 h1).2
  unfold gain; linarith

lemma IsLevel.bddAbove (h : IsLevel Q c Λ H) {p : Vec n} (hp : IsProb p) :
    BddAbove (range (gain Q c H p)) := by
  refine ⟨Λ * 2, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨q, hq, hqw⟩ := h.periodic w
  have h1 := h.gain_sub hp hq w
  have h2 := mul_le_mul_of_nonneg_left (hp.l1_sub_le hq) h.nonneg
  have h3 : gain Q c H q w ≤ 0 := by unfold gain; linarith
  linarith

lemma IsLevel.gain_le (h : IsLevel Q c Λ H) {p : Vec n} (hp : IsProb p) (w : Word U) :
    gain Q c H p w ≤ value Q c H p := le_ciSup (h.bddAbove hp) w

lemma IsLevel.value_lipschitz (h : IsLevel Q c Λ H) {p q : Vec n} (hp : IsProb p) (hq : IsProb q) :
    value Q c H p ≤ value Q c H q + Λ * l1 (p - q) :=
  ciSup_le fun w => (h.gain_sub hp hq w).trans (by linarith [h.gain_le hq w])

lemma IsLevel.value_convex (h : IsLevel Q c Λ H) {p q : Vec n} (hp : IsProb p) (hq : IsProb q) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    value Q c H ((1 - t) • p + t • q) ≤ (1 - t) * value Q c H p + t * value Q c H q := by
  refine ciSup_le fun w => ?_
  have h1 : gain Q c H ((1 - t) • p + t • q) w = (1 - t) * gain Q c H p w + t * gain Q c H q w := by
    unfold gain
    simp only [totalOutput_eq, map_add, map_smul, smul_eq_mul]; ring
  rw [h1]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.gain_le hp w) (by linarith))
    (mul_le_mul_of_nonneg_left (h.gain_le hq w) ht₀)

/-- Dynamic programming: one hold, and then the best word. -/
lemma IsLevel.value_step (h : IsLevel Q c Λ H) {p : Vec n} (hp : IsProb p) (u : U) {t : ℝ} (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, c u (flow (Q u) s p)) - H * t + value Q c H (flow (Q u) t p) ≤ value Q c H p := by
  have h1 : value Q c H (flow (Q u) t p) ≤
      value Q c H p - ((∫ s in (0 : ℝ)..t, c u (flow (Q u) s p)) - H * t) := by
    refine ciSup_le fun w => ?_
    have h2 := h.gain_le hp ((u, ⟨t, ht⟩) :: w)
    have h3 : gain Q c H p ((u, ⟨t, ht⟩) :: w) =
        (∫ s in (0 : ℝ)..t, c u (flow (Q u) s p)) - H * t + gain Q c H (flow (Q u) t p) w := by
      unfold gain; rw [totalOutput, duration_cons]; ring
    rw [h3] at h2; linarith
  linarith

lemma IsLevel.continuousOn_value (h : IsLevel Q c Λ H) :
    ContinuousOn (value Q c H) {p | IsProb p} := by
  intro p hp
  have h1 : Tendsto (fun q : Vec n => Λ * l1 (q - p)) (𝓝[{p | IsProb p}] p) (𝓝 0) := by
    have hc : Continuous fun q : Vec n => Λ * l1 (q - p) :=
      continuous_const.mul (continuous_l1.comp (continuous_id.sub continuous_const))
    have := hc.tendsto p
    simp only [sub_self, l1_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun q => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h2 := h.value_lipschitz hq hp
  have h3 := h.value_lipschitz hp hq
  rw [← l1_neg, neg_sub] at h3
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

end

end NoPumping
