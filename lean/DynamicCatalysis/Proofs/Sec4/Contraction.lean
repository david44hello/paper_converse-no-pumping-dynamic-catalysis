-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Words

/-! # Section 4.2: the uniform contraction of all words of a given duration -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U : Type*}

/-! ## One hold -/

lemma IsGenerator.diag_le_mulVec {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {q : Vec n}
    (hq : ∀ i, 0 ≤ q i) (j : Fin n) : A j j * q j ≤ (A *ᵥ q) j := by
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : 0 ≤ ∑ i ∈ Finset.univ.erase j, A j i * q i := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hA.rate_nonneg i j (Finset.ne_of_mem_erase hi)) (hq i)
  linarith

lemma hasDerivAt_exp_mul (R s : ℝ) : HasDerivAt (fun s => Real.exp (R * s)) (Real.exp (R * s) * R) s := by
  have h : HasDerivAt (fun s : ℝ => R * s) R s := by simpa using (hasDerivAt_id s).const_mul R
  exact h.exp

/-- Every state keeps at least the part `e^{-Rt}` of its mass. -/
lemma flow_lower {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {R : ℝ} (hR : ∀ i, -A i i ≤ R)
    {p : Vec n} (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 ≤ t) (j : Fin n) :
    Real.exp (-(R * t)) * p j ≤ flow A t p j := by
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 ≤ flow A s p i := fun s hs i => (hA.isStoch hs).nonneg hp i
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (R * s) * flow A s p j)
      (Real.exp (R * s) * R * flow A s p j + Real.exp (R * s) * (A *ᵥ flow A s p) j) s := fun s =>
    (hasDerivAt_exp_mul R s).mul (hasDerivAt_pi.1 (hasDerivAt_flow A p s) j)
  have hmono : MonotoneOn (fun s => Real.exp (R * s) * flow A s p j) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have h1 := hA.diag_le_mulVec (hpos s (le_of_lt hs)) j
    have h2 : -(R * flow A s p j) ≤ A j j * flow A s p j := by
      nlinarith [hpos s (le_of_lt hs) j, hR j]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) (Real.exp_pos (R * s)).le]
  have h3 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul, flow_zero] at h3
  calc Real.exp (-(R * t)) * p j ≤ Real.exp (-(R * t)) * (Real.exp (R * t) * flow A t p j) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = flow A t p j := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A set whose states carry at least the mass `α` gives mass to its complement. -/
lemma flow_gain {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {R η α : ℝ} (hR : ∀ i, -A i i ≤ R)
    {S : Finset (Fin n)} (hS : η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, A j i) (hα : 0 ≤ α) {p : Vec n} (hp : ∀ i, 0 ≤ p i)
    (hpS : ∀ i ∈ S, α ≤ p i) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(R * t)) * (∑ j ∈ Sᶜ, p j + α * η * t) ≤ ∑ j ∈ Sᶜ, flow A t p j := by
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 ≤ flow A s p i := fun s hs i => (hA.isStoch hs).nonneg hp i
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (R * s) * ∑ j ∈ Sᶜ, flow A s p j - α * η * s)
      (Real.exp (R * s) * R * ∑ j ∈ Sᶜ, flow A s p j + Real.exp (R * s) * ∑ j ∈ Sᶜ, (A *ᵥ flow A s p) j -
        α * η) s := by
    intro s
    have h1 : HasDerivAt (fun s => ∑ j ∈ Sᶜ, flow A s p j) (∑ j ∈ Sᶜ, (A *ᵥ flow A s p) j) s :=
      HasDerivAt.fun_sum fun j _ => hasDerivAt_pi.1 (hasDerivAt_flow A p s) j
    have h2 : HasDerivAt (fun s : ℝ => α * η * s) (α * η) s := by
      simpa using (hasDerivAt_id s).const_mul (α * η)
    exact ((hasDerivAt_exp_mul R s).mul h1).sub h2
  have hmono : MonotoneOn (fun s => Real.exp (R * s) * ∑ j ∈ Sᶜ, flow A s p j - α * η * s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [(hd s).deriv]
    set q := flow A s p with hq
    have hq0 : ∀ i, 0 ≤ q i := hpos s hs0
    have h1 : ∑ j ∈ Sᶜ, (A *ᵥ q) j = ∑ i ∈ S, q i * ∑ j ∈ Sᶜ, A j i + ∑ i ∈ Sᶜ, q i * ∑ j ∈ Sᶜ, A j i := by
      rw [Finset.sum_add_sum_compl S fun i => q i * ∑ j ∈ Sᶜ, A j i]
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h2 : Real.exp (-(R * s)) * α * η ≤ ∑ i ∈ S, q i * ∑ j ∈ Sᶜ, A j i := by
      calc Real.exp (-(R * s)) * α * η ≤ Real.exp (-(R * s)) * α * ∑ i ∈ S, ∑ j ∈ Sᶜ, A j i :=
            mul_le_mul_of_nonneg_left hS (mul_nonneg (Real.exp_pos _).le hα)
        _ = ∑ i ∈ S, Real.exp (-(R * s)) * α * ∑ j ∈ Sᶜ, A j i := by rw [Finset.mul_sum]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ ?_
            · exact (mul_le_mul_of_nonneg_left (hpS i hi) (Real.exp_pos _).le).trans
                (flow_lower hA hR hp hs0 i)
            · exact Finset.sum_nonneg fun j hj => hA.rate_nonneg i j fun h => by
                rw [← h] at hj; exact Finset.mem_compl.1 hj hi
    have h3 : -(R * ∑ i ∈ Sᶜ, q i) ≤ ∑ i ∈ Sᶜ, q i * ∑ j ∈ Sᶜ, A j i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have h4 : A i i ≤ ∑ j ∈ Sᶜ, A j i := by
        rw [← Finset.add_sum_erase _ _ hi]
        have : 0 ≤ ∑ j ∈ Sᶜ.erase i, A j i := Finset.sum_nonneg fun j hj =>
          hA.rate_nonneg i j (Finset.ne_of_mem_erase hj).symm
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (hq0 i), hR i, hq0 i]
    have h5 : Real.exp (R * s) * (Real.exp (-(R * s)) * α * η) = α * η := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (Real.exp_pos (R * s)).le
    rw [mul_add, h5, ← h1] at h6
    linarith
  have h7 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul, flow_zero, sub_zero] at h7
  calc Real.exp (-(R * t)) * (∑ j ∈ Sᶜ, p j + α * η * t)
      ≤ Real.exp (-(R * t)) * (Real.exp (R * t) * ∑ j ∈ Sᶜ, flow A t p j) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ## Words -/

section Word

variable {Q : U → Matrix (Fin n) (Fin n) ℝ} {R η : ℝ}

lemma word_lower (hQ : ∀ u, IsGenerator (Q u)) (hR : ∀ u i, -Q u i i ≤ R) (w : Word U) {p : Vec n}
    (hp : ∀ i, 0 ≤ p i) (j : Fin n) : Real.exp (-(R * duration w)) * p j ≤ finalState Q w p j := by
  induction w generalizing p with
  | nil => simp [finalState]
  | cons a w ih =>
    have ht : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    have h1 := ih (p := flow (Q a.1) a.2 p) fun i => ((hQ a.1).isStoch ht).nonneg hp i
    refine le_trans ?_ h1
    have h2 := mul_le_mul_of_nonneg_left (flow_lower (hQ a.1) (hR a.1) hp ht j)
      (Real.exp_pos (-(R * duration w))).le
    refine le_trans (le_of_eq ?_) h2
    rw [← mul_assoc, ← Real.exp_add, duration_cons]; congr 2; ring

lemma word_gain (hQ : ∀ u, IsGenerator (Q u)) (hR : ∀ u i, -Q u i i ≤ R) {S : Finset (Fin n)}
    (hS : ∀ u, η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i) (w : Word U) {α : ℝ} (hα : 0 ≤ α)
    {p : Vec n} (hp : ∀ i, 0 ≤ p i) (hpS : ∀ i ∈ S, α ≤ p i) :
    Real.exp (-(R * duration w)) * (∑ j ∈ Sᶜ, p j + α * η * duration w) ≤
      ∑ j ∈ Sᶜ, finalState Q w p j := by
  induction w generalizing p α with
  | nil => simp [finalState]
  | cons a w ih =>
    have ht : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    have h1 := ih (α := Real.exp (-(R * a.2)) * α) (mul_nonneg (Real.exp_pos _).le hα)
      (p := flow (Q a.1) a.2 p) (fun i => ((hQ a.1).isStoch ht).nonneg hp i)
      fun i hi => (mul_le_mul_of_nonneg_left (hpS i hi) (Real.exp_pos _).le).trans
        (flow_lower (hQ a.1) (hR a.1) hp ht i)
    refine le_trans ?_ h1
    have h2 := flow_gain (hQ a.1) (hR a.1) (hS a.1) hα hp hpS ht
    have h3 : Real.exp (-(R * duration (a :: w))) =
        Real.exp (-(R * duration w)) * Real.exp (-(R * a.2)) := by
      rw [← Real.exp_add, duration_cons]; congr 1; ring
    rw [h3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [duration_cons]
    calc _ = Real.exp (-(R * a.2)) * (∑ j ∈ Sᶜ, p j + α * η * a.2) +
          Real.exp (-(R * a.2)) * α * η * duration w := by ring
      _ ≤ _ := by linarith

/-- A word can be cut at every time. -/
lemma exists_split (Q : U → Matrix (Fin n) (Fin n) ℝ) (w : Word U) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ duration w) : ∃ w₁ w₂ : Word U, duration w₁ = t ∧ duration w₂ = duration w - t ∧
      ∀ p, finalState Q w p = finalState Q w₂ (finalState Q w₁ p) := by
  induction w generalizing t with
  | nil =>
    rw [duration_nil] at h1
    have : t = 0 := le_antisymm h1 h0
    subst this
    exact ⟨[], [], rfl, by simp, fun p => rfl⟩
  | cons a w ih =>
    have ha : (0 : ℝ) < a.2 := a.2.2
    rcases eq_or_lt_of_le h0 with h | h
    · subst h
      exact ⟨[], a :: w, rfl, by simp, fun p => rfl⟩
    rcases le_or_gt (a.2 : ℝ) t with h2 | h2
    · rw [duration_cons] at h1
      obtain ⟨w₁, w₂, e1, e2, e3⟩ := ih (t := t - a.2) (by linarith) (by linarith)
      refine ⟨a :: w₁, w₂, by rw [duration_cons, e1]; ring, by rw [duration_cons, e2]; ring, fun p => ?_⟩
      rw [finalState, e3]; rfl
    · refine ⟨[(a.1, ⟨t, h⟩)], (a.1, ⟨a.2 - t, sub_pos.2 h2⟩) :: w, by simp, ?_, fun p => ?_⟩
      · rw [duration_cons, duration_cons]; simp only; ring
      · simp only [finalState]
        rw [← flow_add, sub_add_cancel]

/-- After `k` steps of length `h` at least `k + 1` states carry a definite mass. -/
lemma word_spread (hQ : ∀ u, IsGenerator (Q u)) (hR : ∀ u i, -Q u i i ≤ R) (hη : 0 < η) {h : ℝ} (hh : 0 < h)
    (hS : ∀ u, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i)
    (hn : 0 < n) (i : Fin n) (k : ℕ) : ∀ w : Word U, duration w = k * h →
      ∃ S : Finset (Fin n), min (k + 1) n ≤ S.card ∧
        ∀ j ∈ S, Real.exp (-(R * (k * h))) * min 1 (η * h / n) ^ k ≤ finalState Q w (Pi.single i 1) j := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set c := min 1 (η * h / n) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  induction k with
  | zero =>
    intro w hw
    have hnil : w = [] := by
      by_contra hne; have := duration_pos hne; rw [hw] at this; simp at this
    subst hnil
    refine ⟨{i}, by simp, fun j hj => ?_⟩
    rw [Finset.mem_singleton] at hj; subst hj
    simp [finalState]
  | succ k ih =>
    intro w hw
    have hkh : (0 : ℝ) ≤ k * h := by positivity
    obtain ⟨w₁, w₂, e1, e2, e3⟩ := exists_split Q w hkh (by rw [hw]; push_cast; nlinarith)
    have e2' : duration w₂ = h := by rw [e2, hw]; push_cast; ring
    obtain ⟨S, hcard, hmass⟩ := ih w₁ e1
    set q := finalState Q w₁ (Pi.single i 1) with hq
    have hq0 : ∀ j, 0 ≤ q j := (finalState_prob hQ w₁ (isProb_single i)).1
    set α := Real.exp (-(R * (k * h))) * c ^ k with hα
    have hα0 : 0 ≤ α := by positivity
    have hstep : Real.exp (-(R * ((k + 1 : ℕ) * h))) * c ^ (k + 1) = Real.exp (-(R * h)) * α * c := by
      rw [hα, pow_succ]
      have : Real.exp (-(R * ((k + 1 : ℕ) * h))) = Real.exp (-(R * h)) * Real.exp (-(R * (k * h))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    have hkeep : ∀ j ∈ S, Real.exp (-(R * h)) * α * c ≤ finalState Q w₂ q j := fun j hj => by
      have h1 := word_lower hQ hR w₂ hq0 j
      rw [e2'] at h1
      refine le_trans ?_ h1
      calc Real.exp (-(R * h)) * α * c ≤ Real.exp (-(R * h)) * α * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ = Real.exp (-(R * h)) * α := mul_one _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmass j hj) (Real.exp_pos _).le
    rw [hstep]
    simp only [e3]
    by_cases huniv : S = Finset.univ
    · refine ⟨S, ?_, hkeep⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]; exact min_le_right _ _
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; exact lt_of_lt_of_le (lt_min (Nat.succ_pos k) hn) hcard
    have hgain := word_gain hQ hR (fun u => hS u S hne huniv) w₂ hα0 hq0 hmass
    rw [e2'] at hgain
    obtain ⟨j, hj, hjm⟩ : ∃ j ∈ Sᶜ, Real.exp (-(R * h)) * α * c ≤ finalState Q w₂ q j := by
      by_contra hcon
      push Not at hcon
      have hne' : (Sᶜ).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0; exact huniv (Finset.compl_eq_empty_iff S |>.1 h0)
      have h1 := Finset.sum_lt_sum_of_nonempty hne' hcon
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : ((Sᶜ).card : ℝ) ≤ n := by
        have := Finset.card_le_univ Sᶜ
        rw [Fintype.card_fin] at this; exact_mod_cast this
      have h3 : 0 ≤ Real.exp (-(R * h)) * α := by positivity
      have h4 : c * n ≤ η * h := by
        have := min_le_right 1 (η * h / n)
        rw [← hc, le_div_iff₀ hn'] at this; exact this
      have h5 : ((Sᶜ).card : ℝ) * (Real.exp (-(R * h)) * α * c) ≤ Real.exp (-(R * h)) * α * (η * h) := by
        calc _ ≤ n * (Real.exp (-(R * h)) * α * c) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = Real.exp (-(R * h)) * α * (c * n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 h3
      have h6 : 0 ≤ ∑ j ∈ Sᶜ, q j := Finset.sum_nonneg fun j _ => hq0 j
      nlinarith [mul_nonneg (Real.exp_pos (-(R * h))).le h6]
    refine ⟨insert j S, ?_, fun l hl => ?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hj)]; omega
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hjm
      · exact hkeep l hl

end Word

/-! ## The flow out of sets -/

lemma crossing {α : Type*} {r : α → α → Prop} {S : Set α} {a b : α} (h : Relation.ReflTransGen r a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ c d, c ∈ S ∧ d ∉ S ∧ r c d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ S
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

lemma outflow_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (hirr : IsIrreducible A)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hS : S ≠ Finset.univ) : 0 < ∑ i ∈ S, ∑ j ∈ Sᶜ, A j i := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra hcon; push Not at hcon; exact hS (Finset.eq_univ_iff_forall.2 hcon)
  obtain ⟨c, d, hc, hd, -, hr⟩ := crossing (S := (S : Set (Fin n))) (hirr a b) ha hb
  have h0 : ∀ i ∈ S, ∀ j ∈ Sᶜ, 0 ≤ A j i := fun i hi j hj => hA.rate_nonneg i j fun h => by
    rw [← h] at hj; exact Finset.mem_compl.1 hj hi
  refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg (h0 i hi)) ⟨c, hc, ?_⟩
  exact Finset.sum_pos' (h0 c hc) ⟨d, Finset.mem_compl.2 hd, hr⟩

section Compact

variable [TopologicalSpace U] [CompactSpace U] [Nonempty U]

lemma exists_outflow (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q) :
    ∃ η, 0 < η ∧ ∀ u, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i := by
  have h1 : ∀ S : Finset (Fin n), ∃ c, 0 < c ∧ (S.Nonempty → S ≠ Finset.univ →
      ∀ u, c ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i) := by
    intro S
    by_cases h : S.Nonempty ∧ S ≠ Finset.univ
    · have hc : Continuous fun u => ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i :=
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hQc.matrix_elem j i
      obtain ⟨u₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
      exact ⟨_, outflow_pos (hQ u₀) (hirr u₀) h.1 h.2, fun _ _ u => hmin (mem_univ u)⟩
    · exact ⟨1, one_pos, fun a b => absurd ⟨a, b⟩ h⟩
  choose c hc hcS using h1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty c, (Finset.lt_inf'_iff _).2 fun S _ => hc S,
    fun u S hne hS => (Finset.inf'_le c (Finset.mem_univ S)).trans (hcS S hne hS u)⟩

theorem uniform_contraction_proof (hn : 2 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q) :
    (∃ η, 0 < η ∧ ∀ u, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i) ∧
    ∀ η R τ : ℝ, 0 < η → 0 < τ → (∀ u i, -Q u i i ≤ R) →
      (∀ u, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i) →
      let ε := Real.exp (-(R * τ)) * min 1 (η * (τ / (n - 1)) / n) ^ (n - 1)
      0 < ε ∧ 0 ≤ 1 - n * ε ∧ ∀ w : Word U, duration w = τ →
        (∀ i j, ε ≤ finalState Q w (Pi.single i 1) j) ∧
        ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ (1 - n * ε) * l1 v := by
  refine ⟨exists_outflow (by omega) Q hQ hirr hQc, fun η R τ hη hτ hR hS => ?_⟩
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  intro ε
  have hh : 0 < τ / ((n : ℝ) - 1) := div_pos hτ hn1
  have hε : 0 < ε := by
    have : 0 < min 1 (η * (τ / ((n : ℝ) - 1)) / n) := lt_min one_pos (by positivity)
    positivity
  have hτ' : ((n - 1 : ℕ) : ℝ) * (τ / ((n : ℝ) - 1)) = τ := by rw [hcast]; field_simp
  have hentry : ∀ w : Word U, duration w = τ → ∀ i j, ε ≤ finalState Q w (Pi.single i 1) j := by
    intro w hw i j
    obtain ⟨S, hcard, hmass⟩ := word_spread hQ hR hη hh hS (by omega) i (n - 1) w (by rw [hw, hτ'])
    have hSuniv : S = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
      have h1 := Finset.card_le_univ S
      rw [Fintype.card_fin] at h1
      have h2 : min (n - 1 + 1) n = n := by omega
      omega
    have := hmass j (by rw [hSuniv]; exact Finset.mem_univ j)
    rw [hτ'] at this; exact this
  have hmat : ∀ w : Word U, duration w = τ → ∀ i j, ε ≤ propagator Q w i j := fun w hw i j => by
    have := hentry w hw j i
    rw [finalState_eq, mulVec_single_one] at this; exact this
  refine ⟨hε, ?_, fun w hw => ⟨hentry w hw, fun v hv => ?_⟩⟩
  · obtain ⟨u⟩ := ‹Nonempty U›
    let w : Word U := [(u, ⟨τ, hτ⟩)]
    have hw : duration w = τ := by simp [w]
    have h1 := (isStoch_propagator hQ w).2 ⟨0, by omega⟩
    have h2 : ∑ _i : Fin n, ε ≤ ∑ i, propagator Q w i ⟨0, by omega⟩ :=
      Finset.sum_le_sum fun i _ => hmat w hw i _
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  · rw [finalState_eq]
    exact (isStoch_propagator hQ w).contract (hmat w hw) hv

end Compact

end NoPumping
