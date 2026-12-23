-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Flow

/-! # Words: propagators, outputs, concatenation, repetition -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Durations and propagators -/

@[simp] lemma duration_nil : duration ([] : Word U) = 0 := rfl

@[simp] lemma duration_cons (a : U × Ioi (0 : ℝ)) (w : Word U) :
    duration (a :: w) = a.2 + duration w := by simp [duration]

lemma duration_append (w₁ w₂ : Word U) : duration (w₁ ++ w₂) = duration w₁ + duration w₂ := by
  simp [duration]

lemma duration_nonneg (w : Word U) : 0 ≤ duration w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [duration_cons]; have := a.2.2; simp only [mem_Ioi] at this; linarith

lemma duration_pos {w : Word U} (hw : w ≠ []) : 0 < duration w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    rw [duration_cons]; have := a.2.2; have := duration_nonneg w; simp only [mem_Ioi] at *; linarith

/-- The propagator of a word. -/
noncomputable def propagator (Q : U → Matrix (Fin n) (Fin n) ℝ) : Word U → Matrix (Fin n) (Fin n) ℝ
  | [] => 1
  | a :: w => propagator Q w * NormedSpace.exp ((a.2 : ℝ) • Q a.1)

lemma finalState_eq (Q : U → Matrix (Fin n) (Fin n) ℝ) (w : Word U) (p : Vec n) :
    finalState Q w p = propagator Q w *ᵥ p := by
  induction w generalizing p with
  | nil => simp [finalState, propagator]
  | cons a w ih => rw [finalState, ih, propagator, flow, mulVec_mulVec]

lemma finalState_append (Q : U → Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Word U) (p : Vec n) :
    finalState Q (w₁ ++ w₂) p = finalState Q w₂ (finalState Q w₁ p) := by
  induction w₁ generalizing p with
  | nil => rfl
  | cons a w ih => exact ih _

lemma propagator_append (Q : U → Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Word U) :
    propagator Q (w₁ ++ w₂) = propagator Q w₂ * propagator Q w₁ := by
  induction w₁ with
  | nil => simp [propagator]
  | cons a w ih => rw [List.cons_append, propagator, ih, propagator, mul_assoc]

lemma isStoch_propagator {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (w : Word U) : IsStoch (propagator Q w) := by
  induction w with
  | nil => exact isStoch_one
  | cons a w ih => exact ih.mul ((hQ a.1).isStoch (le_of_lt a.2.2))

lemma finalState_prob {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (w : Word U) {p : Vec n} (hp : IsProb p) : IsProb (finalState Q w p) := by
  rw [finalState_eq]; exact (isStoch_propagator hQ w).prob hp

lemma propagator_pos {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) {w : Word U} (hw : w ≠ []) (i j : Fin n) :
    0 < propagator Q w i j := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    rw [propagator, Matrix.mul_apply]
    have hs := isStoch_propagator hQ w
    have hex : ∃ k, 0 < propagator Q w i k := by
      clear hw
      induction w with
      | nil => exact ⟨i, by simp [propagator]⟩
      | cons b w ih =>
        obtain ⟨k, hk⟩ := ih (isStoch_propagator hQ w)
        refine ⟨k, ?_⟩
        rw [propagator, Matrix.mul_apply]
        exact Finset.sum_pos' (fun l _ => mul_nonneg ((isStoch_propagator hQ w).1 i l)
          (((hQ b.1).exp_pos (hirr b.1) b.2.2 l k).le))
          ⟨k, Finset.mem_univ k, mul_pos hk ((hQ b.1).exp_pos (hirr b.1) b.2.2 k k)⟩
    obtain ⟨k, hk⟩ := hex
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hs.1 i l)
      (((hQ a.1).exp_pos (hirr a.1) a.2.2 l j).le))
      ⟨k, Finset.mem_univ k, mul_pos hk ((hQ a.1).exp_pos (hirr a.1) a.2.2 k j)⟩

/-- A stochastic matrix with positive entries contracts. -/
lemma IsStoch.exists_contracts {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M)
    (hpos : ∀ i j, 0 < M i j) : ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ Contracts M θ := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    exact ⟨0, le_rfl, one_pos, fun v _ => by simp [l1]⟩
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨x, hx⟩ := Finite.exists_min fun x : Fin n × Fin n => M x.1 x.2
    have hc : ∀ i j, M x.1 x.2 ≤ M i j := fun i j => hx (i, j)
    refine ⟨1 - n * M x.1 x.2, ?_, ?_, fun v hv => hM.contract hc hv⟩
    · have h1 := hM.2 ⟨0, hn⟩
      have h2 : ∑ _i : Fin n, M x.1 x.2 ≤ ∑ i, M i ⟨0, hn⟩ := Finset.sum_le_sum fun i _ => hc i _
      rw [h1] at h2; simp at h2; linarith
    · have : 0 < (n : ℝ) * M x.1 x.2 := mul_pos (by exact_mod_cast hn) (hpos _ _)
      linarith

lemma exists_contracts {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) {w : Word U} (hw : w ≠ []) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ Contracts (propagator Q w) θ :=
  (isStoch_propagator hQ w).exists_contracts (propagator_pos hQ hirr hw)

lemma existsUnique_periodic (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) {w : Word U} (hw : w ≠ []) :
    ∃! p, IsProb p ∧ finalState Q w p = p := by
  obtain ⟨θ, h0, h1, h⟩ := exists_contracts hQ hirr hw
  simp only [finalState_eq]
  exact (isStoch_propagator hQ w).existsUnique hn h0 h1 h

/-! ## Outputs -/

section Output

variable [FiniteDimensional ℝ F]

lemma continuous_output (C : Vec n →ₗ[ℝ] F) : Continuous C := C.continuous_of_finiteDimensional

lemma continuous_comp_flow (A : Matrix (Fin n) (Fin n) ℝ) (C : Vec n →ₗ[ℝ] F) (p : Vec n) :
    Continuous fun s => C (flow A s p) := (continuous_output C).comp (continuous_flow A p)

/-- The output of one hold as a linear function of the initial state. -/
noncomputable def holdOutput (A : Matrix (Fin n) (Fin n) ℝ) (C : Vec n →ₗ[ℝ] F) (t : ℝ) : Vec n →ₗ[ℝ] F where
  toFun p := ∫ s in (0 : ℝ)..t, C (flow A s p)
  map_add' p q := by
    simp only [flow_add_vec, map_add]
    exact intervalIntegral.integral_add ((continuous_comp_flow A C p).intervalIntegrable _ _)
      ((continuous_comp_flow A C q).intervalIntegrable _ _)
  map_smul' c p := by
    simp only [flow_smul, map_smul, RingHom.id_apply]
    exact intervalIntegral.integral_smul c _

lemma holdOutput_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Vec n →ₗ[ℝ] F) (t : ℝ) (p : Vec n) :
    holdOutput A C t p = ∫ s in (0 : ℝ)..t, C (flow A s p) := rfl

/-- The output of a word as a linear function of the initial state. -/
noncomputable def wordOutput (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) :
    Word U → Vec n →ₗ[ℝ] F
  | [] => 0
  | a :: w => holdOutput (Q a.1) (C a.1) a.2 +
      wordOutput Q C w ∘ₗ Matrix.mulVecLin (NormedSpace.exp ((a.2 : ℝ) • Q a.1))

lemma totalOutput_eq (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (w : Word U)
    (p : Vec n) : totalOutput Q C w p = wordOutput Q C w p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => rw [totalOutput, ih]; rfl

lemma totalOutput_append (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (w₁ w₂ : Word U) (p : Vec n) : totalOutput Q C (w₁ ++ w₂) p =
      totalOutput Q C w₁ p + totalOutput Q C w₂ (finalState Q w₁ p) := by
  induction w₁ generalizing p with
  | nil => simp [totalOutput, finalState]
  | cons a w ih => rw [List.cons_append, totalOutput, ih, totalOutput, finalState, add_assoc]

lemma totalOutput_sub (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (w : Word U)
    (p q : Vec n) : totalOutput Q C w p - totalOutput Q C w q = totalOutput Q C w (p - q) := by
  simp only [totalOutput_eq, map_sub]

lemma norm_holdOutput_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {C : Vec n →ₗ[ℝ] F}
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ v, ‖C v‖ ≤ M * l1 v) {t : ℝ} (ht : 0 ≤ t) (p : Vec n) :
    ‖∫ s in (0 : ℝ)..t, C (flow A s p)‖ ≤ M * t * l1 p := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => C (flow A s p)) (C := M * l1 p) fun s hs => by
      rw [uIoc_of_le ht] at hs
      exact (hM _).trans (mul_le_mul_of_nonneg_left ((hA.isStoch hs.1.le).l1_le p) hM₀)
  rw [sub_zero, abs_of_nonneg ht] at h
  linarith

lemma norm_totalOutput_le {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    {C : U → Vec n →ₗ[ℝ] F} {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) (w : Word U)
    (p : Vec n) : ‖totalOutput Q C w p‖ ≤ M * duration w * l1 p := by
  induction w generalizing p with
  | nil => simp [totalOutput]
  | cons a w ih =>
    rw [totalOutput, duration_cons]
    have ha : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    have h1 := norm_holdOutput_le (hQ a.1) hM₀ (hM a.1) ha p
    have h2 := ih (flow (Q a.1) a.2 p)
    have h3 : M * duration w * l1 (flow (Q a.1) a.2 p) ≤ M * duration w * l1 p :=
      mul_le_mul_of_nonneg_left (((hQ a.1).isStoch ha).l1_le p) (mul_nonneg hM₀ (duration_nonneg w))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ M * a.2 * l1 p + M * duration w * l1 p := add_le_add h1 (h2.trans h3)
      _ = _ := by ring

omit [FiniteDimensional ℝ F] in
lemma outputs_mono (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    {P P' : Word U → Prop} (h : ∀ w, P w → P' w) : outputs Q C P ⊆ outputs Q C P' :=
  fun _ ⟨w, p, h1, h2, h3⟩ => ⟨w, p, h1, h _ h2, h3⟩

end Output

/-! ## Repetition -/

/-- `m` copies of a word. -/
def rep (m : ℕ) (w : Word U) : Word U := (List.replicate m w).flatten

@[simp] lemma rep_zero (w : Word U) : rep 0 w = [] := rfl

lemma rep_succ (m : ℕ) (w : Word U) : rep (m + 1) w = w ++ rep m w := by
  simp [rep, List.replicate_succ]

lemma duration_rep (m : ℕ) (w : Word U) : duration (rep m w) = m * duration w := by
  induction m with
  | zero => simp
  | succ m ih => rw [rep_succ, duration_append, ih]; push_cast; ring

lemma length_rep (m : ℕ) (w : Word U) : (rep m w).length = m * w.length := by
  induction m with
  | zero => simp
  | succ m ih => rw [rep_succ, List.length_append, ih]; ring

lemma propagator_rep (Q : U → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (w : Word U) :
    propagator Q (rep m w) = propagator Q w ^ m := by
  induction m with
  | zero => simp [propagator]
  | succ m ih => rw [rep_succ, propagator_append, ih, pow_succ]

lemma finalState_rep_fixed (Q : U → Matrix (Fin n) (Fin n) ℝ) {w : Word U} {p : Vec n}
    (h : finalState Q w p = p) (m : ℕ) : finalState Q (rep m w) p = p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep_succ, finalState_append, h, ih]

lemma totalOutput_rep_fixed [FiniteDimensional ℝ F] (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) {w : Word U} {p : Vec n} (h : finalState Q w p = p) (m : ℕ) :
    totalOutput Q C (rep m w) p = (m : ℝ) • totalOutput Q C w p := by
  induction m with
  | zero => simp [totalOutput]
  | succ m ih => rw [rep_succ, totalOutput_append, h, ih]; push_cast; rw [add_smul, one_smul, add_comm]

lemma rep_ne_nil {m : ℕ} (hm : m ≠ 0) {w : Word U} (hw : w ≠ []) : rep m w ≠ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.succ_eq_add_one, rep_succ]; simp [hw]

/-- The mean output of a repeated word is the mean output of the word. -/
lemma mem_outputs_rep [FiniteDimensional ℝ F] (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) {P : Word U → Prop} {w : Word U} (hw : w ≠ []) {p : Vec n}
    (hp : IsProb p) (h : finalState Q w p = p) {m : ℕ} (hm : m ≠ 0) (hP : P (rep m w)) :
    (duration w)⁻¹ • totalOutput Q C w p ∈ outputs Q C P := by
  refine ⟨rep m w, p, rep_ne_nil hm hw, hP, hp, finalState_rep_fixed Q h m, ?_⟩
  rw [totalOutput_rep_fixed Q C h, duration_rep, smul_smul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have := (duration_pos hw).ne'
  field_simp

end NoPumping
