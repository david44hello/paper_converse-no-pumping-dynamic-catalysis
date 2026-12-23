-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Slice

/-! # Section 4.2: the outer regions are nested

One particle is removed at random. This commutes with the replica generators, and Bernstein coefficients
are unique, so nothing has to be counted. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mean of `φ` after the removal of one of `N + 1` particles, chosen at random. -/
def thin (N : ℕ) (φ : (Fin n → ℕ) → ℝ) : (Fin n → ℕ) → ℝ := fun k =>
  ∑ i, (k i : ℝ) * (φ (k - (Pi.single i 1 : Fin n → ℕ)) * ((N : ℝ) + 1)⁻¹)

lemma bernstein_thin (N : ℕ) (φ : (Fin n → ℕ) → ℝ) (p : Vec n) :
    bernstein (N + 1) (thin N φ) p = (∑ i, p i) * bernstein N φ p := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have h1 : bernstein (N + 1) (thin N φ) p = ∑ i, ∑ k ∈ grid n (N + 1), bernsteinWeight p k *
      ((k i : ℝ) * (φ (k - (Pi.single i 1 : Fin n → ℕ)) * ((N : ℝ) + 1)⁻¹)) := by
    unfold bernstein thin
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bernstein
  rw [sum_weight_marked N p i fun k => φ (k - (Pi.single i 1 : Fin n → ℕ)) * ((N : ℝ) + 1)⁻¹,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_tsub_cancel_right]
  field_simp

lemma hasDerivAt_bernstein_line (N : ℕ) (φ : (Fin n → ℕ) → ℝ) (p v : Vec n) :
    HasDerivAt (fun t : ℝ => bernstein (N + 1) φ (p + t • v)) (fderiv ℝ (bernstein (N + 1) φ) p v) 0 := by
  have h2 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h3 : HasFDerivAt (bernstein (N + 1) φ) (fderiv ℝ (bernstein (N + 1) φ) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact (hasFDerivAt_bernstein N φ p).1
  exact h3.comp_hasDerivAt (0 : ℝ) h2

/-- The removal of a particle commutes with the replica generators. -/
lemma replicaGen_thin {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∑ j, A j i = 0) {N : ℕ} (hN : 1 ≤ N)
    (φ : (Fin n → ℕ) → ℝ) {k : Fin n → ℕ} (hk : k ∈ grid n (N + 1)) :
    replicaGen A (thin N φ) k = thin N (replicaGen A φ) k := by
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine sub_eq_zero.1 (bernstein_unique (N := N + 1 + 1) (by omega)
    (c := fun k => replicaGen A (thin (N + 1) φ) k - thin (N + 1) (replicaGen A φ) k) (fun p hp => ?_) k hk)
  have hv : ∑ i, (A *ᵥ p) i = 0 := by
    rw [sum_mulVec]; exact Finset.sum_eq_zero fun j _ => by rw [hA j, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ grid n (N + 1 + 1), bernsteinWeight p k * replicaGen A (thin (N + 1) φ) k =
      fderiv ℝ (bernstein (N + 1 + 1) (thin (N + 1) φ)) p (A *ᵥ p) := by
    rw [(hasFDerivAt_bernstein (N + 1) _ p).2, sum_weight_replicaGen A hA]
  have h2 : ∑ k ∈ grid n (N + 1), bernsteinWeight p k * replicaGen A φ k =
      fderiv ℝ (bernstein (N + 1) φ) p (A *ᵥ p) := by
    rw [(hasFDerivAt_bernstein N φ p).2, sum_weight_replicaGen A hA]
  have h3 : fderiv ℝ (bernstein (N + 1 + 1) (thin (N + 1) φ)) p (A *ᵥ p) =
      fderiv ℝ (bernstein (N + 1) φ) p (A *ᵥ p) := by
    refine (hasDerivAt_bernstein_line (N + 1) (thin (N + 1) φ) p (A *ᵥ p)).unique
      ((hasDerivAt_bernstein_line N φ p (A *ᵥ p)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    change bernstein (N + 1 + 1) (thin (N + 1) φ) (p + t • (A *ᵥ p)) = bernstein (N + 1) φ (p + t • (A *ᵥ p))
    rw [bernstein_thin]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hp.2,
      mul_zero, add_zero, one_mul]
  have h4 := bernstein_thin (N + 1) (replicaGen A φ) p
  rw [hp.2, one_mul] at h4
  unfold bernstein at h4
  rw [h1, h3, h4, h2, sub_self]

/-- The mean histogram after the removal of one particle. -/
lemma frequency_thin {N : ℕ} (hN : 1 ≤ N) {k : Fin n → ℕ} (hk : k ∈ grid n (N + 1)) :
    frequency (N + 1) k =
      ∑ i, ((k i : ℝ) * ((N : ℝ) + 1)⁻¹) • frequency N (k - (Pi.single i 1 : Fin n → ℕ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  ext j
  rw [Finset.sum_apply]
  have h1 : ∀ i, (((k i : ℝ) * ((N : ℝ) + 1)⁻¹) • frequency N (k - (Pi.single i 1 : Fin n → ℕ))) j =
      (k i : ℝ) * ((k j : ℝ) * (((N : ℝ) + 1)⁻¹ * (N : ℝ)⁻¹)) -
        (if i = j then (k j : ℝ) * (((N : ℝ) + 1)⁻¹ * (N : ℝ)⁻¹) else 0) := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, frequency, Pi.sub_apply]
    by_cases hi : k i = 0
    · split_ifs with hij
      · subst hij; simp [hi]
      · simp [hi]
    · by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Pi.single_eq_same, Nat.cast_sub (by omega)]
        push_cast; field_simp
      · rw [ite_eq_right hij, Pi.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]
        field_simp; ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  have h2 : ∑ i, (k i : ℝ) = N + 1 := by exact_mod_cast mem_grid.1 hk
  rw [h2]
  unfold frequency
  push_cast; field_simp; ring

section Compact

variable [FiniteDimensional ℝ F] [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSingletonClass U]

lemma outer_succ_subset (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}
    (hQ : ∀ u, IsGenerator (Q u)) (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {N : ℕ}
    (hN : 1 ≤ N) : outerRegion Q C (N + 1) ⊆ outerRegion Q C N := by
  classical
  intro y hy
  obtain ⟨ι, _, w, k, u, hw0, hw1, hk, hbal, rfl⟩ := exists_atoms_of_slice (slice_of_mem_outer hn hQc hCc hy)
  obtain ⟨k₀, hk₀⟩ := grid_nonempty hn N
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  let x : ι × Fin n → Fin n → ℕ := fun a =>
    if k a.1 a.2 ≠ 0 then k a.1 - (Pi.single a.2 1 : Fin n → ℕ) else k₀
  have hx : ∀ a, x a ∈ grid n N := fun a => by
    by_cases h : k a.1 a.2 ≠ 0
    · simp only [x, ite_eq_left h]; exact sub_single_mem (hk a.1) h
    · simp only [x, ite_eq_right h]; exact hk₀
  have h := mem_outer_of_finite (Q := Q) (C := C) (N := N) (x := x)
    (w := fun a : ι × Fin n => w a.1 * ((k a.1 a.2 : ℝ) * ((N : ℝ) + 1)⁻¹))
    (fun a => mul_nonneg (hw0 a.1).le (by positivity)) ?_ hx (fun a => u a.1) fun φ => ?_
  · convert h using 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frequency_thin hN (hk a), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul]
    by_cases hi : k a i ≠ 0
    · simp only [x, ite_eq_left hi]
    · rw [not_not] at hi; simp [hi]
  · rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hw1
    change ∑ i, w a * ((k a i : ℝ) * ((N : ℝ) + 1)⁻¹) = w a
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i, (k a i : ℝ) = N + 1 := by exact_mod_cast mem_grid.1 (hk a)
    rw [h2, mul_inv_cancel₀ hN1, mul_one]
  · rw [Fintype.sum_prod_type, ← hbal (thin N φ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [replicaGen_thin (hQ (u a)).column_sum hN φ (hk a)]
    unfold thin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : k a i ≠ 0
    · simp only [x, ite_eq_left hi]; ring
    · rw [not_not] at hi; simp [hi]

end Compact

end

end NoPumping
