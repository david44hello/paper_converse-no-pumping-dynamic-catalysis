-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import Mathlib

/-! # Proposition 4.1: the replica generator and Bernstein polynomials -/

@[expose] public section

namespace NoPumping

open Matrix Set Filter Topology

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The grid and the multinomial coefficients -/

lemma mem_grid {N : ℕ} {k : Fin n → ℕ} : k ∈ grid n N ↔ ∑ i, k i = N := by
  simp [grid, Finset.mem_piAntidiag]

lemma sum_add_single (m : Fin n → ℕ) (i : Fin n) : ∑ j, (m + (Pi.single i 1 : Fin n → ℕ)) j = ∑ j, m j + 1 := by
  simp [Finset.sum_add_distrib]

lemma add_single_mem {N : ℕ} {m : Fin n → ℕ} (hm : m ∈ grid n N) (i : Fin n) :
    m + (Pi.single i 1 : Fin n → ℕ) ∈ grid n (N + 1) := by
  rw [mem_grid] at hm ⊢; rw [sum_add_single, hm]

lemma sub_single_add {k : Fin n → ℕ} {i : Fin n} (h : k i ≠ 0) :
    k - (Pi.single i 1 : Fin n → ℕ) + (Pi.single i 1 : Fin n → ℕ) = k := by
  ext j
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [Pi.single_eq_of_ne hj]

lemma sub_single_mem {N : ℕ} {k : Fin n → ℕ} (hk : k ∈ grid n (N + 1)) {i : Fin n} (h : k i ≠ 0) :
    k - (Pi.single i 1 : Fin n → ℕ) ∈ grid n N := by
  rw [mem_grid] at hk ⊢
  have := sum_add_single (k - (Pi.single i 1 : Fin n → ℕ)) i
  rw [sub_single_add h, hk] at this
  omega

/-- A product over all states after one more particle in state `i`. -/
lemma prod_add_single {M : Type*} [CommMonoid M] (g : Fin n → ℕ → M) (m : Fin n → ℕ) (i : Fin n) :
    ∏ j, g j ((m + (Pi.single i 1 : Fin n → ℕ)) j) = g i (m i + 1) * ∏ j ∈ Finset.univ.erase i, g j (m j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun j hj => by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]

lemma multinomial_succ (m : Fin n → ℕ) (i : Fin n) :
    (m i + 1) * Nat.multinomial Finset.univ (m + (Pi.single i 1 : Fin n → ℕ)) =
      (∑ j, m j + 1) * Nat.multinomial Finset.univ m := by
  have h1 := Nat.multinomial_spec Finset.univ (m + (Pi.single i 1 : Fin n → ℕ))
  have h2 := Nat.multinomial_spec Finset.univ m
  rw [sum_add_single, Nat.factorial_succ, prod_add_single (fun _ => Nat.factorial), Nat.factorial_succ,
    mul_assoc (m i + 1), Finset.mul_prod_erase _ (fun j => (m j).factorial) (Finset.mem_univ i)] at h1
  have h3 : 0 < ∏ j, (m j).factorial := Finset.prod_pos fun j _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left h3 ?_
  rw [← h2] at h1
  calc _ = (m i + 1) * (∏ j, (m j).factorial) * Nat.multinomial Finset.univ (m + (Pi.single i 1 : Fin n → ℕ)) := by ring
    _ = _ := h1
    _ = _ := by ring

/-- Counting with a marked particle: the sum over the histograms of `N + 1` particles, weighted with the
number of particles in state `i`, is a sum over histograms of `N` particles. -/
lemma sum_grid_marked (N : ℕ) (i : Fin n) (g : (Fin n → ℕ) → ℝ) :
    ∑ k ∈ grid n (N + 1), (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) * g k =
      (N + 1) * ∑ m ∈ grid n N, (Nat.multinomial Finset.univ m : ℝ) * g (m + (Pi.single i 1 : Fin n → ℕ)) := by
  rw [Finset.mul_sum]
  have h1 : ∑ k ∈ grid n (N + 1), (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) * g k =
      ∑ k ∈ (grid n (N + 1)).filter (fun k => k i ≠ 0),
        (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) * g k := by
    refine (Finset.sum_filter_of_ne (p := fun k : Fin n → ℕ => k i ≠ 0) fun k _ hk h0 => hk ?_).symm
    rw [h0]; simp
  rw [h1]
  refine Finset.sum_nbij' (fun k => k - (Pi.single i 1 : Fin n → ℕ)) (fun m => m + (Pi.single i 1 : Fin n → ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter] at hk; exact sub_single_mem hk.1 hk.2
  · intro m hm; rw [Finset.mem_filter]; exact ⟨add_single_mem hm i, by simp⟩
  · intro k hk; rw [Finset.mem_filter] at hk; exact sub_single_add hk.2
  · intro m _; exact add_tsub_cancel_right _ _
  · intro k hk
    rw [Finset.mem_filter] at hk
    have h2 := multinomial_succ (k - (Pi.single i 1 : Fin n → ℕ)) i
    rw [sub_single_add hk.2, mem_grid.1 (sub_single_mem hk.1 hk.2)] at h2
    have h3 : (k - (Pi.single i 1 : Fin n → ℕ)) i + 1 = k i := by
      have := congrFun (sub_single_add hk.2) i; simpa using this
    rw [h3] at h2
    have h4 : (k i : ℝ) * (Nat.multinomial Finset.univ k : ℝ) =
        ((N : ℝ) + 1) * (Nat.multinomial Finset.univ (k - (Pi.single i 1 : Fin n → ℕ)) : ℝ) := by exact_mod_cast h2
    rw [sub_single_add hk.2]
    linear_combination g k * h4

/-! ## Weights -/

lemma weight_nonneg {p : Vec n} (hp : ∀ i, 0 ≤ p i) (k : Fin n → ℕ) : 0 ≤ bernsteinWeight p k :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hp i) _)

lemma sum_weight (p : Vec n) (N : ℕ) : ∑ k ∈ grid n N, bernsteinWeight p k = (∑ i, p i) ^ N := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]; rfl

lemma pow_add_single (p : Vec n) (m : Fin n → ℕ) (i : Fin n) :
    ∏ j, p j ^ (m + (Pi.single i 1 : Fin n → ℕ)) j = p i * ∏ j, p j ^ m j := by
  rw [prod_add_single (fun j e => p j ^ e), pow_succ', mul_assoc,
    Finset.mul_prod_erase _ (fun j => p j ^ m j) (Finset.mem_univ i)]

/-- The expectation of `kᵢ g(k)`. -/
lemma sum_weight_marked (N : ℕ) (p : Vec n) (i : Fin n) (g : (Fin n → ℕ) → ℝ) :
    ∑ k ∈ grid n (N + 1), bernsteinWeight p k * ((k i : ℝ) * g k) =
      (N + 1) * ∑ m ∈ grid n N, bernsteinWeight p m * (p i * g (m + (Pi.single i 1 : Fin n → ℕ))) := by
  have h := sum_grid_marked N i fun k => (∏ j, p j ^ k j) * g k
  simp only [pow_add_single] at h
  unfold bernsteinWeight
  calc _ = ∑ k ∈ grid n (N + 1), (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) *
        ((∏ j, p j ^ k j) * g k) := Finset.sum_congr rfl fun k _ => by ring
    _ = _ := h
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun k _ => by ring

/-! ## The derivative of a Bernstein polynomial -/

/-- The derivative of `H` in the direction `v`, as an expectation over `N - 1` particles. -/
lemma hasFDerivAt_bernstein (N : ℕ) (φ : (Fin n → ℕ) → ℝ) (p : Vec n) :
    HasFDerivAt (bernstein (N + 1) φ) (fderiv ℝ (bernstein (N + 1) φ) p) p ∧
      ∀ v, fderiv ℝ (bernstein (N + 1) φ) p v =
        (N + 1) * ∑ m ∈ grid n N, bernsteinWeight p m * ∑ i, v i * φ (m + (Pi.single i 1 : Fin n → ℕ)) := by
  have h1 : ∀ k : Fin n → ℕ, HasFDerivAt (fun p : Vec n => ∏ i, p i ^ k i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, p j ^ k j) •
        (((k i : ℝ) * p i ^ (k i - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) p := by
    intro k
    refine HasFDerivAt.finset_prod fun i _ => ?_
    have h2 : HasFDerivAt (fun p : Vec n => p i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
    simpa [nsmul_eq_mul, smul_smul] using h2.pow (k i)
  have h3 : HasFDerivAt (bernstein (N + 1) φ) (∑ k ∈ grid n (N + 1),
      (φ k) • ((Nat.multinomial Finset.univ k : ℝ) • ∑ i, (∏ j ∈ Finset.univ.erase i, p j ^ k j) •
        (((k i : ℝ) * p i ^ (k i - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))) p := by
    unfold bernstein bernsteinWeight
    exact HasFDerivAt.fun_sum fun k _ => ((h1 k).const_mul _).mul_const _
  refine ⟨h3.differentiableAt.hasFDerivAt, fun v => ?_⟩
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := grid n N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 := sum_grid_marked N i fun k =>
    ((∏ j ∈ Finset.univ.erase i, p j ^ k j) * p i ^ (k i - 1)) * (v i * φ k)
  calc _ = ∑ k ∈ grid n (N + 1), (Nat.multinomial Finset.univ k : ℝ) * (k i : ℝ) *
        (((∏ j ∈ Finset.univ.erase i, p j ^ k j) * p i ^ (k i - 1)) * (v i * φ k)) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = _ := h4
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have h5 : (∏ j ∈ Finset.univ.erase i, p j ^ (m + (Pi.single i 1 : Fin n → ℕ)) j) *
            p i ^ ((m + (Pi.single i 1 : Fin n → ℕ)) i - 1) = ∏ j, p j ^ m j := by
          rw [← Finset.mul_prod_erase _ (fun j => p j ^ m j) (Finset.mem_univ i), mul_comm]
          congr 1
          · simp
          · exact Finset.prod_congr rfl fun j hj => by
              simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
        rw [h5]; unfold bernsteinWeight; ring

/-- The expectation of the replica generator. -/
lemma sum_weight_replicaGen (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, ∑ j, A j i = 0) (N : ℕ)
    (φ : (Fin n → ℕ) → ℝ) (p : Vec n) :
    ∑ k ∈ grid n (N + 1), bernsteinWeight p k * replicaGen A φ k =
      (N + 1) * ∑ m ∈ grid n N, bernsteinWeight p m * ∑ i, (A *ᵥ p) i * φ (m + (Pi.single i 1 : Fin n → ℕ)) := by
  have h1 : ∀ k, replicaGen A φ k = ∑ i, ∑ j, (k i : ℝ) *
      (if i = j then 0 else A j i * (φ (k - (Pi.single i 1 : Fin n → ℕ) + (Pi.single j 1 : Fin n → ℕ)) - φ k)) := by
    intro k
    unfold replicaGen
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ k ∈ grid n (N + 1), ∑ j, bernsteinWeight p k * ((k i : ℝ) *
      (if i = j then 0 else A j i * (φ (k - (Pi.single i 1 : Fin n → ℕ) + (Pi.single j 1 : Fin n → ℕ)) - φ k))) =
      ∑ m ∈ grid n N, (N + 1) * (bernsteinWeight p m *
        ∑ j, p i * (A j i * (φ (m + (Pi.single j 1 : Fin n → ℕ)) - φ (m + (Pi.single i 1 : Fin n → ℕ))))) := by
    intro i
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := grid n N)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_weight_marked N p i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hij
    · subst hij; ring
    · rw [add_tsub_cancel_right]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  have h3 : ∀ i, ∑ j, p i * (A j i * (φ (m + (Pi.single j 1 : Fin n → ℕ)) - φ (m + (Pi.single i 1 : Fin n → ℕ)))) =
      ∑ j, A j i * p i * φ (m + (Pi.single j 1 : Fin n → ℕ)) := by
    intro i
    have h4 : ∑ j, p i * (A j i * (φ (m + (Pi.single j 1 : Fin n → ℕ)) - φ (m + (Pi.single i 1 : Fin n → ℕ)))) =
        ∑ j, A j i * p i * φ (m + (Pi.single j 1 : Fin n → ℕ)) - (∑ j, A j i) * (p i * φ (m + (Pi.single i 1 : Fin n → ℕ))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, hA i, zero_mul, sub_zero]
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]; rfl

/-! ## Uniqueness of the coefficients -/

lemma weight_smul (c : ℝ) (p : Vec n) {N : ℕ} {k : Fin n → ℕ} (hk : k ∈ grid n N) :
    bernsteinWeight (c • p) k = c ^ N * bernsteinWeight p k := by
  unfold bernsteinWeight
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_grid.1 hk]; ring

/-- The Bernstein polynomial as a formal polynomial. -/
noncomputable def bernsteinPoly (N : ℕ) (φ : (Fin n → ℕ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ grid n N, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
    ((Nat.multinomial Finset.univ k : ℝ) * φ k)

lemma eval_bernsteinPoly (N : ℕ) (φ : (Fin n → ℕ) → ℝ) (p : Vec n) :
    MvPolynomial.eval p (bernsteinPoly N φ) = bernstein N φ p := by
  unfold bernsteinPoly bernstein bernsteinWeight
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; ring

lemma bernstein_unique {N : ℕ} (hN : 1 ≤ N) {c : (Fin n → ℕ) → ℝ}
    (h : ∀ p, IsProb p → ∑ k ∈ grid n N, bernsteinWeight p k * c k = 0) : ∀ k ∈ grid n N, c k = 0 := by
  intro k₀ hk₀
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := mem_grid.1 hk₀; simp at this; omega
  · have hpoly : bernsteinPoly N c = 0 := by
      refine MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ)) (fun _ => Ioi_infinite 0) fun p hp => ?_
      have hp' : ∀ i, 0 < p i := fun i => hp i (mem_univ i)
      have hs : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp' i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have h1 := h ((∑ i, p i)⁻¹ • p) ⟨fun i => mul_nonneg (inv_pos.2 hs).le (hp' i).le, by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'⟩
      rw [eval_bernsteinPoly, map_zero]
      have h2 : ∑ k ∈ grid n N, bernsteinWeight ((∑ i, p i)⁻¹ • p) k * c k =
          ((∑ i, p i)⁻¹) ^ N * bernstein N c p := by
        unfold bernstein
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [weight_smul _ _ hk]; ring
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (inv_pos.2 hs).ne')
    have h3 := congrArg
      (fun P : MvPolynomial (Fin n) ℝ => P.coeff (Finsupp.equivFunOnFinite.symm k₀)) hpoly
    unfold bernsteinPoly at h3
    have h0 : (0 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.equivFunOnFinite.symm k₀) = 0 := rfl
    simp only [h0] at h3
    rw [MvPolynomial.coeff_sum] at h3
    simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq] at h3
    rw [Finset.sum_ite_eq' (grid n N) k₀, ite_eq_left hk₀] at h3
    refine (mul_eq_zero.1 h3).resolve_left ?_
    exact_mod_cast (Nat.multinomial_pos _ _).ne'

end NoPumping
