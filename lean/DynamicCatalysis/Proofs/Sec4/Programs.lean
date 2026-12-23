-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Bernstein

/-! # Proposition 4.1: the statement, and the equality of the two programs -/

@[expose] public section

namespace NoPumping

open Matrix Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Expectations -/

/-- The mean of the normalized histogram is `p`. -/
lemma sum_weight_frequency (N : ℕ) {p : Vec n} (hp : ∑ i, p i = 1) (i : Fin n) :
    ∑ k ∈ grid n (N + 1), bernsteinWeight p k * frequency (N + 1) k i = p i := by
  have h := sum_weight_marked N p i fun _ => ((N : ℝ) + 1)⁻¹
  have h1 : ∑ m ∈ grid n N, bernsteinWeight p m * (p i * ((N : ℝ) + 1)⁻¹) = p i * ((N : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_mul, sum_weight, hp, one_pow, one_mul]
  rw [h1] at h
  have h2 : ∀ k : Fin n → ℕ, frequency (N + 1) k i = (k i : ℝ) * ((N : ℝ) + 1)⁻¹ := fun k => by
    unfold frequency; push_cast; rw [div_eq_mul_inv]
  simp only [h2]
  rw [h]; field_simp

lemma linear_expectation (N : ℕ) {p : Vec n} (hp : ∑ i, p i = 1) (C : Vec n →ₗ[ℝ] F) :
    C p = ∑ k ∈ grid n (N + 1), bernsteinWeight p k • C (frequency (N + 1) k) := by
  have h : p = ∑ k ∈ grid n (N + 1), bernsteinWeight p k • frequency (N + 1) k := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (sum_weight_frequency N hp i).symm
  conv_lhs => rw [h]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_smul C _ _

/-- The residual of the storage function as a combination of Bernstein polynomials. -/
lemma residual_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, ∑ j, A j i = 0) (N : ℕ)
    (φ : (Fin n → ℕ) → ℝ) (ℓ : Vec n →ₗ[ℝ] ℝ) (lam : ℝ) {p : Vec n} (hp : ∑ i, p i = 1) :
    lam - ℓ p - fderiv ℝ (bernstein (N + 1) φ) p (A *ᵥ p) =
      ∑ k ∈ grid n (N + 1), bernsteinWeight p k * (lam - ℓ (frequency (N + 1) k) - replicaGen A φ k) := by
  have h1 := linear_expectation N hp ℓ
  have h2 : fderiv ℝ (bernstein (N + 1) φ) p (A *ᵥ p) =
      ∑ k ∈ grid n (N + 1), bernsteinWeight p k * replicaGen A φ k := by
    rw [(hasFDerivAt_bernstein N φ p).2, sum_weight_replicaGen A hA]
  have h3 : lam = ∑ k ∈ grid n (N + 1), bernsteinWeight p k * lam := by
    rw [← Finset.sum_mul, sum_weight, hp, one_pow, one_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← h3, ← h2]
  simp only [smul_eq_mul] at h1
  rw [← h1]

theorem proposition_4_1_proof (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, ∑ j, A j i = 0) (N : ℕ)
    (hN : 1 ≤ N) (φ : (Fin n → ℕ) → ℝ) (C : Vec n →ₗ[ℝ] F) :
    (∀ p, HasFDerivAt (bernstein N φ) (fderiv ℝ (bernstein N φ) p) p ∧
      fderiv ℝ (bernstein N φ) p (A *ᵥ p) =
        ∑ k ∈ grid n N, bernsteinWeight p k * replicaGen A φ k) ∧
    (∀ p, IsProb p → (∀ k, 0 ≤ bernsteinWeight p k) ∧ ∑ k ∈ grid n N, bernsteinWeight p k = 1 ∧
      C p = ∑ k ∈ grid n N, bernsteinWeight p k • C (frequency N k)) ∧
    (∀ (ℓ : Vec n →ₗ[ℝ] ℝ) (lam : ℝ) (p : Vec n), IsProb p →
      lam - ℓ p - fderiv ℝ (bernstein N φ) p (A *ᵥ p) =
        ∑ k ∈ grid n N, bernsteinWeight p k * (lam - ℓ (frequency N k) - replicaGen A φ k)) ∧
    ∀ c : (Fin n → ℕ) → ℝ, (∀ p, IsProb p → ∑ k ∈ grid n N, bernsteinWeight p k * c k = 0) →
      ∀ k ∈ grid n N, c k = 0 := by
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine ⟨fun p => ⟨(hasFDerivAt_bernstein N φ p).1, ?_⟩, fun p hp => ⟨weight_nonneg hp.1, ?_, ?_⟩,
    fun ℓ lam p hp => residual_eq A hA N φ ℓ lam hp.2, fun c hc => bernstein_unique hN hc⟩
  · rw [(hasFDerivAt_bernstein N φ p).2, sum_weight_replicaGen A hA]
  · rw [sum_weight, hp.2, one_pow]
  · exact linear_expectation N hp.2 C

/-! ## Homogenization -/

/-- The function is a Bernstein polynomial of degree `N`. -/
def IsBern (N : ℕ) (f : Vec n → ℝ) : Prop := ∃ φ, ∀ p, f p = bernstein N φ p

lemma IsBern.sum {ι : Type*} (s : Finset ι) {N : ℕ} {f : ι → Vec n → ℝ} (h : ∀ i ∈ s, IsBern N (f i)) :
    IsBern N fun p => ∑ i ∈ s, f i p := by
  classical
  choose! φ hφ using h
  refine ⟨fun k => ∑ i ∈ s, φ i k, fun p => ?_⟩
  unfold bernstein
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => hφ i hi p

lemma IsBern.const_mul (c : ℝ) {N : ℕ} {f : Vec n → ℝ} (h : IsBern N f) : IsBern N fun p => c * f p := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun k => c * φ k, fun p => ?_⟩
  simp only [hφ]; unfold bernstein
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

lemma IsBern.coord_mul {N : ℕ} {f : Vec n → ℝ} (h : IsBern N f) (i : Fin n) :
    IsBern (N + 1) fun p => p i * f p := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun k => (k i : ℝ) * (φ (k - (Pi.single i 1 : Fin n → ℕ)) * ((N : ℝ) + 1)⁻¹), fun p => ?_⟩
  change p i * f p = _
  unfold bernstein
  rw [sum_weight_marked N p i fun k => φ (k - (Pi.single i 1 : Fin n → ℕ)) * ((N : ℝ) + 1)⁻¹, hφ]
  unfold bernstein
  simp only [add_tsub_cancel_right]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma isBern_monomial (N : ℕ) : ∀ m : Fin n → ℕ, ∑ i, m i ≤ N →
    ∃ f, IsBern N f ∧ ∀ p : Vec n, ∑ i, p i = 1 → ∏ i, p i ^ m i = f p := by
  induction N with
  | zero =>
    intro m hm
    refine ⟨fun _ => 1, ⟨fun _ => 1, fun p => ?_⟩, fun p _ => ?_⟩
    · have := sum_weight p 0
      rw [pow_zero] at this
      unfold bernstein; simp only [mul_one]; exact this.symm
    · refine Finset.prod_eq_one fun i _ => ?_
      have h1 : m i ≤ ∑ i, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [show m i = 0 by omega, pow_zero]
  | succ N ih =>
    intro m hm
    by_cases h : ∑ i, m i ≤ N
    · obtain ⟨f, hf, hfm⟩ := ih m h
      refine ⟨fun p => ∑ i, p i * f p, IsBern.sum _ fun i _ => hf.coord_mul i, fun p hp => ?_⟩
      change _ = ∑ i, p i * f p
      rw [← Finset.sum_mul, hp, one_mul, hfm p hp]
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, m i ≠ 0 by omega)
      have hsub := sub_single_add hi
      have hsum := sum_add_single (m - (Pi.single i 1 : Fin n → ℕ)) i
      rw [hsub] at hsum
      obtain ⟨f, hf, hfm⟩ := ih (m - (Pi.single i 1 : Fin n → ℕ)) (by omega)
      refine ⟨fun p => p i * f p, hf.coord_mul i, fun p hp => ?_⟩
      change _ = p i * f p
      rw [← hfm p hp, ← pow_add_single, hsub]

/-- On the hyperplane `∑ pᵢ = 1` every polynomial of degree at most `N` is a Bernstein polynomial of
degree `N`. -/
lemma exists_homogenization {N : ℕ} (S : MvPolynomial (Fin n) ℝ) (hS : S.totalDegree ≤ N) :
    ∃ φ, ∀ p : Vec n, ∑ i, p i = 1 → MvPolynomial.eval p S = bernstein N φ p := by
  have h1 : ∀ d : Fin n →₀ ℕ, d ∈ S.support →
      ∃ f, IsBern N f ∧ ∀ p : Vec n, ∑ i, p i = 1 → ∏ i, p i ^ d i = f p := fun d hd => by
    refine isBern_monomial N d (le_trans ?_ hS)
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  choose! f hf hfm using h1
  obtain ⟨φ, hφ⟩ := IsBern.sum S.support (f := fun d p => S.coeff d * f d p) fun d hd =>
    (hf d hd).const_mul (S.coeff d)
  refine ⟨φ, fun p hp => ?_⟩
  rw [← hφ p, MvPolynomial.eval_eq']
  exact Finset.sum_congr rfl fun d hd => by rw [hfm d hd p hp]

/-! ## Directional derivatives of formal polynomials -/

lemma hasDerivAt_eval (S : MvPolynomial (Fin n) ℝ) (p v : Vec n) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (p + t • v) S)
      (∑ i, MvPolynomial.eval p (MvPolynomial.pderiv i S) * v i) 0 := by
  induction S using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add f g hf hg =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hf.add hg
  | mul_X f j hf =>
    have h1 : HasDerivAt (fun t : ℝ => (p + t • v) j) (v j) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (p j)
      simpa using this
    have h2 := hf.mul h1
    simp only [map_mul, MvPolynomial.eval_X]
    refine h2.congr_deriv ?_
    have h3 : ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i (f * MvPolynomial.X j)) * v i =
        MvPolynomial.eval p (MvPolynomial.pderiv i f) * v i * p j +
          (if i = j then MvPolynomial.eval p f * v i else 0) := by
      intro i
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
      by_cases hij : i = j
      · subst hij; rw [MvPolynomial.pderiv_X_self, ite_eq_left rfl, map_one]; ring
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), ite_eq_right hij, map_zero]; ring
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
    simp

/-- If a formal polynomial and a Bernstein polynomial agree on a line, so do their derivatives. -/
lemma pderiv_eq_fderiv {N : ℕ} {S : MvPolynomial (Fin n) ℝ} {φ : (Fin n → ℕ) → ℝ} {p v : Vec n}
    (h : ∀ t : ℝ, MvPolynomial.eval (p + t • v) S = bernstein (N + 1) φ (p + t • v)) :
    ∑ i, MvPolynomial.eval p (MvPolynomial.pderiv i S) * v i = fderiv ℝ (bernstein (N + 1) φ) p v := by
  have h1 := hasDerivAt_eval S p v
  have h2 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h3 : HasFDerivAt (bernstein (N + 1) φ) (fderiv ℝ (bernstein (N + 1) φ) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact (hasFDerivAt_bernstein N φ p).1
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
  refine h1.unique (h4.congr_of_eventuallyEq (Eventually.of_forall h))

theorem proposition_4_1_programs_proof (Q : U → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ u, IsGenerator (Q u))
    (C : U → Vec n →ₗ[ℝ] ℝ) (N : ℕ) (hN : 1 ≤ N) :
    {lam : ℝ | ∃ φ : (Fin n → ℕ) → ℝ, ∀ u, ∀ k ∈ grid n N,
        C u (frequency N k) + replicaGen (Q u) φ k ≤ lam} =
      {lam : ℝ | ∃ S : MvPolynomial (Fin n) ℝ, S.totalDegree ≤ N ∧ ∀ u, ∃ c : (Fin n → ℕ) → ℝ,
        (∀ k ∈ grid n N, 0 ≤ c k) ∧ ∀ p, IsProb p →
          lam - C u p - ∑ i, MvPolynomial.eval p (MvPolynomial.pderiv i S) * (Q u *ᵥ p) i =
            ∑ k ∈ grid n N, c k * bernsteinWeight p k} := by
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hcol : ∀ u i, ∑ j, Q u j i = 0 := fun u => (hQ u).column_sum
  have hzero : ∀ u (p : Vec n), ∑ i, (Q u *ᵥ p) i = 0 := by
    intro u p
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, hcol u j, zero_mul]
  ext lam
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨bernsteinPoly (N + 1) φ, ?_, fun u =>
      ⟨fun k => lam - C u (frequency (N + 1) k) - replicaGen (Q u) φ k, fun k hk => by linarith [hφ u k hk],
        fun p hp => ?_⟩⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact (mem_grid.1 hk).le
    · rw [pderiv_eq_fderiv (φ := φ) (N := N) fun t => eval_bernsteinPoly _ _ _,
        residual_eq (Q u) (hcol u) N φ (C u) lam hp.2]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rintro ⟨S, hS, hc⟩
    obtain ⟨φ, hφ⟩ := exists_homogenization S hS
    refine ⟨φ, fun u k hk => ?_⟩
    obtain ⟨c, hc0, hceq⟩ := hc u
    have h1 := bernstein_unique (N := N + 1) hN
      (c := fun k => (lam - C u (frequency (N + 1) k) - replicaGen (Q u) φ k) - c k) (fun p hp => ?_) k hk
    · have := hc0 k hk; linarith
    · have h2 := hceq p hp
      rw [pderiv_eq_fderiv (φ := φ) (N := N) (fun t => hφ _ (by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          hzero u p, hp.2, mul_zero, add_zero])), residual_eq (Q u) (hcol u) N φ (C u) lam hp.2] at h2
      simp only [mul_sub _ _ (c _), Finset.sum_sub_distrib]
      rw [h2, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end NoPumping
