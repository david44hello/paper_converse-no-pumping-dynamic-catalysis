-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Nesting
public import DynamicCatalysis.Proofs.Sec4.Storage
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Theorem 4.2: the distance between the outer regions and the region -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Numbers -/

/-- The best choice of `ε`. -/
lemma le_of_forall_eps {s B β T : ℝ} (hB : 0 ≤ B) (hβ : 0 ≤ β) (hT : 0 ≤ T) (h4 : 4 * B * β ≤ T ^ 2)
    (h : ∀ ε, 0 < ε → s ≤ ε * B + β / ε) : s ≤ T := by
  rcases eq_or_lt_of_le hB with h0 | h0
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hε : 0 < β / δ + 1 := by positivity
    have h1 := h _ hε
    have h2 : β / (β / δ + 1) ≤ δ := by
      rw [div_le_iff₀ hε, mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
    rw [← h0, mul_zero] at h1; linarith
  rcases eq_or_lt_of_le hβ with h1 | h1
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h2 := h (δ / B) (by positivity)
    rw [← h1, zero_div, div_mul_cancel₀ _ h0.ne'] at h2; linarith
  · have hT' : 0 < T := by
      rcases eq_or_lt_of_le hT with h2 | h2
      · rw [← h2] at h4; nlinarith [mul_pos h0 h1]
      · exact h2
    have h2 := h (T / (2 * B)) (by positivity)
    have h3 : T / (2 * B) * B = T / 2 := by field_simp
    have h5 : β / (T / (2 * B)) ≤ T / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : T / 2 * (T / (2 * B)) = T ^ 2 / (4 * B) := by field_simp; ring
      rw [this, le_div_iff₀ (by positivity)]; linarith
    linarith

/-- The constant of (4.5). -/
lemma constant_le {m R τ κ : ℝ} {n N : ℕ} (hR : 0 ≤ R) (hτ : 0 < τ) (hκ₀ : 0 < κ)
    (hκ : κ ≤ 2 * (R * τ)) (hN : 1 ≤ N) :
    4 * (m * (n * (m * τ / κ)) + n * (R * (m * τ / κ) ^ 2)) * (R / N) ≤
      (m * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / (κ * Real.sqrt N)) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 ≤ R * τ := mul_nonneg hR hτ.le
  have h1 : (m * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / (κ * Real.sqrt N)) ^ 2 =
      m ^ 2 * n / (κ ^ 2 * N) * (2 * (R * τ) * (1 + 2 * (R * τ)) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hN0.le]
    field_simp
  have h2 : 4 * (m * (n * (m * τ / κ)) + n * (R * (m * τ / κ) ^ 2)) * (R / N) =
      m ^ 2 * n / (κ ^ 2 * N) * (4 * (R * τ) * (κ + R * τ)) := by
    field_simp
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : 2 * (κ + R * τ) ≤ (1 + 2 * (R * τ)) ^ 2 := by nlinarith [sq_nonneg (2 * (R * τ) - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hs]

/-! ## Distances in a finite-dimensional space, seen by linear functionals -/

/-- If no linear functional separates `y` from `K` by more than `T`, then `y` has distance at most `T`. -/
lemma exists_near [FiniteDimensional ℝ F] {K : Set F} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {y : F} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ (f : F →L[ℝ] ℝ) (H : ℝ), (∀ z ∈ K, f z ≤ H) → f y ≤ H + ‖f‖ * T) : ∃ z ∈ K, dist y z ≤ T := by
  obtain ⟨z, hz, hzd⟩ := hK.exists_infDist_eq_dist hne y
  refine ⟨z, hz, ?_⟩
  by_contra hcon
  push Not at hcon
  set r := dist y z with hr
  have hdisj : Disjoint (Metric.ball y r) K := by
    rw [Set.disjoint_left]
    intro b hb hbK
    have h1 := Metric.infDist_le_dist_of_mem (x := y) hbK
    rw [Metric.mem_ball, dist_comm] at hb
    rw [hzd] at h1; linarith
  obtain ⟨f, a, hf1, hf2⟩ := geometric_hahn_banach_open (convex_ball y r) Metric.isOpen_ball hconv hdisj
  have h1 := h (-f) (-a) fun b hb => by simpa using hf2 b hb
  rw [norm_neg, ContinuousLinearMap.neg_apply] at h1
  have hr0 : 0 < r := lt_of_le_of_lt hT hcon
  have hfy : f y < a := hf1 y (Metric.mem_ball_self hr0)
  set r' := (T + r) / 2 with hr'
  have hr'0 : 0 < r' := by rw [hr']; linarith
  have h2 : ∀ v : F, ‖v‖ = 1 → r' * f v ≤ a - f y := by
    intro v hv
    have h3 := hf1 (y + r' • v) (by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hr'0.le, hr']
      linarith)
    rw [map_add, map_smul, smul_eq_mul] at h3; linarith
  have h3 : ‖f‖ ≤ (a - f y) / r' := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (by linarith) hr'0.le) fun v hv => ?_
    have h4 := h2 v hv
    have h5 := h2 (-v) (by rw [norm_neg, hv])
    rw [map_neg] at h5
    rw [Real.norm_eq_abs, le_div_iff₀ hr'0]
    rcases abs_cases (f v) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  rw [le_div_iff₀ hr'0] at h3
  have h4 : ‖f‖ * (r' - T) ≤ 0 := by linarith
  have h5 : 0 < r' - T := by rw [hr']; linarith
  have h6 : ‖f‖ = 0 := le_antisymm (by nlinarith [norm_nonneg f]) (norm_nonneg f)
  have h7 : f = 0 := norm_eq_zero.1 h6
  have h8 := hf2 z hz
  rw [h7] at h8 hfy
  simp only [ContinuousLinearMap.zero_apply] at h8 hfy
  linarith

/-! ## Scalar outputs -/

section Scalar

variable [FiniteDimensional ℝ F] {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}

lemma totalOutput_scalar (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (f : F →L[ℝ] ℝ)
    (w : Word U) (p : Vec n) :
    totalOutput Q (fun u => (f : F →ₗ[ℝ] ℝ) ∘ₗ C u) w p = f (totalOutput Q C w p) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  induction w generalizing p with
  | nil => simp [totalOutput]
  | cons a w ih =>
    rw [totalOutput, totalOutput, map_add, ih]
    congr 1
    exact f.intervalIntegral_comp_comm ((continuous_comp_flow (Q a.1) (C a.1) p).intervalIntegrable _ _)

/-- A bound of a functional on the region is a level for the value function. -/
lemma isLevel_of_region (hn : 1 ≤ n) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    {M τ θ : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) (hτ : 0 < τ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v)
    (f : F →L[ℝ] ℝ) {H : ℝ} (hH : ∀ y ∈ region Q C, f y ≤ H) :
    IsLevel Q (fun u => (f : F →ₗ[ℝ] ℝ) ∘ₗ C u) (‖f‖ * M * τ / (1 - θ)) H := by
  have hm : ∀ u v, ‖((f : F →ₗ[ℝ] ℝ) ∘ₗ C u) v‖ ≤ ‖f‖ * M * l1 v := fun u v => by
    refine (f.le_opNorm (C u v)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM u v) (norm_nonneg f)
  have hm₀ : 0 ≤ ‖f‖ * M := mul_nonneg (norm_nonneg f) hM₀
  refine ⟨hQ, div_nonneg (mul_nonneg hm₀ hτ.le) (by linarith), fun w v hv =>
    abs_output_le hQ hm₀ hm hτ hθ₀ hθ₁ hθ w hv, fun w => ?_⟩
  by_cases hw : w = []
  · subst hw
    exact ⟨_, isProb_single ⟨0, hn⟩, by simp [totalOutput]⟩
  · obtain ⟨p, ⟨hp, hper⟩, -⟩ := existsUnique_periodic hn hQ hirr hw
    refine ⟨p, hp, ?_⟩
    have h1 := hH _ (subset_closure ⟨w, p, hw, trivial, hp, hper, rfl⟩)
    have hd := duration_pos hw
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hd] at h1
    rw [totalOutput_scalar]; linarith

/-- The contraction factor cannot be small when the rates or the time are small. -/
lemma one_sub_le (hn : 2 ≤ n) [Nonempty U] (hQ : ∀ u, IsGenerator (Q u)) {R τ θ : ℝ}
    (hR : ∀ u i, -Q u i i ≤ R) (hτ : 0 < τ)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v) :
    1 - θ ≤ 2 * (R * τ) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let w : Word U := [(Classical.arbitrary U, ⟨τ, hτ⟩)]
  have hw : duration w = τ := by simp [w]
  set p := finalState Q w (Pi.single i 1) with hp
  set q := finalState Q w (Pi.single j 1) with hq
  have hpp : IsProb p := finalState_prob hQ w (isProb_single i)
  have hqp : IsProb q := finalState_prob hQ w (isProb_single j)
  have h1 := word_lower hQ hR w (isProb_single i).1 i
  have h2 := word_lower hQ hR w (isProb_single j).1 j
  rw [Pi.single_eq_same, mul_one, hw] at h1 h2
  have h3 := hθ w hw (Pi.single i 1 - Pi.single j 1) ((isProb_single i).sub_sum (isProb_single j))
  have h4 : finalState Q w (Pi.single i 1 - Pi.single j 1) = p - q := by
    rw [hp, hq]; simp only [finalState_eq, mulVec_sub]
  rw [h4] at h3
  have hpair : ∀ g : Vec n, (∀ l, 0 ≤ g l) → g i + g j ≤ ∑ l, g l := fun g hg => by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hg l
  have h5 := hpair _ hpp.1
  have h6 := hpair _ hqp.1
  rw [hpp.2] at h5
  rw [hqp.2] at h6
  have h7 := hpair (fun l => |(p - q) l|) fun l => abs_nonneg _
  have h8 : (p - q) i ≤ |(p - q) i| := le_abs_self _
  have h9 : -(p - q) j ≤ |(p - q) j| := neg_le_abs _
  simp only [Pi.sub_apply] at h7 h8 h9
  change _ ≤ l1 (p - q) at h7
  have h10 := Real.add_one_le_exp (-(R * τ))
  have h11 : l1 (Pi.single i 1 - Pi.single j 1 : Vec n) ≤ 2 := (isProb_single i).l1_sub_le (isProb_single j)
  have h12 : 0 ≤ l1 (Pi.single i 1 - Pi.single j 1 : Vec n) := l1_nonneg _
  by_cases hθ' : 0 ≤ θ
  · have := mul_le_mul_of_nonneg_left h11 hθ'
    change p i ≥ _ at h1
    change q j ≥ _ at h2
    linarith
  · have : θ * l1 (Pi.single i 1 - Pi.single j 1 : Vec n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) h12
    have h13 : l1 (Pi.single i 1 - Pi.single j 1 : Vec n) = 2 := by
      have h14 := hpair (fun l => |(Pi.single i 1 - Pi.single j 1 : Vec n) l|) fun l => abs_nonneg _
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)] at h14
      norm_num at h14
      exact le_antisymm h11 h14
    rw [h13] at h3
    change p i ≥ _ at h1
    change q j ≥ _ at h2
    linarith

variable [TopologicalSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSingletonClass U]

omit [Nonempty U] [MeasurableSingletonClass U] in
/-- Weak duality: a level that some `φ` certifies bounds the outer region. -/
lemma weak_duality (hn : 1 ≤ n) (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {N : ℕ}
    (f : F →L[ℝ] ℝ) {lam : ℝ} {φ : (Fin n → ℕ) → ℝ}
    (hφ : ∀ u, ∀ k ∈ grid n N, f (C u (frequency N k)) + replicaGen (Q u) φ k ≤ lam) {y : F}
    (hy : y ∈ outerRegion Q C N) : f y ≤ lam := by
  obtain ⟨ι, _, w, k, u, hw0, hw1, hk, hbal, rfl⟩ := exists_atoms_of_slice (slice_of_mem_outer hn hQc hCc hy)
  have h1 : f (∑ a, w a • C (u a) (frequency N (k a))) =
      ∑ a, w a * (f (C (u a) (frequency N (k a))) + replicaGen (Q (u a)) φ (k a)) := by
    simp only [mul_add, Finset.sum_add_distrib, hbal φ, add_zero, map_sum, map_smul, smul_eq_mul]
  rw [h1]
  calc _ ≤ ∑ a, w a * lam := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hφ (u a) (k a) (hk a)) (hw0 a).le
    _ = lam := by rw [← Finset.sum_mul, hw1, one_mul]

omit [MeasurableSingletonClass U] in
/-- The bound (4.5) for one linear functional. -/
lemma outer_le_of_region (hn : 1 ≤ n) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {M R τ θ : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) (hR₀ : 0 ≤ R) (hR : ∀ u i, -Q u i i ≤ R) (hτ : 0 < τ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v)
    {N : ℕ} (hN : 1 ≤ N) (f : F →L[ℝ] ℝ) {H : ℝ} (hH : ∀ y ∈ region Q C, f y ≤ H) {y : F}
    (hy : y ∈ outerRegion Q C N) :
    f y ≤ H + ‖f‖ * (M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N)) := by
  have hκ : 0 < 1 - θ := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlev := isLevel_of_region hn hQ hirr hM₀ hM hτ hθ₀ hθ₁ hθ f hH
  have hm₀ : 0 ≤ ‖f‖ * M := mul_nonneg (norm_nonneg f) hM₀
  have hm : ∀ u v, ‖((f : F →ₗ[ℝ] ℝ) ∘ₗ C u) v‖ ≤ ‖f‖ * M * l1 v := fun u v => by
    refine (f.le_opNorm (C u v)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM u v) (norm_nonneg f)
  set Λ := ‖f‖ * M * τ / (1 - θ) with hΛ
  have hΛ₀ : 0 ≤ Λ := hlev.nonneg
  have hfinal : ∀ B : ℝ, (∀ (u : U) (q : Vec n) (a : ℝ), ∑ i, q i = 0 → (∀ i, a ≤ q i ∧ q i ≤ a + 2 * Λ) →
      ‖f‖ * M * l1 q + ∑ i, q i * (Q u *ᵥ q) i ≤ B) → ∀ ε, 0 < ε → f y - H ≤ ε * B + R / N / ε := by
    intro B hB ε hε
    obtain ⟨φ, hφ⟩ := hlev.exists_storage hn hm hR hε hN hB
    have h1 := weak_duality hn hQc hCc f (φ := φ) (lam := H + ε * B + R / (ε * N)) hφ hy
    have h2 : R / N / ε = R / (ε * N) := by rw [div_div, mul_comm (N : ℝ)]
    rw [h2]; linarith
  have hT : ‖f‖ * (M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N)) =
      ‖f‖ * M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N) := by ring
  have hT₀ : 0 ≤ ‖f‖ * M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N) := by
    positivity
  have hβ : 0 ≤ R / N := div_nonneg hR₀ hN0.le
  rw [hT]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn1 : n = 1 := by omega
    have hz : ∀ (q : Vec n), ∑ i, q i = 0 → q = 0 := by
      intro q hq
      subst hn1
      ext i
      rw [Fin.sum_univ_one] at hq
      rw [Subsingleton.elim i 0, hq]; rfl
    have h3 := le_of_forall_eps le_rfl hβ hT₀ (by
      rw [mul_zero, zero_mul]; exact sq_nonneg _) (hfinal 0 fun u q a hs _ => by
        rw [hz q hs, l1_zero]; simp)
    linarith
  · have h3 := le_of_forall_eps (B := ‖f‖ * M * (n * Λ) + n * (R * Λ ^ 2)) (by positivity) hβ hT₀
      (constant_le hR₀ hτ hκ (one_sub_le h2 hQ hR hτ hθ) hN) (hfinal _ fun u q a hs hq =>
        add_le_add (mul_le_mul_of_nonneg_left (l1_le_of_osc hn hΛ₀ hq hs) hm₀)
          ((hQ u).quad_le hn (hR u) hq hs))
    linarith

/-- Every point of the outer region is near the region. -/
lemma near_region (hn : 1 ≤ n) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {M R τ θ : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) (hR₀ : 0 ≤ R) (hR : ∀ u i, -Q u i i ≤ R) (hτ : 0 < τ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v)
    {N : ℕ} (hN : 1 ≤ N) {y : F} (hy : y ∈ outerRegion Q C N) : ∃ z ∈ region Q C,
      dist y z ≤ M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N) := by
  have hκ : 0 < 1 - θ := by linarith
  have hne : (region Q C).Nonempty :=
    ((attainable_nonempty hn hQ hirr C ⟨1, one_pos⟩).mono (outputs_mono Q C fun _ _ => trivial)).closure
  exact exists_near (region_isCompact hQ C hM₀ hM) (region_convex hn hQ hirr C hM₀ hM) hne (by positivity)
    fun f H hH => outer_le_of_region hn hQ hirr hQc hCc hM₀ hM hR₀ hR hτ hθ₀ hθ₁ hθ hN f hH hy

end Scalar

/-! ## Theorem 4.2 -/

section Theorem

variable [FiniteDimensional ℝ F] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
  [BorelSpace U]

theorem theorem_4_2_proof (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q)
    (hCc : ∀ v, Continuous fun u => C u v) (M R τ θ : ℝ) (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v)
    (hR : ∀ u i, -Q u i i ≤ R) (hτ : 0 < τ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v)
    (N : ℕ) (hN : 1 ≤ N) :
    region Q C ⊆ outerRegion Q C (N + 1) ∧ outerRegion Q C (N + 1) ⊆ outerRegion Q C N ∧
      (IsCompact (region Q C) ∧ Convex ℝ (region Q C) ∧ (region Q C).Nonempty) ∧
      (IsCompact (outerRegion Q C N) ∧ Convex ℝ (outerRegion Q C N)) ∧
      Metric.hausdorffDist (outerRegion Q C N) (region Q C) ≤
        M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N) := by
  have hκ : 0 < 1 - θ := by linarith
  let o : Fin n := ⟨0, hn⟩
  have hM₀ : 0 ≤ M := by
    have h1 := (norm_nonneg _).trans (hM (Classical.arbitrary U) (Pi.single o 1))
    rwa [(isProb_single o).l1, mul_one] at h1
  have hR₀ : 0 ≤ R := by
    refine le_trans ?_ (hR (Classical.arbitrary U) o)
    rw [← (hQ _).exit_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with h
    exacts [le_rfl, (hQ _).rate_nonneg o j h]
  have hne : (region Q C).Nonempty :=
    ((attainable_nonempty hn hQ hirr C ⟨1, one_pos⟩).mono (outputs_mono Q C fun _ _ => trivial)).closure
  refine ⟨region_subset_outer hn hQ hQc hCc (by omega), outer_succ_subset hn hQ hQc hCc hN,
    ⟨region_isCompact hQ C hM₀ hM, region_convex hn hQ hirr C hM₀ hM, hne⟩,
    ⟨outer_isCompact hn hQc hCc N, outer_convex hn hQc hCc N⟩, ?_⟩
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (fun y hy =>
    near_region hn hQ hirr hQc hCc hM₀ hM hR₀ hR hτ hθ₀ hθ₁ hθ hN hy) fun y hy =>
    ⟨y, region_subset_outer hn hQ hQc hCc hN hy, ?_⟩
  rw [dist_self]; positivity

/-- Bounds for the outputs and the rates over a compact set of settings. -/
lemma exists_bounds (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (hQc : Continuous Q)
    (hCc : ∀ v, Continuous fun u => C u v) : ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧
      (∀ u v, ‖C u v‖ ≤ M * l1 v) ∧ ∀ u i, -Q u i i ≤ R := by
  have h1 : ∀ i : Fin n, ∃ B, ∀ u, ‖C u (Pi.single i 1)‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hCc (Pi.single i 1)).continuousOn
    exact ⟨B, fun u => hB u (mem_univ u)⟩
  have h2 : ∀ i : Fin n, ∃ B, ∀ u, ‖Q u i i‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hQc.matrix_elem i i).continuousOn
    exact ⟨B, fun u => hB u (mem_univ u)⟩
  choose B hB using h1
  choose D hD using h2
  have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i (Classical.arbitrary U))
  have hD0 : ∀ i, 0 ≤ D i := fun i => (norm_nonneg _).trans (hD i (Classical.arbitrary U))
  refine ⟨∑ i, B i, ∑ i, D i, Finset.sum_nonneg fun i _ => hB0 i, Finset.sum_nonneg fun i _ => hD0 i,
    fun u v => ?_, fun u i => ?_⟩
  · have h3 : C u v = ∑ i, v i • C u (Pi.single i 1) := by
      conv_lhs => rw [show v = ∑ i, v i • (Pi.single i 1 : Vec n) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [h3]
    refine (norm_sum_le _ _).trans ?_
    unfold l1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB i u).trans
      (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ i))) (abs_nonneg _)
  · have h3 := (neg_le_abs (Q u i i)).trans (hD i u)
    exact h3.trans (Finset.single_le_sum (fun j _ => hD0 j) (Finset.mem_univ i))

theorem theorem_4_2_intersection_proof (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) :
    region Q C = ⋂ N ∈ Ici 1, outerRegion Q C N := by
  refine Subset.antisymm (fun y hy => mem_iInter₂.2 fun N hN => region_subset_outer hn hQ hQc hCc hN hy) ?_
  intro y hy
  obtain ⟨M, R, hM₀, hR₀, hM, hR⟩ := exists_bounds Q C hQc hCc
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ w : Word U, duration w = 1 → ∀ v, ∑ i, v i = 0 →
      l1 (finalState Q w v) ≤ θ * l1 v := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · refine ⟨0, le_rfl, one_pos, fun w _ v hv => ?_⟩
      have hn1 : n = 1 := by omega
      subst hn1
      rw [Fin.sum_univ_one] at hv
      have hv0 : v = 0 := by ext i; rw [Subsingleton.elim i 0, hv]; rfl
      rw [hv0, finalState_eq, mulVec_zero, l1_zero, mul_zero]
    · obtain ⟨⟨η, hη, hηS⟩, h3⟩ := uniform_contraction_proof h2 Q hQ hirr hQc
      obtain ⟨h4, h5, h6⟩ := h3 η R 1 hη one_pos hR hηS
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact ⟨_, h5, by linarith [mul_pos hn0 h4], fun w hw => (h6 w hw).2⟩
  have hκ : 0 < 1 - θ := by linarith
  set D := M * (1 + 2 * R * 1) * Real.sqrt (2 * n * R * 1) / (1 - θ) with hD
  have hD₀ : 0 ≤ D := by positivity
  have hcl : y ∈ closure (region Q C) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((D / ε) ^ 2)
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
    have hN1 : 1 ≤ N := by exact_mod_cast hN0
    obtain ⟨z, hz, hdist⟩ := near_region hn hQ hirr hQc hCc hM₀ hM hR₀ hR one_pos hθ₀ hθ₁ hθ hN1
      (mem_iInter₂.1 hy N hN1)
    refine ⟨z, hz, hdist.trans_lt ?_⟩
    rw [← div_div, ← hD, div_lt_iff₀ (Real.sqrt_pos.2 hN0)]
    have h1 := Real.lt_sqrt_of_sq_lt hN
    rw [div_lt_iff₀ hε] at h1; linarith
  have hclosed : IsClosed (region Q C) := isClosed_closure
  rwa [hclosed.closure_eq] at hcl

end Theorem

end

end NoPumping
