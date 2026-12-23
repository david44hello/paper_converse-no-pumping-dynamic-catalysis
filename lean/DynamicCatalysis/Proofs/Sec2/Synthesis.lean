-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Prefix
public import DynamicCatalysis.Proofs.Core.Covering
public import DynamicCatalysis.Proofs.Sec2.Converse

/-! # Theorem 2.3: convexity of the region and exact synthesis -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The concatenation of the blocks: block `i` runs the word `v i` for the time `t i`. -/
noncomputable def blocks {s : ℕ} (v : Fin s → Word U) (t : Fin s → ℝ) (l : List (Fin s)) : Word U :=
  (l.map fun i => cut (v i) (t i)).flatten

lemma blocks_cons {s : ℕ} (v : Fin s → Word U) (t : Fin s → ℝ) (i : Fin s) (l : List (Fin s)) :
    blocks v t (i :: l) = cut (v i) (t i) ++ blocks v t l := by simp [blocks]

lemma duration_blocks {s : ℕ} (v : Fin s → Word U) (t : Fin s → ℝ) (h0 : ∀ i, 0 ≤ t i)
    (h1 : ∀ i, t i ≤ duration (v i)) (l : List (Fin s)) : duration (blocks v t l) = (l.map t).sum := by
  induction l with
  | nil => simp [blocks]
  | cons i l ih => rw [blocks_cons, duration_append, ih, duration_cut _ (h0 i) (h1 i)]; simp

lemma continuous_blocks (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) {s : ℕ}
    (v : Fin s → Word U) {X : Type*} [TopologicalSpace X] {t : X → Fin s → ℝ} (ht : Continuous t)
    (l : List (Fin s)) : Continuous fun x => augWord Q C 1 (blocks v (t x) l) := by
  induction l with
  | nil => simp only [blocks, List.map_nil, List.flatten_nil]; exact continuous_const
  | cons i l ih =>
    simp only [blocks_cons, augWord_append]
    exact ih.mul ((continuous_augWord_cut Q C (v i)).comp ((continuous_apply i).comp ht))

/-- Words with given mean outputs `a i`, run for the fractions `lam i` of a long period `T`. The mean
output is `∑ lam i a i` up to `c / T`, and it depends continuously on the fractions. -/
lemma exists_mixture (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) (C : U → Vec n →ₗ[ℝ] F) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) {s : ℕ} (a : Fin s → F) (ha : ∀ i, a i ∈ attainable Q C) :
    ∃ c, 0 ≤ c ∧ ∀ T : ℝ, 0 < T → ∃ G : (Fin s → ℝ) → F,
      (∀ lam : Fin s → ℝ, (∀ i, 0 ≤ lam i) → ∑ i, lam i = 1 → ContinuousAt G lam ∧
        G lam ∈ (outputs Q C fun w => duration w = T) ∧ ‖G lam - ∑ i, lam i • a i‖ ≤ c / T) := by
  choose w p hw _ hp hfix hmean using ha
  choose e he0 he using fun i => cut_error hQ hirr C hM₀ hM (hw i) (hp i) (hfix i)
  refine ⟨∑ i, e i, Finset.sum_nonneg fun i _ => he0 i, fun T hT => ?_⟩
  have hD : ∀ i, 0 < duration (w i) := fun i => duration_pos (hw i)
  let m : Fin s → ℕ := fun i => ⌈T / duration (w i)⌉₊
  have hm : ∀ i, T ≤ m i * duration (w i) := fun i => by
    rw [← div_le_iff₀ (hD i)]; exact Nat.le_ceil _
  let v : Fin s → Word U := fun i => rep (m i) (w i)
  have hv : ∀ i, duration (v i) = m i * duration (w i) := fun i => duration_rep _ _
  let W : (Fin s → ℝ) → Word U := fun lam => blocks v (fun i => T * lam i) (List.finRange s)
  let Φ : (Fin s → ℝ) → (Vec n × F) →L[ℝ] (Vec n × F) := fun lam => augWord Q C 1 (W lam)
  let M' : (Fin s → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun lam => propagator Q (W lam)
  let o : Vec n := Pi.single ⟨0, hn⟩ 1
  have ho : IsProb o := isProb_single _
  let q : (Fin s → ℝ) → Vec n := fun lam => fixedState (M' lam) o
  let G : (Fin s → ℝ) → F := fun lam => T⁻¹ • (Φ lam (q lam, 0)).2
  have hΦ : Continuous Φ := continuous_blocks Q C v (by fun_prop) _
  have hM' : Continuous M' := by
    refine continuous_matrix fun i j => ?_
    have h1 : ∀ lam, M' lam i j = (Φ lam (Pi.single j 1, 0)).1 i := fun lam => by
      simp only [M', Φ, augWord_one_apply, finalState_eq, Matrix.mulVec_single_one]; rfl
    simp only [h1]
    exact (continuous_apply i).comp (continuous_fst.comp (hΦ.clm_apply continuous_const))
  refine ⟨G, fun lam h0 h1 => ?_⟩
  have hlam1 : ∀ i, lam i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have ht0 : ∀ i, 0 ≤ T * lam i := fun i => mul_nonneg hT.le (h0 i)
  have ht1 : ∀ i, T * lam i ≤ duration (v i) := fun i => by
    rw [hv]; exact (mul_le_of_le_one_right hT.le (hlam1 i)).trans (hm i)
  have hdur : duration (W lam) = T := by
    simp only [W]
    rw [duration_blocks v _ ht0 ht1, ← List.ofFn_eq_map, List.sum_ofFn, ← Finset.mul_sum, h1, mul_one]
  have hne : W lam ≠ [] := fun h => by rw [h, duration_nil] at hdur; linarith
  obtain ⟨θ, hθ0, hθ1, hc⟩ := exists_contracts hQ hirr hne
  have hst := isStoch_propagator hQ (W lam)
  obtain ⟨r, ⟨hr, hrfix⟩, -⟩ := existsUnique_periodic hn hQ hirr hne
  have hq : q lam = r := fixedState_eq hst hθ1 hc ho hr (by rw [← finalState_eq]; exact hrfix)
  have hG : G lam = (duration (W lam))⁻¹ • totalOutput Q C (W lam) r := by
    simp only [G, Φ, hq, hdur, augWord_one_apply, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · have hqc : ContinuousAt q lam := continuousAt_fixedState hM' (closing_det_ne_zero hst hθ1 hc ho)
    refine ContinuousAt.const_smul ?_ _
    exact (hΦ.continuousAt.clm_apply (hqc.prodMk continuousAt_const)).snd
  · rw [hG]; exact ⟨W lam, r, hne, hdur, hr, hrfix, rfl⟩
  · have herr : ∀ (l : List (Fin s)) (q : Vec n), IsProb q →
        ‖totalOutput Q C (blocks v (fun i => T * lam i) l) q - (l.map fun i => (T * lam i) • a i).sum‖ ≤
          (l.map e).sum := by
      intro l
      induction l with
      | nil => intro q _; simp [blocks, totalOutput]
      | cons i l ih =>
        intro q hq
        rw [blocks_cons, totalOutput_append, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have h2 := he i (m i) (T * lam i) (ht0 i) (by rw [← hv]; exact ht1 i) q hq
        rw [← hmean i] at h2
        have h3 := ih (finalState Q (cut (v i) (T * lam i)) q) (finalState_prob hQ _ hq)
        have h4 : ∀ A B A' B' : F, A + B - (A' + B') = (A - A') + (B - B') := fun _ _ _ _ => by abel
        rw [h4]
        exact (norm_add_le _ _).trans (add_le_add h2 h3)
    have h2 := herr (List.finRange s) r hr
    rw [← List.ofFn_eq_map, List.sum_ofFn, ← List.ofFn_eq_map, List.sum_ofFn] at h2
    have h3 : G lam - ∑ i, lam i • a i =
        T⁻¹ • (totalOutput Q C (W lam) r - ∑ i, (T * lam i) • a i) := by
      rw [hG, hdur, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT, mul_div_cancel₀ _ hT.ne']
    exact h2

lemma output_norm_le {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (C : U → Vec n →ₗ[ℝ] F) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) {P : Word U → Prop}
    {y : F} (hy : y ∈ outputs Q C P) : ‖y‖ ≤ M := by
  obtain ⟨w, p, hw, -, hp, -, rfl⟩ := hy
  have h := norm_totalOutput_le hQ hM₀ hM w p
  rw [hp.l1, mul_one] at h
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (duration_nonneg w), inv_mul_le_iff₀ (duration_pos hw)]
  linarith

lemma attainable_nonempty (hn : 1 ≤ n) [Nonempty U] {Q : U → Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (C : U → Vec n →ₗ[ℝ] F)
    (T : Ioi (0 : ℝ)) : (outputs Q C fun w => duration w = T).Nonempty := by
  let o : U := Classical.arbitrary U
  obtain ⟨π₀, hπ, hs, -⟩ := stationary_exists hn (hQ o) (hirr o)
  exact ⟨_, static_mem_outputs Q C o hπ hs T (by simp)⟩

lemma region_isCompact {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (C : U → Vec n →ₗ[ℝ] F) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) :
    IsCompact (region Q C) := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure ?_)
  exact (Metric.isBounded_closedBall (x := (0 : F)) (r := M)).subset fun y hy => by
    simpa using output_norm_le hQ C hM₀ hM hy

lemma mixture_mem_region (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) (C : U → Vec n →ₗ[ℝ] F) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) {s : ℕ} (a : Fin s → F) (ha : ∀ i, a i ∈ attainable Q C)
    (lam : Fin s → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) : ∑ i, lam i • a i ∈ region Q C := by
  obtain ⟨c, hc0, hc⟩ := exists_mixture hn hQ hirr C hM₀ hM a ha
  rw [region, Metric.mem_closure_iff]
  intro ε hε
  have hT : 0 < c / ε + 1 := by positivity
  obtain ⟨G, hG⟩ := hc _ hT
  obtain ⟨-, h2, h3⟩ := hG lam h0 h1
  refine ⟨G lam, outputs_mono Q C (fun _ _ => trivial) h2, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine h3.trans_lt ?_
  rw [div_lt_iff₀ hT, mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
  linarith

lemma region_convex (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) (C : U → Vec n →ₗ[ℝ] F) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) : Convex ℝ (region Q C) := by
  intro x hx y hy α β hα hβ hαβ
  have key : ∀ x ∈ attainable Q C, ∀ y ∈ attainable Q C, α • x + β • y ∈ region Q C := by
    intro x hx y hy
    have := mixture_mem_region hn hQ hirr C hM₀ hM ![x, y] (fun i => by fin_cases i <;> assumption)
      ![α, β] (fun i => by fin_cases i <;> assumption) (by simpa using hαβ)
    simpa [Fin.sum_univ_two] using this
  have h1 : ∀ x ∈ attainable Q C, α • x + β • y ∈ region Q C := fun x hx =>
    closure_minimal (t := {y | α • x + β • y ∈ region Q C}) (fun y hy => key x hx y hy)
      (isClosed_closure.preimage (by fun_prop)) hy
  exact closure_minimal (t := {x | α • x + β • y ∈ region Q C}) h1
    (isClosed_closure.preimage (by fun_prop)) hx

theorem theorem_2_3_proof (hn : 1 ≤ n) [Nonempty U] (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (M : ℝ)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) :
    IsCompact (region Q C) ∧ Convex ℝ (region Q C) ∧ (region Q C).Nonempty ∧
      ∀ a ∈ intrinsicInterior ℝ (region Q C), ∃ T₀, 0 < T₀ ∧
        ∀ T, T₀ ≤ T → a ∈ outputs Q C fun w => duration w = T := by
  have hM₀ : 0 ≤ M := by
    have h1 := hM (Classical.arbitrary U) (Pi.single ⟨0, hn⟩ 1)
    rw [(isProb_single _).l1, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hne : (region Q C).Nonempty := by
    obtain ⟨y, hy⟩ := attainable_nonempty hn hQ hirr C ⟨1, one_pos⟩
    exact ⟨y, subset_closure (outputs_mono Q C (fun _ _ => trivial) hy)⟩
  refine ⟨region_isCompact hQ C hM₀ hM, region_convex hn hQ hirr C hM₀ hM, hne, fun a ha => ?_⟩
  -- the direction space and a ball around `a` in the affine hull
  set S := affineSpan ℝ (region Q C) with hS
  set D := S.direction with hDdef
  have haR : a ∈ region Q C := intrinsicInterior_subset ha
  have haS : a ∈ S := subset_affineSpan ℝ _ haR
  obtain ⟨r₀, hr₀, hball⟩ : ∃ r₀ > 0, ∀ z : D, ‖z‖ ≤ r₀ → a + (z : F) ∈ region Q C := by
    obtain ⟨y, hy, hya⟩ := mem_intrinsicInterior.1 ha
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨ε, hε, hsub⟩ := hy
    refine ⟨ε / 2, by positivity, fun z hz => ?_⟩
    have h1 : a + (z : F) ∈ S := by
      rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction z.2 haS
    have h2 : (⟨a + (z : F), h1⟩ : S) ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, hya, dist_eq_norm, add_sub_cancel_left]
      have : ‖(z : F)‖ = ‖z‖ := rfl
      rw [this]; linarith
    exact hsub h2
  -- the points `a`, `a ± ρ bᵢ`
  let d := Module.finrank ℝ D
  let b := Module.finBasis ℝ D
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, ‖b i‖ ≤ B := by
    refine ⟨1 + ∑ i, ‖b i‖, by positivity, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  set ρ := r₀ / B with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρb : ∀ i, ‖ρ • b i‖ ≤ r₀ := fun i => by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    calc ρ * ‖b i‖ ≤ ρ * B := mul_le_mul_of_nonneg_left (hB i) hρ0.le
      _ = r₀ := by rw [hρ]; field_simp
  let ι := Option (Fin d × Bool)
  let σ : Bool → ℝ := fun s => if s then 1 else -1
  let pt : ι → F := fun j => j.elim a fun x => a + ((σ x.2 * ρ) • b x.1 : D)
  have hpt : ∀ j, pt j ∈ region Q C := by
    rintro (_ | ⟨i, s⟩)
    · exact haR
    · refine hball _ ?_
      have : (σ s * ρ) • b i = σ s • (ρ • b i) := by rw [smul_smul]
      rw [this, norm_smul]
      have h1 : ‖σ s‖ = 1 := by cases s <;> simp [σ]
      rw [h1, one_mul]; exact hρb i
  let η : ℝ := 1 / (4 * ((d : ℝ) + 1))
  have hη : 0 < η := by positivity
  let co : D → Fin d → ℝ := fun z i => b.repr z i
  have hco : Continuous co := continuous_pi fun i =>
    ((LinearMap.proj i ∘ₗ b.equivFun.toLinearMap).continuous_of_finiteDimensional)
  let wt : D → ι → ℝ := fun z j => j.elim (1 - 2 * d * η) fun x => η + σ x.2 * co z x.1 / (2 * ρ)
  have hwt_sum : ∀ z, ∑ j, wt z j = 1 := by
    intro z
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [wt, Option.elim, Fintype.sum_bool, σ, ite_true, Bool.false_eq_true, ite_false]
    have : ∀ i, η + 1 * co z i / (2 * ρ) + (η + -1 * co z i / (2 * ρ)) = 2 * η := fun i => by ring
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hwt_pt : ∀ z, ∑ j, wt z j • pt j = a + (z : F) := by
    intro z
    have h1 : ∑ j, wt z j • pt j = a + ∑ j, wt z j • (pt j - a) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwt_sum, one_smul]; abel
    rw [h1]
    congr 1
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [wt, pt, Option.elim, Fintype.sum_bool, σ, ite_true, Bool.false_eq_true, ite_false, sub_self,
      smul_zero, zero_add, add_sub_cancel_left, Submodule.coe_smul, smul_smul, ← add_smul]
    have h2 : ∀ i, (η + 1 * co z i / (2 * ρ)) * (1 * ρ) + (η + -1 * co z i / (2 * ρ)) * (-1 * ρ) = co z i :=
      fun i => by field_simp; ring
    simp only [h2]
    have h3 : ((∑ i, b.repr z i • b i : D) : F) = z := by rw [b.sum_repr]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h3
  -- a radius on which all weights are nonnegative
  obtain ⟨r₁, hr₁, hwt_nonneg⟩ : ∃ r₁ > 0, ∀ z : D, ‖z‖ ≤ r₁ → ∀ j, 0 ≤ wt z j := by
    have h1 : ∀ i, ∀ᶠ z in 𝓝 (0 : D), |co z i| < 2 * ρ * η := by
      intro i
      have h2 : Continuous fun z => |co z i| := ((continuous_apply i).comp hco).abs
      have h3 : |co 0 i| < 2 * ρ * η := by simp [co]; positivity
      exact h2.continuousAt.eventually (gt_mem_nhds h3)
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h1)
    refine ⟨ε / 2, by positivity, fun z hz => ?_⟩
    have hz' : z ∈ Metric.ball (0 : D) ε := by rw [mem_ball_zero_iff]; linarith
    rintro (_ | ⟨i, s⟩)
    · change 0 ≤ 1 - 2 * d * η
      have : 2 * (d : ℝ) * η = d / (2 * (d + 1)) := by simp only [η]; field_simp; ring
      rw [this, sub_nonneg, div_le_one (by positivity)]
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    · change 0 ≤ η + σ s * co z i / (2 * ρ)
      have h2 := hsub z hz' i
      have h3 : |σ s * co z i / (2 * ρ)| ≤ η := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * ρ), div_le_iff₀ (by positivity)]
        have h4 : |σ s| = 1 := by cases s <;> simp [σ]
        rw [h4, one_mul]; linarith
      linarith [neg_abs_le (σ s * co z i / (2 * ρ))]
  -- approximate the points by attainable ones
  have happ : ∀ j, ∃ y ∈ attainable Q C, ‖y - pt j‖ ≤ r₁ / 4 := by
    intro j
    obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.1 (hpt j) (r₁ / 4) (by positivity)
    exact ⟨y, hy, by rw [← dist_eq_norm, dist_comm]; exact h.le⟩
  choose y hy hyd using happ
  let E := Fintype.equivFin ι
  obtain ⟨c, hc0, hc⟩ := exists_mixture hn hQ hirr C hM₀ hM (fun i => y (E.symm i)) (fun i => hy _)
  refine ⟨4 * c / r₁ + 1, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨G, hG⟩ := hc T hT0
  let L : D → Fin (Fintype.card ι) → ℝ := fun z i => wt z (E.symm i)
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    change Continuous fun z => wt z (E.symm i)
    rcases E.symm i with _ | ⟨k, s⟩
    · exact continuous_const
    · exact continuous_const.add (((continuous_const.mul ((continuous_apply k).comp hco))).div_const _)
  have hL0 : ∀ z : D, ‖z‖ ≤ r₁ → ∀ i, 0 ≤ L z i := fun z hz i => hwt_nonneg z hz _
  have hL1 : ∀ z, ∑ i, L z i = 1 := fun z => by
    rw [← hwt_sum z]; exact Equiv.sum_comp E.symm (wt z)
  have hdist : ∀ z : D, ‖z‖ ≤ r₁ → ‖G (L z) - (a + (z : F))‖ ≤ r₁ / 2 := by
    intro z hz
    have h1 := (hG (L z) (hL0 z hz) (hL1 z)).2.2
    have h2 : ∑ i, L z i • y (E.symm i) = ∑ j, wt z j • y j :=
      Equiv.sum_comp E.symm fun j => wt z j • y j
    rw [h2] at h1
    have h3 : ‖∑ j, wt z j • y j - (a + (z : F))‖ ≤ r₁ / 4 := by
      rw [← hwt_pt z, ← Finset.sum_sub_distrib]
      calc ‖∑ j, (wt z j • y j - wt z j • pt j)‖ ≤ ∑ j, wt z j * (r₁ / 4) := by
            refine norm_sum_le_of_le _ fun j _ => ?_
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hwt_nonneg z hz j)]
            exact mul_le_mul_of_nonneg_left (hyd j) (hwt_nonneg z hz j)
        _ = r₁ / 4 := by rw [← Finset.sum_mul, hwt_sum, one_mul]
    have h4 : c / T ≤ r₁ / 4 := by
      rw [div_le_iff₀ hT0]
      have h5 : 4 * c / r₁ ≤ T := by linarith
      rw [div_le_iff₀ hr₁] at h5; linarith
    calc ‖G (L z) - (a + (z : F))‖ = ‖(G (L z) - ∑ j, wt z j • y j) +
          (∑ j, wt z j • y j - (a + (z : F)))‖ := by congr 1; abel
      _ ≤ c / T + r₁ / 4 := (norm_add_le _ _).trans (add_le_add h1 h3)
      _ ≤ r₁ / 2 := by linarith
  -- the map of the ball in the direction space
  have hGS : ∀ z : D, ‖z‖ ≤ r₁ → G (L z) - a ∈ D := by
    intro z hz
    have h1 := (hG (L z) (hL0 z hz) (hL1 z)).2.1
    have h2 : G (L z) ∈ S := subset_affineSpan ℝ _
      (subset_closure (outputs_mono Q C (fun _ _ => trivial) h1))
    exact AffineSubspace.vsub_mem_direction h2 haS
  classical
  let f : D → D := fun z => if hz : ‖z‖ ≤ r₁ then ⟨G (L z) - a, hGS z hz⟩ else 0
  have hf : ∀ z : D, ‖z‖ ≤ r₁ → ((f z : D) : F) = G (L z) - a := fun z hz => by simp only [f, dite_eq_left hz]
  obtain ⟨z, hz, hfz⟩ := exists_eq_center (a := (0 : D)) hr₁ (F := f) (by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [ContinuousWithinAt, tendsto_subtype_rng]
    rw [hf z hz]
    have h1 : ContinuousAt (fun z => G (L z) - a) z :=
      ((hG (L z) (hL0 z hz) (hL1 z)).1.comp hLc.continuousAt).sub continuousAt_const
    refine h1.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hf x (by simpa using hx)).symm) (by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 : ‖f z - z‖ = ‖G (L z) - (a + (z : F))‖ := by
      change ‖((f z - z : D) : F)‖ = _
      rw [Submodule.coe_sub, hf z hz]; congr 1; abel
    rw [h1]; exact hdist z hz)
  rw [mem_closedBall_zero_iff] at hz
  have h1 : G (L z) = a := by
    have h2 := hf z hz
    rw [hfz] at h2
    exact (sub_eq_zero.1 h2.symm)
  rw [← h1]
  exact (hG (L z) (hL0 z hz) (hL1 z)).2.1

end NoPumping
