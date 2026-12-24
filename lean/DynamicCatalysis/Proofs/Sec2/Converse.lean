-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Augmented

/-! # Theorem 2.1: the affine hull of the periodic outputs -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A linear map is the sum over its values at the unit vectors. -/
lemma map_sum_smul_single {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (L : Vec n →ₗ[ℝ] F)
    (q : Vec n) : L q = ∑ j, q j • L (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_univ' q]
  simp only [map_sum, map_smul]

/-! ## Periodic states, stationary states, the Poisson equation -/

theorem periodic_state_proof (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (w : Word U) (hw : w ≠ []) :
    (∃! p, IsProb p ∧ finalState Q w p = p) ∧
      ∀ p, IsProb p → finalState Q w p = p → ∀ i, 0 < p i := by
  refine ⟨existsUnique_periodic hn hQ hirr hw, fun p hp h i => ?_⟩
  rw [← h, finalState_eq]
  simp only [mulVec, dotProduct]
  have hex : ∃ j, 0 < p j := by
    by_contra hcon
    push Not at hcon
    have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => hcon j
    rw [hp.2] at this; linarith
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun k _ => mul_nonneg (propagator_pos hQ hirr hw i k).le (hp.1 k))
    ⟨j, Finset.mem_univ j, mul_pos (propagator_pos hQ hirr hw i j) hj⟩

lemma flow_of_stationary {A : Matrix (Fin n) (Fin n) ℝ} {p : Vec n} (h : A *ᵥ p = 0) (t : ℝ) :
    flow A t p = p :=
  (eq_flow_of_hasDerivAt A (fun _ => p) (fun t => by rw [h]; exact hasDerivAt_const t p) t).symm

/-- Stationary probabilities of an irreducible generator exist, are unique and positive, and mass-zero
stationary vectors vanish. -/
lemma stationary_exists (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A)
    (hirr : IsIrreducible A) : ∃ p, IsProb p ∧ A *ᵥ p = 0 ∧ ∀ i, 0 < p i := by
  let Q : Unit → Matrix (Fin n) (Fin n) ℝ := fun _ => A
  have hs := periodic_state_proof hn Q (fun _ => hA) (fun _ => hirr) [((), ⟨1, one_pos⟩)] (by simp)
  obtain ⟨p, ⟨hp, hfix⟩, huniq⟩ := hs.1
  have hfix1 : flow A 1 p = p := hfix
  have hall : ∀ t : ℝ, 0 ≤ t → flow A t p = p := fun t ht => huniq _ ⟨hA.flow_prob ht hp, by
    change flow A 1 (flow A t p) = flow A t p
    rw [← flow_add, add_comm, flow_add, hfix1]⟩
  refine ⟨p, hp, ?_, hs.2 p hp hfix⟩
  have hd := (hasDerivAt_flow A p 0).hasDerivWithinAt (s := Ici 0)
  rw [flow_zero] at hd
  have hd2 : HasDerivWithinAt (fun s => flow A s p) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) p).congr (fun t ht => hall t ht) (hall 0 le_rfl)
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd hd2

lemma eq_zero_of_kernel {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A)
    (hirr : IsIrreducible A) {v : Vec n} (hv : A *ᵥ v = 0) (hs : ∑ i, v i = 0) : v = 0 := by
  obtain ⟨θ, h0, h1, h⟩ := exists_contracts (Q := fun _ : Unit => A) (fun _ => hA) (fun _ => hirr)
    (w := [((), ⟨1, one_pos⟩)]) (by simp)
  refine h.unique h1 (by simpa using hs) ?_ (mulVec_zero _)
  rw [← finalState_eq]
  exact flow_of_stationary hv 1

theorem reference_state_proof (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsGenerator A)
    (hirr : IsIrreducible A) (C₀ : Vec n →ₗ[ℝ] F) :
    ∃ π₀, IsProb π₀ ∧ A *ᵥ π₀ = 0 ∧ (∀ i, 0 < π₀ i) ∧ (∀ p, IsProb p → A *ᵥ p = 0 → p = π₀) ∧
      ∃! H : Vec n →ₗ[ℝ] F, IsPoisson A C₀ π₀ H := by
  obtain ⟨π₀, hp, hs, hpos⟩ := stationary_exists hn hA hirr
  refine ⟨π₀, hp, hs, hpos, fun p hp' hs' => ?_, ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_kernel hA hirr ?_ (hp'.sub_sum hp))
    rw [mulVec_sub, hs, hs', sub_zero]
  · let S : Vec n →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hS : ∀ v, S v = ∑ i, v i := fun v => by simp [S]
    let G : Vec n →ₗ[ℝ] Vec n := Matrix.mulVecLin A + S.smulRight π₀
    have hG : ∀ v, G v = A *ᵥ v + (∑ i, v i) • π₀ := fun v => by simp [G, hS]
    have hinj : Function.Injective G := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      rw [hG] at hv
      have h1 : ∑ i, v i = 0 := by
        have := congrArg (fun x : Vec n => ∑ i, x i) hv
        simpa [Finset.sum_add_distrib, hA.sum_mulVec, ← Finset.mul_sum, hp.2] using this
      rw [h1, zero_smul, add_zero] at hv
      exact eq_zero_of_kernel hA hirr hv h1
    let e := LinearEquiv.ofInjectiveEndo G hinj
    have he : ∀ v, e.symm (G v) = v := fun v => e.symm_apply_apply v
    let D : Vec n →ₗ[ℝ] F := C₀ - S.smulRight (C₀ π₀)
    have hD : ∀ v, D v = C₀ v - (∑ i, v i) • C₀ π₀ := fun v => by simp [D, hS]
    have hGπ : G π₀ = π₀ := by rw [hG, hs, hp.2, one_smul, zero_add]
    have hDπ : D π₀ = 0 := by rw [hD, hp.2, one_smul, sub_self]
    have hA' : ∀ v, G (v - (∑ i, v i) • π₀) = A *ᵥ v := fun v => by
      rw [map_sub, map_smul, hGπ, hG]; simp
    refine ⟨D ∘ₗ e.symm.toLinearMap, ⟨fun v => ?_, ?_⟩, fun H' hH' => ?_⟩
    · have : D (e.symm (A *ᵥ v)) = D v := by
        rw [← hA' v, he, map_sub, map_smul, hDπ, smul_zero, sub_zero]
      simpa [hD] using this
    · have : D (e.symm π₀) = 0 := by
        conv_lhs => rw [← hGπ]
        rw [he, hDπ]
      simpa using this
    · refine LinearMap.ext fun x => ?_
      have hx : G (e.symm x) = x := e.apply_symm_apply x
      have h1 : H' x = D (e.symm x) := by
        conv_lhs => rw [← hx]
        rw [hG, map_add, map_smul, hH'.1, hH'.2, smul_zero, add_zero, hD]
      simpa using h1

/-! ## The residual outputs -/

/-- `R_u v = C_u v - (1ᵀ v) c₀ - H Q_u v` as a linear map. -/
noncomputable def resid (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (c₀ : F)
    (H : Vec n →ₗ[ℝ] F) (u : U) : Vec n →ₗ[ℝ] F :=
  C u - (∑ i, LinearMap.proj i : Vec n →ₗ[ℝ] ℝ).smulRight c₀ - H ∘ₗ Matrix.mulVecLin (Q u)

omit [FiniteDimensional ℝ F] in
lemma resid_apply (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (c₀ : F)
    (H : Vec n →ₗ[ℝ] F) (u : U) (v : Vec n) :
    resid Q C c₀ H u v = C u v - (∑ i, v i) • c₀ - H (Q u *ᵥ v) := by simp [resid]

lemma totalOutput_resid {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (C : U → Vec n →ₗ[ℝ] F) (c₀ : F) (H : Vec n →ₗ[ℝ] F) (w : Word U) (p : Vec n) :
    totalOutput Q C w p = totalOutput Q (resid Q C c₀ H) w p + (duration w * ∑ i, p i) • c₀ +
      (H (finalState Q w p) - H p) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  induction w generalizing p with
  | nil => simp [totalOutput, finalState]
  | cons a w ih =>
    have hR := (continuous_comp_flow (Q a.1) (resid Q C c₀ H a.1) p).intervalIntegrable
      (μ := volume) 0 (a.2 : ℝ)
    have hder : ∀ t, HasDerivAt (fun s => H (flow (Q a.1) s p)) (H (Q a.1 *ᵥ flow (Q a.1) t p)) t :=
      fun t => H.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flow (Q a.1) p t)
    have hcont : Continuous fun s => H (Q a.1 *ᵥ flow (Q a.1) s p) :=
      (continuous_output H).comp ((Matrix.mulVecLin (Q a.1)).continuous_of_finiteDimensional.comp
        (continuous_flow (Q a.1) p))
    have hH := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (a.2 : ℝ))
      (fun t _ => hder t) (hcont.intervalIntegrable _ _)
    have hpt : ∀ s, C a.1 (flow (Q a.1) s p) = resid Q C c₀ H a.1 (flow (Q a.1) s p) +
        ((∑ i, p i) • c₀ + H (Q a.1 *ᵥ flow (Q a.1) s p)) := by
      intro s
      rw [resid_apply, sum_flow (hQ a.1).column_sum]; abel
    have h1 : ∫ s in (0 : ℝ)..a.2, C a.1 (flow (Q a.1) s p) =
        (∫ s in (0 : ℝ)..a.2, resid Q C c₀ H a.1 (flow (Q a.1) s p)) +
          (((a.2 : ℝ) * ∑ i, p i) • c₀ + (H (flow (Q a.1) a.2 p) - H p)) := by
      have hS : IntervalIntegrable (fun s => (∑ i, p i) • c₀ + H (Q a.1 *ᵥ flow (Q a.1) s p)) volume
          0 (a.2 : ℝ) := (continuous_const.add hcont).intervalIntegrable _ _
      have hK : IntervalIntegrable (fun _ : ℝ => (∑ i, p i) • c₀) volume 0 (a.2 : ℝ) :=
        continuous_const.intervalIntegrable _ _
      simp only [hpt]
      rw [intervalIntegral.integral_add hR hS,
        intervalIntegral.integral_add hK (hcont.intervalIntegrable _ _), hH, flow_zero,
        intervalIntegral.integral_const, sub_zero, smul_smul]
    rw [totalOutput, totalOutput, finalState, duration_cons, ih, h1, sum_flow (hQ a.1).column_sum,
      add_mul, add_smul]
    abel

/-! ## The reachable subspace -/

lemma mem_reachable_self (Q : U → Matrix (Fin n) (Fin n) ℝ) (π₀ : Vec n) : π₀ ∈ reachable Q π₀ :=
  Submodule.mem_sInf.2 fun _ h => h.1

lemma reachable_invariant (Q : U → Matrix (Fin n) (Fin n) ℝ) {π₀ v : Vec n}
    (hv : v ∈ reachable Q π₀) (u : U) : Q u *ᵥ v ∈ reachable Q π₀ :=
  Submodule.mem_sInf.2 fun V h => h.2 u v (Submodule.mem_sInf.1 hv V h)

lemma reachable_le (Q : U → Matrix (Fin n) (Fin n) ℝ) {π₀ : Vec n} {V : Submodule ℝ (Vec n)}
    (h₀ : π₀ ∈ V) (h : ∀ u, ∀ v ∈ V, Q u *ᵥ v ∈ V) : reachable Q π₀ ≤ V := sInf_le ⟨h₀, h⟩

/-- The flow stays in an invariant subspace. -/
lemma flow_mem {A : Matrix (Fin n) (Fin n) ℝ} {V : Submodule ℝ (Vec n)} (h : ∀ v ∈ V, A *ᵥ v ∈ V)
    {v : Vec n} (hv : v ∈ V) (t : ℝ) : flow A t v ∈ V := by
  let B : V →L[ℝ] V := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin A).restrict h)
  let g : ℝ → Vec n := fun t => ((opFlow B ⟨v, hv⟩ t : V) : Vec n)
  have hg : ∀ t, HasDerivAt g (A *ᵥ g t) t := fun t =>
    V.subtypeL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_opFlow B ⟨v, hv⟩ t)
  have h0 : g 0 = v := by simp only [g, opFlow_zero]
  have := eq_flow_of_hasDerivAt A g hg t
  rw [h0] at this
  rw [← this]
  exact (opFlow B ⟨v, hv⟩ t).2

lemma finalState_mem (Q : U → Matrix (Fin n) (Fin n) ℝ) {V : Submodule ℝ (Vec n)}
    (h : ∀ u, ∀ v ∈ V, Q u *ᵥ v ∈ V) (w : Word U) {v : Vec n} (hv : v ∈ V) : finalState Q w v ∈ V := by
  induction w generalizing v with
  | nil => exact hv
  | cons a w ih => exact ih (flow_mem (h a.1) hv _)

lemma integral_mem_submodule (W : Submodule ℝ F) {f : ℝ → F} (hf : Continuous f) (h : ∀ s, f s ∈ W)
    (a b : ℝ) : ∫ s in a..b, f s ∈ W := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have h1 := (LinearMap.toContinuousLinearMap φ).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) a b)
  have h2 : ∀ s, (LinearMap.toContinuousLinearMap φ) (f s) = 0 := fun s =>
    (Submodule.mem_dualAnnihilator φ).1 hφ _ (h s)
  simp only [h2, intervalIntegral.integral_zero] at h1
  exact h1.symm

omit [FiniteDimensional ℝ F] in
lemma resid_mem (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (c₀ : F)
    (H : Vec n →ₗ[ℝ] F) {V : Submodule ℝ (Vec n)} {v : Vec n} (hv : v ∈ V) (u : U) :
    resid Q C c₀ H u v ∈ residualSpan Q C c₀ H V :=
  Submodule.subset_span ⟨u, v, hv, resid_apply Q C c₀ H u v⟩

lemma totalOutput_resid_mem (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (c₀ : F)
    (H : Vec n →ₗ[ℝ] F) {V : Submodule ℝ (Vec n)} (h : ∀ u, ∀ v ∈ V, Q u *ᵥ v ∈ V) (w : Word U)
    {p : Vec n} (hp : p ∈ V) :
    totalOutput Q (resid Q C c₀ H) w p ∈ residualSpan Q C c₀ H V := by
  induction w generalizing p with
  | nil => exact Submodule.zero_mem _
  | cons a w ih =>
    exact Submodule.add_mem _ (integral_mem_submodule _ (continuous_comp_flow _ _ _)
      (fun s => resid_mem Q C c₀ H (flow_mem (h a.1) hp s) a.1) _ _) (ih (flow_mem (h a.1) hp _))

/-- Powers of a contracting stochastic matrix converge to its fixed probability. -/
lemma tendsto_pow_fixed {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ < 1) (h : Contracts M θ) {p q : Vec n} (hp : IsProb p) (hfix : M *ᵥ p = p) (hq : IsProb q) :
    Tendsto (fun k => M ^ k *ᵥ q) atTop (𝓝 p) := by
  have hpow : ∀ k, M ^ k *ᵥ p = p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, hfix]
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const (l1 (q - p)))
  have h3 : (M ^ k *ᵥ q) i - p i = (M ^ k *ᵥ (q - p)) i := by
    rw [mulVec_sub, hpow]; rfl
  rw [Real.dist_eq, h3]
  exact (abs_le_l1 _ i).trans (h.pow hM hθ₀ k _ (hq.sub_sum hp))

lemma periodic_mem {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) {V : Submodule ℝ (Vec n)} (hV : ∀ u, ∀ v ∈ V, Q u *ᵥ v ∈ V)
    {π₀ : Vec n} (hπ : IsProb π₀) (hπV : π₀ ∈ V) {w : Word U} (hw : w ≠ []) {p : Vec n}
    (hp : IsProb p) (hfix : finalState Q w p = p) : p ∈ V := by
  obtain ⟨θ, h0, h1, h⟩ := exists_contracts hQ hirr hw
  rw [finalState_eq] at hfix
  refine V.closed_of_finiteDimensional.mem_of_tendsto
    (tendsto_pow_fixed (isStoch_propagator hQ w) h0 h1 h hp hfix hπ) (Eventually.of_forall fun k => ?_)
  rw [SetLike.mem_coe, ← propagator_rep, ← finalState_eq]
  exact finalState_mem Q hV _ hπV

/-! ## The easy inclusion -/

/-- For any `c₀` and `H`: the mean output of a periodic word minus `c₀` is the mean residual output. -/
lemma mean_sub {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (C : U → Vec n →ₗ[ℝ] F) (c₀ : F) (H : Vec n →ₗ[ℝ] F) {w : Word U} (hw : w ≠ []) {p : Vec n}
    (hp : IsProb p) (hfix : finalState Q w p = p) :
    (duration w)⁻¹ • totalOutput Q C w p - c₀ =
      (duration w)⁻¹ • totalOutput Q (resid Q C c₀ H) w p := by
  rw [totalOutput_resid hQ C c₀ H, hfix, sub_self, add_zero, hp.2, mul_one, smul_add, smul_smul,
    inv_mul_cancel₀ (duration_pos hw).ne', one_smul, add_sub_cancel_right]

lemma outputs_subset_hull {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (hirr : ∀ u, IsIrreducible (Q u)) (C : U → Vec n →ₗ[ℝ] F) (c₀ : F) (H : Vec n →ₗ[ℝ] F)
    {π₀ : Vec n} (hπ : IsProb π₀) (P : Word U → Prop) {y : F} (hy : y ∈ outputs Q C P) :
    y - c₀ ∈ residualSpan Q C c₀ H (reachable Q π₀) := by
  obtain ⟨w, p, hw, -, hp, hfix, rfl⟩ := hy
  rw [mean_sub hQ C c₀ H hw hp hfix]
  exact Submodule.smul_mem _ _ (totalOutput_resid_mem Q C c₀ H (fun u v hv => reachable_invariant Q hv u)
    w (periodic_mem hQ hirr (fun u v hv => reachable_invariant Q hv u) hπ (mem_reachable_self Q π₀) hw
      hp hfix))

lemma static_mem_outputs (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (o : U)
    {π₀ : Vec n} (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) (T : Ioi (0 : ℝ)) {P : Word U → Prop}
    (hP : P [(o, T)]) : C o π₀ ∈ outputs Q C P := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine ⟨[(o, T)], π₀, by simp, hP, hπ, flow_of_stationary hstat _, ?_⟩
  have hT : (T : ℝ) ≠ 0 := T.2.ne'
  simp [totalOutput, flow_of_stationary hstat, smul_smul, hT]

/-- A set between `c₀` and `c₀ + W` whose annihilators annihilate `W` has the affine hull `c₀ + W`. -/
lemma affineSpan_eq_of_annihilator {S : Set F} {c₀ : F} {W : Submodule ℝ F} (hc : c₀ ∈ S)
    (hS : ∀ y ∈ S, y - c₀ ∈ W)
    (h : ∀ ℓ : F →ₗ[ℝ] ℝ, (∀ y ∈ S, ℓ (y - c₀) = 0) → ∀ x ∈ W, ℓ x = 0) :
    (affineSpan ℝ S : Set F) = {y | y - c₀ ∈ W} := by
  have hW : W ≤ vectorSpan ℝ S := by
    intro x hx
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    refine h φ (fun y hy => ?_) x hx
    exact (Submodule.mem_dualAnnihilator φ).1 hφ _ (vsub_mem_vectorSpan ℝ hy hc)
  ext y
  constructor
  · intro hy
    have h1 : affineSpan ℝ S ≤ AffineSubspace.mk' c₀ W := by
      rw [affineSpan_le]
      intro z hz
      exact (AffineSubspace.mem_mk').2 (hS z hz)
    exact (AffineSubspace.mem_mk').1 (h1 hy)
  · intro hy
    have h1 := AffineSubspace.vadd_mem_of_mem_direction (s := affineSpan ℝ S)
      (by rw [direction_affineSpan]; exact hW hy) (subset_affineSpan ℝ S hc)
    simpa using h1

/-! ## Words with at most `r + 1` holds -/

lemma eq_zero_of_integral {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t, 0 < t → ∫ s in (0 : ℝ)..t, f s = 0) : f 0 = 0 := by
  have hd := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 0)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).hasDerivWithinAt (s := Ici 0)
  have hd2 : HasDerivWithinAt (fun t => ∫ s in (0 : ℝ)..t, f s) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr (fun t ht => ?_) (by simp)
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with h0 | h0
    · rw [← h0]; simp
    · exact h t h0
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd hd2

lemma flow_nat (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (p : Vec n) :
    flow A k p = NormedSpace.exp ((1 : ℝ) • A) ^ k *ᵥ p := by
  induction k generalizing p with
  | zero => simp [flow_zero]
  | succ k ih =>
    rw [Nat.cast_succ, flow_add, ih, pow_succ, ← mulVec_mulVec]; rfl

/-- The states that words of at most `k` holds reach from `π₀`, and their span. -/
def stage (Q : U → Matrix (Fin n) (Fin n) ℝ) (π₀ : Vec n) (k : ℕ) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ {v | ∃ w : Word U, w.length ≤ k ∧ v = finalState Q w π₀}

lemma stage_flow_mem (Q : U → Matrix (Fin n) (Fin n) ℝ) (π₀ : Vec n) (k : ℕ) (u : U) {t : ℝ} (ht : 0 < t)
    {v : Vec n} (hv : v ∈ stage Q π₀ k) : flow (Q u) t v ∈ stage Q π₀ (k + 1) := by
  have h : stage Q π₀ k ≤ (stage Q π₀ (k + 1)).comap
      (Matrix.mulVecLin (NormedSpace.exp (t • Q u))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ⟨w ++ [(u, ⟨t, ht⟩)], by simp [hw], ?_⟩
    rw [finalState_append]; rfl
  exact h hv

lemma stage_eq (Q : U → Matrix (Fin n) (Fin n) ℝ) {π₀ : Vec n} (hπ : π₀ ≠ 0) (k : ℕ) :
    stage Q π₀ k = reachable Q π₀ ∨ k + 1 ≤ Module.finrank ℝ (stage Q π₀ k) := by
  have hself : ∀ k, π₀ ∈ stage Q π₀ k := fun k => Submodule.subset_span ⟨[], by simp, rfl⟩
  have hle : ∀ k, stage Q π₀ k ≤ reachable Q π₀ := fun k => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, -, rfl⟩
    exact finalState_mem Q (fun u v hv => reachable_invariant Q hv u) w (mem_reachable_self Q π₀)
  have hmono : ∀ k, stage Q π₀ k ≤ stage Q π₀ (k + 1) := fun k =>
    Submodule.span_mono fun v ⟨w, hw, h⟩ => ⟨w, by omega, h⟩
  have hstop : ∀ k, stage Q π₀ k = stage Q π₀ (k + 1) → stage Q π₀ k = reachable Q π₀ := by
    intro k hk
    refine le_antisymm (hle k) (reachable_le Q (hself k) fun u v hv => ?_)
    have hflow : ∀ t, 0 < t → flow (Q u) t v ∈ stage Q π₀ k := fun t ht => by
      rw [hk]; exact stage_flow_mem Q π₀ k u ht hv
    have hd := (hasDerivAt_flow (Q u) v 0).hasDerivWithinAt (s := Ioi 0)
    rw [flow_zero] at hd
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
    refine (stage Q π₀ k).closed_of_finiteDimensional.mem_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_module, flow_zero]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hflow t ht) hv)
  induction k with
  | zero =>
    right
    rw [zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    exact hπ ((Submodule.mem_bot ℝ).1 (h ▸ hself 0))
  | succ k ih =>
    rcases ih with h | h
    · left; exact le_antisymm (hle _) (h ▸ hmono k)
    · by_cases hk : stage Q π₀ k = stage Q π₀ (k + 1)
      · left; rw [← hk]; exact hstop k hk
      · right
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hmono k) hk)
        omega

/-- The converse with at most `r + 1` holds. -/
lemma annihilator_short (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (o : U) {π₀ : Vec n}
    (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) {H : Vec n →ₗ[ℝ] F} (hH : IsPoisson (Q o) (C o) π₀ H)
    (ℓ : F →ₗ[ℝ] ℝ) (h : ∀ y ∈ outputs Q C fun w => w.length ≤ Module.finrank ℝ (reachable Q π₀) + 1,
      ℓ (y - C o π₀) = 0) :
    ∀ x ∈ residualSpan Q C (C o π₀) H (reachable Q π₀), ℓ x = 0 := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  set r := Module.finrank ℝ (reachable Q π₀) with hr
  set R := resid Q C (C o π₀) H with hRdef
  have hRo : ∀ v, R o v = 0 := fun v => by rw [hRdef, resid_apply, hH.1]; abel
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hπ0 : π₀ ≠ 0 := fun h0 => by have := hπ.2; rw [h0] at this; simp at this
  -- first step: close a word of at most `r` holds with a long hold at `o`
  have step1 : ∀ w : Word U, w.length ≤ r → ℓ (totalOutput Q R w π₀) = 0 := by
    intro w hw
    have hex : ∀ k : ℕ, ∃ p, IsProb p ∧ finalState Q (w ++ [(o, ⟨(k : ℝ) + 1, by
        simp only [mem_Ioi]; positivity⟩)]) p = p := fun k =>
      (existsUnique_periodic hn hQ hirr (by simp)).exists
    choose p hp hfix using hex
    have hzero : ∀ k, ℓ (totalOutput Q R w (p k)) = 0 := by
      intro k
      set w' : Word U := w ++ [(o, ⟨(k : ℝ) + 1, by simp only [mem_Ioi]; positivity⟩)] with hw'
      have hne : w' ≠ [] := by simp [hw']
      have h1 := h _ ⟨w', p k, hne, by simp [hw']; omega, hp k, hfix k, rfl⟩
      rw [mean_sub hQ C (C o π₀) H hne (hp k) (hfix k), map_smul, smul_eq_mul, mul_eq_zero] at h1
      have h2 := h1.resolve_left (inv_ne_zero (duration_pos hne).ne')
      have h3 : ∀ q, totalOutput Q R [(o, (⟨(k : ℝ) + 1, by simp only [mem_Ioi]; positivity⟩ :
          Ioi (0 : ℝ)))] q = 0 := fun q => by
        change (∫ s in (0 : ℝ)..((k : ℝ) + 1), R o (flow (Q o) s q)) + 0 = 0
        simp only [hRo, intervalIntegral.integral_zero, add_zero]
      rw [hw', totalOutput_append, h3, add_zero] at h2
      exact h2
    obtain ⟨θ, h0, h1, hc⟩ := (((hQ o).isStoch zero_le_one)).exists_contracts
      ((hQ o).exp_pos (hirr o) one_pos)
    have hlim : Tendsto p atTop (𝓝 π₀) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (g := fun k => θ ^ (k + 1) * 2)
        (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_add_atTop_nat 1)).mul_const 2)
      set q := finalState Q w (p k) with hq
      have hqp : IsProb q := finalState_prob hQ w (hp k)
      have h3 : p k = NormedSpace.exp ((1 : ℝ) • Q o) ^ (k + 1) *ᵥ q := by
        have h4 := hfix k
        rw [finalState_append] at h4
        have h5 : flow (Q o) ((k : ℝ) + 1) q = p k := h4
        rw [← h5, ← flow_nat]; push_cast; rfl
      have h6 : π₀ = NormedSpace.exp ((1 : ℝ) • Q o) ^ (k + 1) *ᵥ π₀ := by
        rw [← flow_nat, flow_of_stationary hstat]
      have h7 : p k i - π₀ i = (NormedSpace.exp ((1 : ℝ) • Q o) ^ (k + 1) *ᵥ (q - π₀)) i := by
        rw [mulVec_sub, ← h3, ← h6]; rfl
      rw [Real.dist_eq, h7]
      refine (abs_le_l1 _ i).trans ((hc.pow ((hQ o).isStoch zero_le_one) h0 (k + 1) _
        (hqp.sub_sum hπ)).trans ?_)
      exact mul_le_mul_of_nonneg_left (hqp.l1_sub_le hπ) (pow_nonneg h0 _)
    have hcont : Continuous fun v => ℓ (totalOutput Q R w v) := by
      simp only [totalOutput_eq]
      exact hℓ.comp (wordOutput Q R w).continuous_of_finiteDimensional
    have h2 := (hcont.tendsto π₀).comp hlim
    simp only [Function.comp_def, hzero] at h2
    exact (tendsto_nhds_unique h2 tendsto_const_nhds)
  -- second step: differentiate in the last hold
  have step2 : ∀ w : Word U, w.length + 1 ≤ r → ∀ u, ℓ (R u (finalState Q w π₀)) = 0 := by
    intro w hw u
    have hc : Continuous fun s => ℓ (R u (flow (Q u) s (finalState Q w π₀))) :=
      hℓ.comp (continuous_comp_flow _ _ _)
    have := eq_zero_of_integral hc fun t ht => by
      have h1 := step1 (w ++ [(u, ⟨t, ht⟩)]) (by simp; omega)
      rw [totalOutput_append, map_add, step1 w (by omega), zero_add] at h1
      have h2 := (LinearMap.toContinuousLinearMap ℓ).intervalIntegral_comp_comm
        ((continuous_comp_flow (Q u) (R u) (finalState Q w π₀)).intervalIntegrable (μ := volume) 0 t)
      refine h2.trans ?_
      simpa [totalOutput] using h1
    simpa [flow_zero] using this
  -- third step: these states span `V`
  have hr1 : 1 ≤ r := by
    rw [hr, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h0
    exact hπ0 ((Submodule.mem_bot ℝ).1 (h0 ▸ mem_reachable_self Q π₀))
  have hstage : stage Q π₀ (r - 1) = reachable Q π₀ := by
    rcases stage_eq Q hπ0 (r - 1) with h1 | h1
    · exact h1
    · refine Submodule.eq_of_le_of_finrank_le ?_ (by omega)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, -, rfl⟩
      exact finalState_mem Q (fun u v hv => reachable_invariant Q hv u) w (mem_reachable_self Q π₀)
  intro x hx
  have hker : residualSpan Q C (C o π₀) H (reachable Q π₀) ≤ LinearMap.ker ℓ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, v, hv, rfl⟩
    rw [← hstage] at hv
    have h1 : stage Q π₀ (r - 1) ≤ LinearMap.ker (ℓ ∘ₗ R u) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      exact step2 w (by omega) u
    have h2 : ℓ (R u v) = 0 := h1 hv
    rw [hRdef, resid_apply] at h2
    exact h2
  exact hker hx

/-! ## A prescribed period -/

/-- A functional that annihilates the outputs of period `T` annihilates all of them. -/
lemma annihilator_period (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (c₀ : F) (T : ℝ)
    (hT : 0 < T) (ℓ : F →ₗ[ℝ] ℝ) (h : ∀ y ∈ outputs Q C fun w => duration w = T, ℓ (y - c₀) = 0) :
    ∀ y ∈ attainable Q C, ℓ (y - c₀) = 0 := by
  rintro _ ⟨w, p, hw, -, hp, hfix, rfl⟩
  set R := resid Q C c₀ 0 with hRdef
  have hD := duration_pos hw
  rw [mean_sub hQ C c₀ 0 hw hp hfix, map_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  let e : Vec n := Pi.single ⟨0, hn⟩ 1
  have he : IsProb e := isProb_single _
  let Φ := fun s : ℝ => augWord Q R s w
  let M := fun s : ℝ => (Matrix.of fun i j => (Φ s (Pi.single j 1, 0)).1 i : Matrix (Fin n) (Fin n) ℝ)
  let K := fun s : ℝ => (Matrix.of fun i j => (1 : Matrix (Fin n) (Fin n) ℝ) i j - M s i j + e i :
    Matrix (Fin n) (Fin n) ℝ)
  let g := fun s : ℝ => ∑ j, ((K s).adjugate *ᵥ e) j * ℓ (Φ s (Pi.single j 1, 0)).2
  have hΦ : ∀ s, AnalyticAt ℝ Φ s := fun s => analyticAt_augWord Q R w s
  have hΦv : ∀ (v : Vec n × F) s, AnalyticAt ℝ (fun s => Φ s v) s := fun v s =>
    ((ContinuousLinearMap.apply ℝ (Vec n × F) v).analyticAt _).comp (hΦ s)
  have hM : ∀ i j s, AnalyticAt ℝ (fun s => M s i j) s := fun i j s =>
    ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.fst ℝ (Vec n) F).analyticAt _).comp
      (hΦv (Pi.single j 1, 0) s)
  have hK : ∀ i j s, AnalyticAt ℝ (fun s => K s i j) s := fun i j s =>
    (analyticAt_const.sub (hM i j s)).add analyticAt_const
  have hadj : ∀ i j s, AnalyticAt ℝ (fun s => (K s).adjugate i j) s := fun i j s => by
    simp only [Matrix.adjugate_apply]
    refine analyticAt_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact analyticAt_const
    · exact hK a b s
  have hg : ∀ s, AnalyticAt ℝ g s := fun s => by
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    refine AnalyticAt.mul ?_ ?_
    · simp only [mulVec, dotProduct]
      exact Finset.analyticAt_fun_sum _ fun k _ => (hadj j k s).mul analyticAt_const
    · exact (((LinearMap.toContinuousLinearMap ℓ) ∘L ContinuousLinearMap.snd ℝ (Vec n) F).analyticAt _).comp
        (hΦv (Pi.single j 1, 0) s)
  -- the value of `g` at a positive scale
  have hval : ∀ (s : Ioi (0 : ℝ)) (q : Vec n), IsProb q → finalState Q (scaleWord s w) q = q →
      (K s).det ≠ 0 ∧ g s = (K s).det * ℓ (totalOutput Q R (scaleWord s w) q) := by
    intro s q hq hqfix
    have hMs : ∀ v : Vec n, M s *ᵥ v = finalState Q (scaleWord s w) v := by
      have hent : M s = propagator Q (scaleWord s w) := by
        ext i j
        change (Φ s (Pi.single j 1, 0)).1 i = _
        simp only [Φ, augWord_apply, finalState_eq, Matrix.mulVec_single_one]; rfl
      intro v; rw [hent, finalState_eq]
    have hKv : ∀ v : Vec n, K s *ᵥ v = v - finalState Q (scaleWord s w) v + (∑ i, v i) • e := by
      intro v
      have hKM : K s = 1 - M s + Matrix.of fun i _ => e i := by ext i j; simp [K]
      rw [hKM, add_mulVec, sub_mulVec, one_mulVec, hMs]
      congr 1
      ext i
      change ∑ j, e i * v j = (∑ i, v i) * e i
      rw [← Finset.mul_sum, mul_comm]
    have hsne : scaleWord s w ≠ [] := scaleWord_ne_nil hw
    constructor
    · intro hdet
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
      rw [hKv] at hv
      have hsum : ∑ i, v i = 0 := by
        have := congrArg (fun x : Vec n => ∑ i, x i) hv
        simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, finalState_eq,
          (isStoch_propagator hQ _).sum, ← Finset.mul_sum, he.2] using this
      rw [hsum, zero_smul, add_zero, sub_eq_zero] at hv
      obtain ⟨θ, h0, h1, hc⟩ := exists_contracts hQ hirr hsne
      exact hv0 (hc.unique h1 (by simpa using hsum) (by rw [← finalState_eq]; exact hv.symm)
        (mulVec_zero _))
    · have h1 : (K s).adjugate *ᵥ e = (K s).det • q := by
        have h2 : K s *ᵥ q = e := by rw [hKv, hqfix, hq.2, sub_self, one_smul, zero_add]
        conv_lhs => rw [← h2]
        rw [mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec]
      have h3 : totalOutput Q R (scaleWord s w) q =
          ∑ j, q j • (Φ s (Pi.single j 1, 0)).2 := by
        simp only [Φ, augWord_apply, zero_add, totalOutput_eq]
        exact map_sum_smul_single _ q
      simp only [g, h1, h3, map_sum, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hzero : ∀ m : ℕ, g (T / (((m : ℝ) + 1) * duration w)) = 0 := by
    intro m
    have hs : 0 < T / (((m : ℝ) + 1) * duration w) := by positivity
    obtain ⟨q, ⟨hq, hqfix⟩, -⟩ := existsUnique_periodic hn hQ hirr
      (w := scaleWord ⟨_, hs⟩ w) (scaleWord_ne_nil hw)
    rw [(hval ⟨_, hs⟩ q hq hqfix).2]
    refine mul_eq_zero_of_right _ ?_
    have h1 := h _ (mem_outputs_rep Q C (scaleWord_ne_nil hw) hq hqfix (Nat.succ_ne_zero m)
      (by rw [duration_rep, duration_scaleWord]; push_cast; field_simp))
    rw [mean_sub hQ C c₀ 0 (scaleWord_ne_nil hw) hq hqfix, map_smul, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left (inv_ne_zero (duration_pos (scaleWord_ne_nil hw)).ne')
  have hall : ∀ s, g s = 0 := by
    have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℝ), g s = 0 := by
      have hlim : Tendsto (fun m : ℕ => T / (((m : ℝ) + 1) * duration w)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
        · have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * duration w) atTop atTop :=
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hD
          exact h1.const_div_atTop T
        · have : 0 < T / (((m : ℝ) + 1) * duration w) := by positivity
          exact this.ne'
      exact hlim.frequently (Frequently.of_forall hzero)
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (f := g) (U := univ) (z₀ := 0) (fun s _ => hg s) isPreconnected_univ (mem_univ _) hfreq
    exact fun s => this (mem_univ s)
  have h1 := hval ⟨1, one_pos⟩ p hp (by rw [scaleWord_one]; exact hfix)
  rw [hall, scaleWord_one] at h1
  exact (mul_eq_zero.1 h1.2.symm).resolve_left h1.1

/-! ## Theorem 2.1 -/

theorem theorem_2_1_proof (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (o : U) (π₀ : Vec n)
    (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) (H : Vec n →ₗ[ℝ] F) (hH : IsPoisson (Q o) (C o) π₀ H) :
    let V := reachable Q π₀
    let hull : Set F := {y | y - C o π₀ ∈ residualSpan Q C (C o π₀) H V}
    (affineSpan ℝ (attainable Q C) : Set F) = hull ∧
      (∀ T, 0 < T → (affineSpan ℝ (outputs Q C fun w => duration w = T) : Set F) = hull) ∧
      (affineSpan ℝ (outputs Q C fun w => w.length ≤ Module.finrank ℝ V + 1) : Set F) = hull ∧
      Module.finrank ℝ V ≤ n := by
  intro V hull
  have hsub : ∀ P, ∀ y ∈ outputs Q C P, y - C o π₀ ∈ residualSpan Q C (C o π₀) H V := fun P y hy =>
    outputs_subset_hull hQ hirr C (C o π₀) H hπ P hy
  have hshort := annihilator_short hn C hQ hirr o hπ hstat hH
  have hall : ∀ ℓ : F →ₗ[ℝ] ℝ, (∀ y ∈ attainable Q C, ℓ (y - C o π₀) = 0) →
      ∀ x ∈ residualSpan Q C (C o π₀) H V, ℓ x = 0 := fun ℓ h =>
    hshort ℓ fun y hy => h y (outputs_mono Q C (fun _ _ => trivial) hy)
  refine ⟨?_, fun T hT => ?_, ?_, ?_⟩
  · exact affineSpan_eq_of_annihilator (static_mem_outputs Q C o hπ hstat ⟨1, one_pos⟩ trivial) (hsub _)
      hall
  · refine affineSpan_eq_of_annihilator (static_mem_outputs Q C o hπ hstat ⟨T, hT⟩ (by simp)) (hsub _)
      fun ℓ h => hall ℓ (annihilator_period hn C hQ hirr (C o π₀) T hT ℓ h)
  · exact affineSpan_eq_of_annihilator (static_mem_outputs Q C o hπ hstat ⟨1, one_pos⟩ (by simp))
      (hsub _) hshort
  · exact (Submodule.finrank_le _).trans (by simp)

theorem theorem_2_1_scalar_proof (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] ℝ) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (o : U)
    (π₀ : Vec n) (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) (c : ℝ) :
    (∀ y ∈ attainable Q C, y = c) ↔
      ∃ h : Vec n, ∀ u, ∀ v ∈ reachable Q π₀, C u v = c * ∑ i, v i + h ⬝ᵥ (Q u *ᵥ v) := by
  have hstatic : C o π₀ ∈ attainable Q C := static_mem_outputs Q C o hπ hstat ⟨1, one_pos⟩ trivial
  constructor
  · intro h
    obtain ⟨π', -, -, -, huniq, H, hH, -⟩ := reference_state_proof hn (Q o) (hQ o) (hirr o) (C o)
    rw [← huniq π₀ hπ hstat] at hH
    have hc : C o π₀ = c := h _ hstatic
    have h1 := (theorem_2_1_proof hn Q C hQ hirr o π₀ hπ hstat H hH).1
    have hW : ∀ x ∈ residualSpan Q C (C o π₀) H (reachable Q π₀), x = 0 := by
      intro x hx
      have h2 : C o π₀ + x ∈ (affineSpan ℝ (attainable Q C) : Set ℝ) := by
        rw [h1]; simpa using hx
      have h3 : affineSpan ℝ (attainable Q C) ≤ affineSpan ℝ {c} :=
        affineSpan_mono ℝ fun y hy => h y hy
      have h4 := h3 h2
      rw [AffineSubspace.mem_affineSpan_singleton, hc] at h4
      linarith
    refine ⟨fun i => H (Pi.single i 1), fun u v hv => ?_⟩
    have h2 := hW _ (resid_mem Q C (C o π₀) H hv u)
    rw [resid_apply, hc, smul_eq_mul] at h2
    have h3 : H (Q u *ᵥ v) = (fun i => H (Pi.single i 1)) ⬝ᵥ (Q u *ᵥ v) := by
      rw [map_sum_smul_single H (Q u *ᵥ v)]
      simp [dotProduct, mul_comm]
    rw [← h3]; linarith
  · rintro ⟨h, hh⟩ y hy
    let H : Vec n →ₗ[ℝ] ℝ := ∑ i, h i • LinearMap.proj i
    have hHv : ∀ v, H v = h ⬝ᵥ v := fun v => by simp [H, dotProduct]
    have h1 := outputs_subset_hull hQ hirr C c H hπ _ hy
    have h2 : residualSpan Q C c H (reachable Q π₀) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨u, v, hv, rfl⟩
      rw [hh u v hv, hHv, smul_eq_mul]; ring
    rw [h2, Submodule.mem_bot] at h1
    linarith

end NoPumping
