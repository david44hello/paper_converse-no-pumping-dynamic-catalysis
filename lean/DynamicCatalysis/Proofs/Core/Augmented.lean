-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Core.Words

/-! # State and integrated output in one exponential

The generator `(p, z) ↦ (A p, C p)` on `ℝⁿ × F` has the flow `(p, z) ↦ (e^{tA} p, z + ∫₀ᵗ C e^{sA} p ds)`. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The generator of state and output together. -/
noncomputable def aug (A : Matrix (Fin n) (Fin n) ℝ) (C : Vec n →ₗ[ℝ] F) :
    (Vec n × F) →L[ℝ] (Vec n × F) :=
  LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin A ∘ₗ LinearMap.fst ℝ (Vec n) F).prod (C ∘ₗ LinearMap.fst ℝ (Vec n) F))

lemma aug_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Vec n →ₗ[ℝ] F) (x : Vec n × F) :
    aug A C x = (A *ᵥ x.1, C x.1) := rfl

lemma hasDerivAt_exp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • B) x) (B (NormedSpace.exp (t • B) x)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t).clm_apply (hasDerivAt_const t x)
  simpa using h

/-- The flow of a bounded operator, for operators on any space. -/
noncomputable def opFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E) (x : E)
    (t : ℝ) : E := NormedSpace.exp (t • B) x

lemma opFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E) (x : E) :
    opFlow B x 0 = x := by simp [opFlow]

lemma hasDerivAt_opFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E) (x : E) (t : ℝ) : HasDerivAt (opFlow B x) (B (opFlow B x t)) t :=
  hasDerivAt_exp_clm B x t

lemma exp_aug_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Vec n →ₗ[ℝ] F) (t : ℝ) (x : Vec n × F) :
    NormedSpace.exp (t • aug A C) x =
      (flow A t x.1, x.2 + ∫ s in (0 : ℝ)..t, C (flow A s x.1)) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hg : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (flow A t x.1, x.2 + ∫ s in (0 : ℝ)..t, C (flow A s x.1)))
      (aug A C (flow A t x.1, x.2 + ∫ s in (0 : ℝ)..t, C (flow A s x.1))) t := by
    intro t
    rw [aug_apply]
    refine (hasDerivAt_flow A x.1 t).prodMk ?_
    have hc := continuous_comp_flow A C x.1
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have := ODE_solution_unique_univ (v := fun _ y => aug A C y) (s := fun _ => univ) (t₀ := 0)
    (K := ‖aug A C‖₊) (f := fun t : ℝ => NormedSpace.exp (t • aug A C) x)
    (g := fun t : ℝ => (flow A t x.1, x.2 + ∫ s in (0 : ℝ)..t, C (flow A s x.1)))
    (fun _ => (aug A C).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hasDerivAt_exp_clm _ x t, mem_univ _⟩) (fun t => ⟨hg t, mem_univ _⟩)
    (by simp [flow_zero])
  exact congrFun this t

/-- The product of the exponentials of a word whose durations are multiplied by `s`. -/
noncomputable def augWord (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (s : ℝ) :
    Word U → (Vec n × F) →L[ℝ] (Vec n × F)
  | [] => 1
  | a :: w => augWord Q C s w * NormedSpace.exp ((s * (a.2 : ℝ)) • aug (Q a.1) (C a.1))

/-- The word with all durations multiplied by `s > 0`. -/
noncomputable def scaleWord (s : Ioi (0 : ℝ)) (w : Word U) : Word U :=
  w.map fun a => (a.1, ⟨(s : ℝ) * a.2, mul_pos s.2 a.2.2⟩)

lemma scaleWord_cons (s : Ioi (0 : ℝ)) (a : U × Ioi (0 : ℝ)) (w : Word U) :
    scaleWord s (a :: w) = (a.1, ⟨(s : ℝ) * a.2, mul_pos s.2 a.2.2⟩) :: scaleWord s w := rfl

lemma duration_scaleWord (s : Ioi (0 : ℝ)) (w : Word U) : duration (scaleWord s w) = s * duration w := by
  induction w with
  | nil => simp [scaleWord]
  | cons a w ih => rw [scaleWord_cons, duration_cons, duration_cons, ih]; ring

lemma scaleWord_ne_nil {s : Ioi (0 : ℝ)} {w : Word U} (hw : w ≠ []) : scaleWord s w ≠ [] := by
  simpa [scaleWord] using hw

lemma scaleWord_one (w : Word U) : scaleWord ⟨1, one_pos⟩ w = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [scaleWord_cons, ih]; congr 1; ext <;> simp

lemma augWord_apply (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (s : Ioi (0 : ℝ))
    (w : Word U) (x : Vec n × F) : augWord Q C s w x =
      (finalState Q (scaleWord s w) x.1, x.2 + totalOutput Q C (scaleWord s w) x.1) := by
  induction w generalizing x with
  | nil => simp [augWord, scaleWord, finalState, totalOutput]
  | cons a w ih =>
    have h : augWord Q C s (a :: w) x = augWord Q C s w
        (NormedSpace.exp (((s : ℝ) * (a.2 : ℝ)) • aug (Q a.1) (C a.1)) x) := rfl
    rw [h, exp_aug_apply, ih, scaleWord_cons, finalState, totalOutput, add_assoc]

lemma augWord_one_apply (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (w : Word U) (x : Vec n × F) : augWord Q C 1 w x =
      (finalState Q w x.1, x.2 + totalOutput Q C w x.1) := by
  have := augWord_apply Q C ⟨1, one_pos⟩ w x
  rwa [scaleWord_one] at this

lemma analyticAt_augWord (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (w : Word U)
    (s : ℝ) : AnalyticAt ℝ (fun s => augWord Q C s w) s := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  induction w with
  | nil => exact analyticAt_const
  | cons a w ih =>
    refine ih.mul ?_
    have h1 : AnalyticAt ℝ (fun s : ℝ => (s * (a.2 : ℝ)) • aug (Q a.1) (C a.1)) s :=
      (analyticAt_id.mul analyticAt_const).smul analyticAt_const
    exact AnalyticAt.comp_of_eq' (NormedSpace.exp_analytic (𝕂 := ℝ) _) h1 rfl

lemma analyticAt_det {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun s => f s i j) s) : AnalyticAt ℝ (fun s => (f s).det) s := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  have h : AnalyticAt ℝ (fun s => ∏ i, f s (σ i) i) s :=
    Finset.analyticAt_fun_prod _ fun i _ => hf _ _
  exact analyticAt_const.mul h

end NoPumping
