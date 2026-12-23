-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Convex hulls of compact sets in finite dimension -/

@[expose] public section

namespace NoPumping

open Set

/-- In finite dimension the convex hull of a compact set is compact (Carathéodory). -/
lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  let d := Module.finrank ℝ E + 1
  have h : convexHull ℝ s = (fun z : (Fin d → ℝ) × (Fin d → E) => ∑ i, z.1 i • z.2 i) ''
      (stdSimplex ℝ (Fin d) ×ˢ Set.pi univ fun _ => s) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨ι, _, z, w, hz, hind, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin d) := by
        rw [Fintype.card_fin]; exact hind.card_le_finrank_succ.trans
          (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have hex : ∀ i, Function.extend e w 0 (e i) = w i := fun i => e.injective.extend_apply _ _ _
      have hex0 : ∀ j ∉ range e, Function.extend e w 0 j = 0 := fun j hj =>
        Function.extend_apply' _ _ _ hj
      refine ⟨(Function.extend e w 0, Function.extend e z fun _ => s₀), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
      · by_cases hj : j ∈ range e
        · obtain ⟨i, rfl⟩ := hj
          exact (hw0 i).le.trans_eq (hex i).symm
        · exact (hex0 j hj).ge
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective _ _ hex0 fun i => (hex i).symm).symm
      · by_cases hj : j ∈ range e
        · obtain ⟨i, rfl⟩ := hj
          have h1 : Function.extend e z (fun _ => s₀) (e i) = z i := e.injective.extend_apply _ _ _
          have h2 : Function.extend e z (fun _ => s₀) (e i) ∈ s := by rw [h1]; exact hz ⟨i, rfl⟩
          exact h2
        · have h1 : Function.extend e z (fun _ => s₀) j = s₀ := Function.extend_apply' _ _ _ hj
          have h2 : Function.extend e z (fun _ => s₀) j ∈ s := by rw [h1]; exact hs₀
          exact h2
      · rw [← hsum]
        refine (Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) fun i => ?_).symm
        · change Function.extend e w 0 j • _ = _
          rw [hex0 j hj, zero_smul]
        · have h1 : Function.extend e z (fun _ => s₀) (e i) = z i := e.injective.extend_apply _ _ _
          change w i • z i = Function.extend e w 0 (e i) • Function.extend e z (fun _ => s₀) (e i)
          rw [hex, h1]
    · rintro x ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ =>
        subset_convexHull ℝ s (hz i (mem_univ i))
  rw [h]
  exact ((isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hs)).image (by fun_prop)

end NoPumping
