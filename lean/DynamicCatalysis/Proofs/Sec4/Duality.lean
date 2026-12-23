-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Slice

/-! # Equation (4.3): the dual of the replica program

Weak duality is an average over finitely many atoms. For a level above the maximum a separating functional
gives a function `φ`. The minimum is attained: normalized functionals have a limit, and the limit cannot
lose the output part, because a function with `L_u φ ≤ 0` everywhere is constant for an irreducible chain. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Superharmonic functions are constant -/

lemma jump_jump (k : Fin n → ℕ) (i b j : Fin n) : jump (jump k i b) b j = jump k i j := by
  simp only [jump, add_tsub_cancel_right]

/-- At a minimum point of a superharmonic function every possible jump keeps the value. -/
lemma jump_eq_min {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {N : ℕ} {ψ : (Fin n → ℕ) → ℝ}
    {k : Fin n → ℕ} (hk : k ∈ grid n N) (hmin : ∀ l ∈ grid n N, ψ k ≤ ψ l) (hL : replicaGen A ψ k ≤ 0)
    {i j : Fin n} (hij : i ≠ j) (hi : k i ≠ 0) (hrate : 0 < A j i) : ψ (jump k i j) = ψ k := by
  have h0 : ∀ i j, 0 ≤ (if i = j then 0 else (k i : ℝ) * A j i * (ψ (jump k i j) - ψ k)) := by
    intro i j
    split_ifs with h
    · exact le_rfl
    · by_cases h1 : k i = 0
      · simp [h1]
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA.rate_nonneg i j h))
          (sub_nonneg.2 (hmin _ (jump_mem hk h1 j)))
  have h1 : (if i = j then 0 else (k i : ℝ) * A j i * (ψ (jump k i j) - ψ k)) ≤ replicaGen A ψ k :=
    (Finset.single_le_sum (f := fun j => if i = j then 0 else (k i : ℝ) * A j i * (ψ (jump k i j) - ψ k))
      (fun j _ => h0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, if i = j then 0 else
        (k i : ℝ) * A j i * (ψ (jump k i j) - ψ k)) (fun i _ => Finset.sum_nonneg fun j _ => h0 i j)
        (Finset.mem_univ i))
  rw [ite_eq_right hij] at h1
  have h2 : (0 : ℝ) < k i := by exact_mod_cast Nat.pos_of_ne_zero hi
  have h3 : ψ (jump k i j) - ψ k ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos (mul_pos h2 hrate) hcon
    linarith
  exact le_antisymm (by linarith) (hmin _ (jump_mem hk hi j))

/-- A set of histograms that is closed under the moves of one particle is everything. -/
lemma grid_connected {N : ℕ} {S : Set (Fin n → ℕ)}
    (hS : ∀ k ∈ grid n N, k ∈ S → ∀ i j, k i ≠ 0 → jump k i j ∈ S) {k l : Fin n → ℕ} (hk : k ∈ grid n N)
    (hkS : k ∈ S) (hl : l ∈ grid n N) : l ∈ S := by
  have key : ∀ d : ℕ, ∀ k ∈ grid n N, k ∈ S → ∑ i, (k i - l i) ≤ d → l ∈ S := by
    intro d
    induction d with
    | zero =>
      intro k hk hkS hd
      have h1 : ∀ i, k i ≤ l i := fun i => by
        have := (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hd)) i (Finset.mem_univ i)
        omega
      have h2 : k = l := by
        ext i
        by_contra hne
        have h3 : ∑ i, k i < ∑ i, l i := Finset.sum_lt_sum (fun i _ => h1 i)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h1 i) hne⟩
        rw [mem_grid.1 hk, mem_grid.1 hl] at h3
        exact lt_irrefl _ h3
      exact h2 ▸ hkS
    | succ d ih =>
      intro k hk hkS hd
      by_cases hle : ∑ i, (k i - l i) ≤ d
      · exact ih k hk hkS hle
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, (k i - l i) ≠ 0 by omega)
      have hi' : l i < k i := by omega
      obtain ⟨j, hj⟩ : ∃ j, k j < l j := by
        by_contra hcon
        push Not at hcon
        have h3 : ∑ i, l i < ∑ i, k i := Finset.sum_lt_sum (fun i _ => hcon i) ⟨i, Finset.mem_univ i, hi'⟩
        rw [mem_grid.1 hk, mem_grid.1 hl] at h3
        exact lt_irrefl _ h3
      have hij : i ≠ j := fun h => by subst h; omega
      have hki : k i ≠ 0 := by omega
      refine ih (jump k i j) (jump_mem hk hki j) (hS k hk hkS i j hki) ?_
      have h4 : ∑ m, (jump k i j m - l m) < ∑ m, (k m - l m) := by
        refine Finset.sum_lt_sum (fun m _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · simp only [jump, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
          by_cases hm : m = j
          · subst hm; simp only [ite_true]; split_ifs <;> omega
          · simp only [hm, ite_false]; omega
        · simp only [jump, Pi.add_apply, Pi.sub_apply, Pi.single_apply, ite_true, hij, ite_false]; omega
      omega
  exact key _ k hk hkS le_rfl

/-- For an irreducible generator a superharmonic function on the grid is constant. -/
lemma superharmonic_const {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (hirr : IsIrreducible A)
    {N : ℕ} {ψ : (Fin n → ℕ) → ℝ} (hL : ∀ k ∈ grid n N, replicaGen A ψ k ≤ 0) {k l : Fin n → ℕ}
    (hk : k ∈ grid n N) (hmin : ∀ l ∈ grid n N, ψ k ≤ ψ l) (hl : l ∈ grid n N) : ψ l = ψ k := by
  refine grid_connected (S := {l | ψ l = ψ k}) (fun x hx hxS i j hi => ?_) hk rfl hl
  have hxmin : ∀ l ∈ grid n N, ψ x ≤ ψ l := fun l hl => by
    rw [show ψ x = ψ k from hxS]; exact hmin l hl
  have hpath := hirr i j
  change ψ (jump x i j) = ψ k
  induction hpath with
  | refl => rw [jump, sub_single_add hi]; exact hxS
  | @tail b c _ hbc ih =>
    have hmem := jump_mem hx hi b
    have hb : jump x i b b ≠ 0 := by simp [jump]
    have h1 := jump_eq_min hA hmem (fun l hl => by rw [ih]; exact hmin l hl) (hL _ hmem) hbc.1 hb hbc.2
    rw [jump_jump] at h1
    rw [h1, ih]

/-! ## Functions on the grid -/

/-- A function on the grid, extended by zero. -/
def extendGrid {N : ℕ} (ψ : GridPt n N → ℝ) : (Fin n → ℕ) → ℝ := fun k =>
  if h : k ∈ grid n N then ψ ⟨k, h⟩ else 0

lemma extendGrid_apply {N : ℕ} (ψ : GridPt n N → ℝ) (z : GridPt n N) : extendGrid ψ z.1 = ψ z := by
  unfold extendGrid; rw [dite_eq_left z.2]

lemma replicaGen_extend (A : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (ψ : GridPt n N → ℝ) {k : Fin n → ℕ}
    (hk : k ∈ grid n N) : replicaGen A (extendGrid ψ) k = ∑ z, ψ z * replicaGen A (unitAt z.1) k := by
  rw [replicaGen_expand A _ hk]
  exact Finset.sum_congr rfl fun z _ => by rw [extendGrid_apply]

lemma sum_unitAt (A : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} {k : Fin n → ℕ} (hk : k ∈ grid n N) :
    ∑ z : GridPt n N, replicaGen A (unitAt z.1) k = 0 := by
  have h1 := replicaGen_expand A (fun _ => 1) hk
  simp only [one_mul] at h1
  rw [← h1]; unfold replicaGen; simp

/-! ## The dual -/

section Compact

variable [FiniteDimensional ℝ F] [TopologicalSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
  [BorelSpace U] [MeasurableSingletonClass U] {Q : U → Matrix (Fin n) (Fin n) ℝ}

omit [Nonempty U] in
/-- The image of the outer region is the outer region of the scalar output. -/
lemma image_outer (hn : 1 ≤ n) {C : U → Vec n →ₗ[ℝ] F} (hQc : Continuous Q)
    (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) (ℓ : F →ₗ[ℝ] ℝ) :
    ℓ '' outerRegion Q C N = outerRegion Q (fun u => ℓ ∘ₗ C u) N := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  refine Subset.antisymm ?_ fun s hs => ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ι, _, w, k, u, hw0, hw1, hk, hbal, rfl⟩ :=
      exists_atoms_of_slice (slice_of_mem_outer hn hQc hCc hy)
    have h := mem_outer_of_finite (Q := Q) (C := fun u => ℓ ∘ₗ C u) (fun a => (hw0 a).le) hw1 hk u hbal
    have h1 : ℓ (∑ a, w a • C (u a) (frequency N (k a))) =
        ∑ a, w a • (ℓ ∘ₗ C (u a)) (frequency N (k a)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    rw [h1]; exact h
  · obtain ⟨ι, _, w, k, u, hw0, hw1, hk, hbal, rfl⟩ := exists_atoms_of_slice
      (slice_of_mem_outer hn hQc (C := fun u => ℓ ∘ₗ C u) (fun v => hℓ.comp (hCc v)) hs)
    refine ⟨_, mem_outer_of_finite (Q := Q) (C := C) (fun a => (hw0 a).le) hw1 hk u hbal, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

variable {c : U → Vec n →ₗ[ℝ] ℝ}

omit [Nonempty U] in
/-- Above the maximum every level is certified: strict separation in the slice. -/
lemma exists_certificate (hn : 1 ≤ n) (hQc : Continuous Q) (hcc : ∀ v, Continuous fun u => c u v) {N : ℕ}
    {m lam : ℝ} (hm : IsGreatest (outerRegion Q c N) m) (hlam : m < lam) :
    ∃ φ : GridPt n N → ℝ, ∀ u, ∀ k ∈ grid n N,
      c u (frequency N k) + ∑ z, φ z * replicaGen (Q u) (unitAt z.1) k ≤ lam := by
  classical
  have hnot : (lam, (0 : GridPt n N → ℝ)) ∉ sliceBody Q c N := fun h =>
    absurd (hm.2 (mem_outer_of_slice h)) (not_le.2 hlam)
  obtain ⟨f, a, hf, hfa⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (isCompact_sliceBody hQc hcc N).isClosed hnot
  let α := f (1, 0)
  let ψ : GridPt n N → ℝ := fun z => f (0, Pi.single z 1)
  have hexp : ∀ (s : ℝ) (g : GridPt n N → ℝ), f (s, g) = α * s + ∑ z, ψ z * g z := by
    intro s g
    have h1 : (s, g) = s • ((1 : ℝ), (0 : GridPt n N → ℝ)) + ∑ z, g z • ((0 : ℝ), (Pi.single z 1 : GridPt n N → ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · ext x; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [h1, map_add, map_smul, map_sum, smul_eq_mul, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h1 := (hf _ (slice_of_mem_outer hn hQc hcc hm.1)).trans hfa
  rw [hexp, hexp] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h1
  have hα : 0 < α := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (neg_nonneg.2 hcon) (sub_nonneg.2 hlam.le)]
  refine ⟨fun z => ψ z / α, fun u k hk => ?_⟩
  have h2 := (hf _ (slicePoint_mem Q c hk u)).trans hfa
  unfold slicePoint at h2
  rw [hexp, hexp] at h2
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h2
  have h3 : ∑ z, ψ z / α * replicaGen (Q u) (unitAt z.1) k =
      (∑ z, ψ z * replicaGen (Q u) (unitAt z.1) k) / α := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [h3, ← sub_nonneg]
  have h4 : lam - (c u (frequency N k) + (∑ z, ψ z * replicaGen (Q u) (unitAt z.1) k) / α) =
      (α * lam - (α * c u (frequency N k) + ∑ z, ψ z * replicaGen (Q u) (unitAt z.1) k)) / α := by
    field_simp
  rw [h4]; exact div_nonneg (by linarith) hα.le

/-- The normalized certificates. -/
def normalized (n N : ℕ) : Set (ℝ × (GridPt n N → ℝ)) :=
  (Icc 0 1 ×ˢ Icc 0 1) ∩ ((⋃ z, {x | x.2 z = 0}) ∩ ⋃ z, {x | x.1 + x.2 z = 1})

lemma isCompact_normalized (n N : ℕ) : IsCompact (normalized n N) := by
  refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_iUnion_of_finite fun z => isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iUnion_of_finite fun z => isClosed_eq (by fun_prop) continuous_const

omit [TopologicalSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSingletonClass U] in
/-- Every certificate can be normalized. -/
lemma exists_normalized (hn : 1 ≤ n) {N : ℕ} {lam : ℝ} {φ : GridPt n N → ℝ}
    (hφ : ∀ u, ∀ k ∈ grid n N,
      c u (frequency N k) + ∑ z, φ z * replicaGen (Q u) (unitAt z.1) k ≤ lam) :
    ∃ x ∈ normalized n N, ∀ u, ∀ k ∈ grid n N,
      x.1 * c u (frequency N k) + ∑ z, x.2 z * replicaGen (Q u) (unitAt z.1) k ≤ x.1 * lam := by
  obtain ⟨k₀, hk₀⟩ := grid_nonempty hn N
  have : Nonempty (GridPt n N) := ⟨⟨k₀, hk₀⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_min φ
  obtain ⟨q, hq⟩ := Finite.exists_max φ
  have hd : 0 < 1 + (φ q - φ p) := by linarith [hp q]
  set α := (1 + (φ q - φ p))⁻¹ with hα
  have hα0 : 0 < α := inv_pos.2 hd
  have hα1 : α * (1 + (φ q - φ p)) = 1 := inv_mul_cancel₀ hd.ne'
  have h0 : ∀ z, 0 ≤ α * (φ z - φ p) := fun z => mul_nonneg hα0.le (sub_nonneg.2 (hp z))
  have h1 : ∀ z, α + α * (φ z - φ p) ≤ 1 := fun z => by
    nlinarith [mul_le_mul_of_nonneg_left (hq z) hα0.le]
  refine ⟨(α, fun z => α * (φ z - φ p)), ⟨⟨⟨hα0.le, by linarith [h1 p, h0 p]⟩,
    ⟨fun z => h0 z, fun z => by change α * (φ z - φ p) ≤ 1; linarith [h1 z]⟩⟩,
    mem_iUnion.2 ⟨p, by simp⟩, mem_iUnion.2 ⟨q, ?_⟩⟩, fun u k hk => ?_⟩
  · change α + α * (φ q - φ p) = 1
    linarith
  · have h2 : ∑ z, α * (φ z - φ p) * replicaGen (Q u) (unitAt z.1) k =
        α * ∑ z, φ z * replicaGen (Q u) (unitAt z.1) k := by
      have h3 : ∑ z, α * (φ z - φ p) * replicaGen (Q u) (unitAt z.1) k =
          α * ∑ z, φ z * replicaGen (Q u) (unitAt z.1) k -
            α * φ p * ∑ z : GridPt n N, replicaGen (Q u) (unitAt z.1) k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [h3, sum_unitAt (Q u) hk, mul_zero, sub_zero]
    change α * c u (frequency N k) + ∑ z, α * (φ z - φ p) * replicaGen (Q u) (unitAt z.1) k ≤ α * lam
    rw [h2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hφ u k hk) hα0.le

/-- The maximum itself is certified. -/
lemma exists_optimal (hn : 1 ≤ n) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    (hQc : Continuous Q) (hcc : ∀ v, Continuous fun u => c u v) {N : ℕ} {m : ℝ}
    (hm : IsGreatest (outerRegion Q c N) m) :
    ∃ φ : (Fin n → ℕ) → ℝ, ∀ u, ∀ k ∈ grid n N, c u (frequency N k) + replicaGen (Q u) φ k ≤ m := by
  have hseq : ∀ j : ℕ, ∃ x ∈ normalized n N, ∀ u, ∀ k ∈ grid n N,
      x.1 * c u (frequency N k) + ∑ z, x.2 z * replicaGen (Q u) (unitAt z.1) k ≤
        x.1 * (m + 1 / ((j : ℝ) + 1)) := fun j => by
    obtain ⟨φ, hφ⟩ := exists_certificate hn hQc hcc hm (lam := m + 1 / ((j : ℝ) + 1))
      (by have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          linarith)
    exact exists_normalized hn hφ
  choose x hx hxle using hseq
  obtain ⟨⟨α, ψ⟩, hmem, g, hg, hlim⟩ := (isCompact_normalized n N).tendsto_subseq hx
  have hle : ∀ u, ∀ k ∈ grid n N,
      α * c u (frequency N k) + ∑ z, ψ z * replicaGen (Q u) (unitAt z.1) k ≤ α * m := by
    intro u k hk
    have hc1 : Continuous fun y : ℝ × (GridPt n N → ℝ) =>
        y.1 * c u (frequency N k) + ∑ z, y.2 z * replicaGen (Q u) (unitAt z.1) k := by fun_prop
    have h1 := (hc1.tendsto (α, ψ)).comp hlim
    have h2 : Tendsto (fun j => (x (g j)).1 * (m + 1 / (((g j : ℕ) : ℝ) + 1))) atTop (𝓝 (α * (m + 0))) :=
      ((continuous_fst.tendsto (α, ψ)).comp hlim).mul
        (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hg.tendsto_atTop))
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun j => hxle (g j) u k hk
  obtain ⟨⟨⟨hα0, -⟩, ⟨hψ0, -⟩⟩, hzero, hone⟩ := hmem
  obtain ⟨p, hp⟩ := mem_iUnion.1 hzero
  obtain ⟨q, hq⟩ := mem_iUnion.1 hone
  change ψ p = 0 at hp
  change α + ψ q = 1 at hq
  change 0 ≤ α at hα0
  rcases eq_or_lt_of_le hα0 with h0 | h0
  · exfalso
    let u := Classical.arbitrary U
    have h1 := superharmonic_const (hQ u) (hirr u) (ψ := extendGrid ψ) (N := N) (fun k hk => by
      have := hle u k hk
      rw [← h0, zero_mul, zero_mul, zero_add] at this
      rwa [replicaGen_extend (Q u) ψ hk]) p.2 (fun l hl => by
        rw [extendGrid_apply, hp]
        exact (hψ0 ⟨l, hl⟩).trans_eq (extendGrid_apply ψ ⟨l, hl⟩).symm) q.2
    rw [extendGrid_apply, extendGrid_apply, hp] at h1
    rw [h1, ← h0, add_zero] at hq
    exact zero_ne_one hq
  · refine ⟨α⁻¹ • extendGrid ψ, fun u k hk => ?_⟩
    rw [replicaGen_smul, replicaGen_extend (Q u) ψ hk]
    have h1 := mul_le_mul_of_nonneg_left (hle u k hk) (inv_nonneg.2 h0.le)
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul, one_mul] at h1
    exact h1

theorem replica_duality_proof (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q)
    (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) (hN : 1 ≤ N) (ℓ : F →ₗ[ℝ] ℝ) :
    ∃ m, IsGreatest (ℓ '' outerRegion Q C N) m ∧
      IsLeast {lam : ℝ | ∃ φ : (Fin n → ℕ) → ℝ, ∀ u, ∀ k ∈ grid n N,
        ℓ (C u (frequency N k)) + replicaGen (Q u) φ k ≤ lam} m := by
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hcc : ∀ v, Continuous fun u => (ℓ ∘ₗ C u) v := fun v => hℓ.comp (hCc v)
  rw [image_outer hn hQc hCc N ℓ]
  have hne : (outerRegion Q (fun u => ℓ ∘ₗ C u) N).Nonempty :=
    ((attainable_nonempty hn hQ hirr (fun u => ℓ ∘ₗ C u) ⟨1, one_pos⟩).mono
      (outputs_mono Q _ fun _ _ => trivial)).closure.mono (region_subset_outer hn hQ hQc hcc hN)
  obtain ⟨m, hm⟩ := (outer_isCompact hn hQc hcc N).exists_isGreatest hne
  refine ⟨m, hm, exists_optimal hn hQ hirr hQc hcc hm, ?_⟩
  rintro lam ⟨φ, hφ⟩
  obtain ⟨ι, _, w, k, u, hw0, hw1, hk, hbal, hsum⟩ :=
    exists_atoms_of_slice (slice_of_mem_outer hn hQc hcc hm.1)
  rw [← hsum]
  calc ∑ a, w a • (ℓ ∘ₗ C (u a)) (frequency N (k a))
      = ∑ a, w a * (ℓ (C (u a) (frequency N (k a))) + replicaGen (Q (u a)) φ (k a)) := by
        simp only [mul_add, Finset.sum_add_distrib, hbal φ, add_zero, smul_eq_mul]; rfl
    _ ≤ ∑ a, w a * lam := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hφ (u a) (k a) (hk a)) (hw0 a).le
    _ = lam := by rw [← Finset.sum_mul, hw1, one_mul]

end Compact

end

end NoPumping
