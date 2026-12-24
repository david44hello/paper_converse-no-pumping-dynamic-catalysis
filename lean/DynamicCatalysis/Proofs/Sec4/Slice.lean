-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Outer
public import DynamicCatalysis.Proofs.Sec2.Synthesis
public import DynamicCatalysis.Proofs.Core.Hull

/-! # Section 4.2: the outer region as a slice of a compact convex set, and the inclusion of the region

A point `y` is in `𝒦_N` exactly when `(y, 0)` is in the convex hull of the points
`(C_u x, (L_u δ_z (x))_z)`. So `𝒦_N` is compact and convex, and finitely many atoms are enough. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The generator as a finite matrix on the grid -/

/-- The indicator function of one histogram. -/
def unitAt (z : Fin n → ℕ) : (Fin n → ℕ) → ℝ := fun k => if k = z then 1 else 0

/-- The histograms as a finite type. -/
abbrev GridPt (n N : ℕ) := {k : Fin n → ℕ // k ∈ grid n N}

/-- The replica generator at one histogram as a linear functional. -/
def replicaGenL (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℕ) : ((Fin n → ℕ) → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := replicaGen A φ k
  map_add' φ ψ := replicaGen_add A φ ψ k
  map_smul' c φ := replicaGen_smul A c φ k

/-- The expansion of `L φ` in the values of `φ` on the grid. -/
lemma replicaGen_expand (A : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (φ : (Fin n → ℕ) → ℝ) {k : Fin n → ℕ}
    (hk : k ∈ grid n N) :
    replicaGen A φ k = ∑ z : GridPt n N, φ z * replicaGen A (unitAt z.1) k := by
  have h1 : ∀ l ∈ grid n N, φ l = (∑ z : GridPt n N, φ z • unitAt z.1) l := by
    intro l hl
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨l, hl⟩ : GridPt n N)]
    · simp [unitAt]
    · intro z _ hz
      have : l ≠ z.1 := fun h => hz (Subtype.ext h.symm)
      simp [unitAt, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [replicaGen_congr h1 hk]
  change replicaGenL A k _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [map_smul]; rfl

lemma bernstein_unitAt {N : ℕ} (p : Vec n) {z : Fin n → ℕ} (hz : z ∈ grid n N) :
    bernstein N (unitAt z) p = bernsteinWeight p z := by
  unfold bernstein unitAt
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (grid n N) z, ite_eq_left hz]

/-! ## The slice -/

/-- The point `(C_u x, (L_u δ_z (x))_z)`. -/
def slicePoint (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (N : ℕ) (k : Fin n → ℕ) (u : U) :
    F × (GridPt n N → ℝ) := (C u (frequency N k), fun z => replicaGen (Q u) (unitAt z.1) k)

/-- The convex hull of all these points. -/
def sliceBody (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (N : ℕ) :
    Set (F × (GridPt n N → ℝ)) := convexHull ℝ (⋃ k : GridPt n N, range fun u => slicePoint Q C N k.1 u)

lemma slicePoint_mem (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) {N : ℕ} {k : Fin n → ℕ}
    (hk : k ∈ grid n N) (u : U) : slicePoint Q C N k u ∈ sliceBody Q C N :=
  subset_convexHull ℝ _ (mem_iUnion.2 ⟨⟨k, hk⟩, u, rfl⟩)

lemma sum_pos_subtype {ι G : Type*} [Fintype ι] [AddCommMonoid G] {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a)
    (f : ι → G) (hf : ∀ a, w a = 0 → f a = 0) [Fintype {a // 0 < w a}] :
    ∑ a : {a // 0 < w a}, f a = ∑ a, f a := by
  classical
  have h1 := Fintype.sum_subtype_add_sum_subtype (fun a => 0 < w a) f
  rw [← h1, Finset.sum_eq_zero (s := (Finset.univ : Finset {a // ¬ 0 < w a})), add_zero]
  · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · intro a _
    exact hf a (le_antisymm (not_lt.1 a.2) (hw a))

/-- Points of the slice are finite combinations of atoms with positive weights. -/
lemma exists_atoms_of_slice {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F} {N : ℕ} {y : F}
    (hy : (y, (0 : GridPt n N → ℝ)) ∈ sliceBody Q C N) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (k : ι → Fin n → ℕ) (u : ι → U), (∀ a, 0 < w a) ∧
      ∑ a, w a = 1 ∧ (∀ a, k a ∈ grid n N) ∧ (∀ φ, ∑ a, w a * replicaGen (Q (u a)) φ (k a) = 0) ∧
      ∑ a, w a • C (u a) (frequency N (k a)) = y := by
  classical
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hy
  simp only [mem_iUnion, mem_range] at hz
  choose k u hku using hz

  refine ⟨{a // 0 < w a}, inferInstance, fun a => w a, fun a => (k a).1, fun a => u a, fun a => a.2, ?_,
    fun a => (k a).2, fun φ => ?_, ?_⟩
  · rw [sum_pos_subtype hw0 w fun a h => h, hw1]
  · rw [sum_pos_subtype hw0 (fun a => w a * replicaGen (Q (u a)) φ (k a).1) fun a h => by rw [h, zero_mul]]
    have h2 : ∀ x : GridPt n N, ∑ a, w a * replicaGen (Q (u a)) (unitAt x.1) (k a).1 = 0 := by
      intro x
      have h3 := congrFun (congrArg Prod.snd hsum) x
      rw [Prod.snd_sum, Finset.sum_apply] at h3
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h3
      rw [← hku a]; rfl
    calc ∑ a, w a * replicaGen (Q (u a)) φ (k a).1
        = ∑ a, ∑ x : GridPt n N, φ x * (w a * replicaGen (Q (u a)) (unitAt x.1) (k a).1) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [replicaGen_expand (Q (u a)) φ (k a).2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun x _ => by rw [← Finset.mul_sum, h2 x, mul_zero]
  · rw [sum_pos_subtype hw0 (fun a => w a • C (u a) (frequency N (k a).1)) fun a h => by rw [h, zero_smul]]
    have h3 := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at h3
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h3
    rw [← hku a]; rfl

section Compact

variable [FiniteDimensional ℝ F] [TopologicalSpace U] [CompactSpace U]

lemma continuous_replicaGen {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQc : Continuous Q)
    (φ : (Fin n → ℕ) → ℝ) (k : Fin n → ℕ) : Continuous fun u => replicaGen (Q u) φ k := by
  unfold replicaGen
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuous_const
  · exact (continuous_const.mul (hQc.matrix_elem j i)).mul continuous_const

lemma continuous_slicePoint {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) (k : Fin n → ℕ) :
    Continuous fun u => slicePoint Q C N k u :=
  (hCc _).prodMk (continuous_pi fun z => continuous_replicaGen hQc _ k)

lemma isCompact_sliceBody {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) : IsCompact (sliceBody Q C N) :=
  isCompact_convexHull_of_isCompact
    (isCompact_iUnion fun k => isCompact_range (continuous_slicePoint hQc hCc N k.1))

variable [MeasurableSpace U] [BorelSpace U]

/-- An integral over the outer measures, coordinate by coordinate. -/
lemma integral_snd_apply [CompleteSpace F] {Z ι : Type*} [Fintype ι] [MeasurableSpace Z] {μ : Measure Z}
    {f : Z → F × (ι → ℝ)} (hf : Integrable f μ) (x : ι) : (∫ z, f z ∂μ).2 x = ∫ z, (f z).2 x ∂μ :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x).comp
    (ContinuousLinearMap.snd ℝ F (ι → ℝ))).integral_comp_comm hf).symm

/-- The map `(x, u) ↦ (C_u x, (L_u δ_z (x))_z)`, with a fixed histogram in place of the points off the
grid. -/
def sliceMap (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (N : ℕ) (k₀ : Fin n → ℕ)
    (z : (Fin n → ℕ) × U) : F × (GridPt n N → ℝ) :=
  slicePoint Q C N (if z.1 ∈ grid n N then z.1 else k₀) z.2

omit [FiniteDimensional ℝ F] [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] in
lemma sliceMap_mem (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) {N : ℕ} {k₀ : Fin n → ℕ}
    (hk₀ : k₀ ∈ grid n N) (z : (Fin n → ℕ) × U) : sliceMap Q C N k₀ z ∈ sliceBody Q C N := by
  refine slicePoint_mem Q C ?_ _
  split_ifs with h
  exacts [h, hk₀]

lemma integrable_sliceMap {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {N : ℕ} {k₀ : Fin n → ℕ}
    (hk₀ : k₀ ∈ grid n N) (μ : Measure ((Fin n → ℕ) × U)) [IsProbabilityMeasure μ] :
    Integrable (sliceMap Q C N k₀) μ := by
  borelize (F × (GridPt n N → ℝ))
  have hmeas : Measurable (sliceMap Q C N k₀) := by
    refine measurable_from_prod_countable_right fun k => ?_
    exact (continuous_slicePoint hQc hCc N (if k ∈ grid n N then k else k₀)).measurable
  obtain ⟨B, hB⟩ := (isCompact_sliceBody hQc hCc N).isBounded.exists_norm_le
  exact Integrable.of_bound hmeas.aestronglyMeasurable B
    (Eventually.of_forall fun z => hB _ (sliceMap_mem Q C hk₀ z))

/-- **The slice lemma,** the part that needs the integral: it stays in the closed convex hull. -/
lemma slice_of_mem_outer (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {N : ℕ} {y : F}
    (hy : y ∈ outerRegion Q C N) : (y, (0 : GridPt n N → ℝ)) ∈ sliceBody Q C N := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨μ, hμ, hgrid, hbal, hyμ⟩ := hy
  obtain ⟨k₀, hk₀⟩ := grid_nonempty hn N
  have hfint := integrable_sliceMap hQc hCc hk₀ μ
  have hae : ∀ᵐ z ∂μ, sliceMap Q C N k₀ z = slicePoint Q C N z.1 z.2 := by
    filter_upwards [hgrid] with z hz
    unfold sliceMap; rw [ite_eq_left hz]
  have hmain : ∫ z, sliceMap Q C N k₀ z ∂μ ∈ sliceBody Q C N :=
    Convex.integral_mem (convex_convexHull ℝ _) (isCompact_sliceBody hQc hCc N).isClosed
      (Eventually.of_forall (sliceMap_mem Q C hk₀)) hfint
  have h1 : (∫ z, sliceMap Q C N k₀ z ∂μ).1 = y := by
    rw [hyμ, fst_integral hfint]
    exact integral_congr_ae (hae.mono fun z hz => congrArg Prod.fst hz)
  have h2 : (∫ z, sliceMap Q C N k₀ z ∂μ).2 = 0 := by
    ext x
    rw [integral_snd_apply hfint x, Pi.zero_apply, ← hbal (unitAt x.1)]
    exact integral_congr_ae (hae.mono fun z hz => congrFun (congrArg Prod.snd hz) x)
  have h3 : (y, (0 : GridPt n N → ℝ)) = ∫ z, sliceMap Q C N k₀ z ∂μ := Prod.ext h1.symm h2.symm
  rw [h3]; exact hmain

omit [TopologicalSpace U] [CompactSpace U] [BorelSpace U] in
lemma mem_outer_of_slice [MeasurableSingletonClass U] {Q : U → Matrix (Fin n) (Fin n) ℝ}
    {C : U → Vec n →ₗ[ℝ] F} {N : ℕ} {y : F} (hy : (y, (0 : GridPt n N → ℝ)) ∈ sliceBody Q C N) :
    y ∈ outerRegion Q C N := by
  obtain ⟨ι, _, w, k, u, hw0, hw1, hk, hbal, rfl⟩ := exists_atoms_of_slice hy
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  exact mem_outer_of_finite (fun a => (hw0 a).le) hw1 hk u hbal

lemma outer_eq_slice (hn : 1 ≤ n) [MeasurableSingletonClass U] {Q : U → Matrix (Fin n) (Fin n) ℝ}
    {C : U → Vec n →ₗ[ℝ] F} (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) :
    outerRegion Q C N = (LinearMap.inl ℝ F (GridPt n N → ℝ)) ⁻¹' sliceBody Q C N :=
  Subset.antisymm (fun _ hy => slice_of_mem_outer hn hQc hCc hy) fun _ hy => mem_outer_of_slice hy

lemma outer_convex (hn : 1 ≤ n) [MeasurableSingletonClass U] {Q : U → Matrix (Fin n) (Fin n) ℝ}
    {C : U → Vec n →ₗ[ℝ] F} (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) :
    Convex ℝ (outerRegion Q C N) := by
  rw [outer_eq_slice hn hQc hCc]; exact (convex_convexHull ℝ _).linear_preimage _

lemma outer_isCompact (hn : 1 ≤ n) [MeasurableSingletonClass U] {Q : U → Matrix (Fin n) (Fin n) ℝ}
    {C : U → Vec n →ₗ[ℝ] F} (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) :
    IsCompact (outerRegion Q C N) := by
  have h : outerRegion Q C N = Prod.fst '' (sliceBody Q C N ∩ Prod.snd ⁻¹' {0}) := by
    rw [outer_eq_slice hn hQc hCc]
    ext y
    constructor
    · intro hy; exact ⟨(y, 0), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hb
      subst hb; exact hab
  rw [h]
  exact ((isCompact_sliceBody hQc hCc N).inter_right (isClosed_singleton.preimage continuous_snd)).image
    continuous_fst

end Compact

/-! ## The region is contained in every outer region -/

section Inclusion

variable [FiniteDimensional ℝ F]

lemma continuous_weight (k : Fin n → ℕ) : Continuous fun p : Vec n => bernsteinWeight p k := by
  unfold bernsteinWeight; fun_prop

/-- One hold: the output and the change of the weights are the duration times a point of the body. -/
lemma hold_mem {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u)) (C : U → Vec n →ₗ[ℝ] F)
    (N : ℕ) (hcl : IsClosed (sliceBody Q C (N + 1))) (u : U) {t : ℝ} (ht : 0 < t) {p : Vec n}
    (hp : IsProb p) : ∃ b ∈ sliceBody Q C (N + 1),
      (∫ s in (0 : ℝ)..t, C u (flow (Q u) s p), fun z : GridPt n (N + 1) =>
        bernsteinWeight (flow (Q u) t p) z.1 - bernsteinWeight p z.1) = t • b := by
  let g : ℝ → F × (GridPt n (N + 1) → ℝ) := fun s =>
    ∑ k : GridPt n (N + 1), bernsteinWeight (flow (Q u) s p) k.1 • slicePoint Q C (N + 1) k.1 u
  have hgc : Continuous g := continuous_finsetSum _ fun k _ =>
    ((continuous_weight k.1).comp (continuous_flow (Q u) p)).smul continuous_const
  have hg1 : ∀ s, 0 ≤ s → (g s).1 = C u (flow (Q u) s p) := by
    intro s hs
    rw [linear_expectation N ((hQ u).flow_prob hs hp).2 (C u), ← Finset.sum_coe_sort (grid n (N + 1))]
    simp only [g, Prod.fst_sum]; rfl
  have hg2 : ∀ s (z : GridPt n (N + 1)), HasDerivAt (fun s => bernsteinWeight (flow (Q u) s p) z.1)
      ((g s).2 z) s := by
    intro s z
    have h1 := (hasFDerivAt_bernstein N (unitAt z.1) (flow (Q u) s p)).1.comp_hasDerivAt s
      (hasDerivAt_flow (Q u) p s)
    have h2 : (g s).2 z = fderiv ℝ (bernstein (N + 1) (unitAt z.1)) (flow (Q u) s p)
        (Q u *ᵥ flow (Q u) s p) := by
      rw [(hasFDerivAt_bernstein N (unitAt z.1) (flow (Q u) s p)).2,
        ← sum_weight_replicaGen (Q u) (hQ u).column_sum, ← Finset.sum_coe_sort (grid n (N + 1))]
      simp only [g, Prod.snd_sum, Finset.sum_apply]; rfl
    rw [h2]
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact (bernstein_unitAt _ z.2).symm
  have hgm : ∀ s, 0 ≤ s → g s ∈ sliceBody Q C (N + 1) := by
    intro s hs
    have hq := (hQ u).flow_prob hs hp
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => weight_nonneg hq.1 k.1) ?_
      fun k _ => slicePoint_mem Q C k.2 u
    rw [Finset.sum_coe_sort (grid n (N + 1)) fun k => bernsteinWeight (flow (Q u) s p) k, sum_weight, hq.2,
      one_pow]
  have hint : IntervalIntegrable g volume 0 t := hgc.intervalIntegrable _ _
  refine ⟨⨍ s in (0 : ℝ)..t, g s, ?_, ?_⟩
  · refine (convex_convexHull ℝ _).set_average_mem hcl ?_ ?_ ?_ ?_
    · rw [uIoc_of_le ht.le, Real.volume_Ioc]; simpa using ht
    · rw [uIoc_of_le ht.le, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le ht.le] at hs
      exact hgm s hs.1.le
    · exact (intervalIntegrable_iff.1 hint)
  · rw [interval_average_eq, sub_zero, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have : CompleteSpace F := FiniteDimensional.complete ℝ F
    refine Prod.ext ?_ ?_
    · have h1 := (ContinuousLinearMap.fst ℝ F (GridPt n (N + 1) → ℝ)).intervalIntegral_comp_comm hint
      change _ = (∫ s in (0 : ℝ)..t, g s).1 at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.le] at hs
      exact (hg1 s hs.1).symm
    · ext z
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GridPt n (N + 1) => ℝ) z).comp
        (ContinuousLinearMap.snd ℝ F (GridPt n (N + 1) → ℝ))).intervalIntegral_comp_comm hint
      change _ = (∫ s in (0 : ℝ)..t, g s).2 z at h1
      rw [← h1]
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (f := fun s => bernsteinWeight (flow (Q u) s p) z.1) (f' := fun s => (g s).2 z)
        (fun s _ => hg2 s z) (Continuous.intervalIntegrable (by
          exact (continuous_apply z).comp (continuous_snd.comp hgc)) _ _)
      rw [flow_zero] at h2
      exact h2.symm

/-- A word: the output and the change of the weights are the duration times a point of the body. -/
lemma word_mem {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u)) (C : U → Vec n →ₗ[ℝ] F)
    (N : ℕ) (hcl : IsClosed (sliceBody Q C (N + 1))) (hne : (sliceBody Q C (N + 1)).Nonempty) (w : Word U)
    {p : Vec n} (hp : IsProb p) : ∃ b ∈ sliceBody Q C (N + 1),
      (totalOutput Q C w p, fun z : GridPt n (N + 1) =>
        bernsteinWeight (finalState Q w p) z.1 - bernsteinWeight p z.1) = duration w • b := by
  induction w generalizing p with
  | nil =>
    obtain ⟨b, hb⟩ := hne
    refine ⟨b, hb, ?_⟩
    rw [duration_nil, zero_smul]
    refine Prod.ext rfl ?_
    ext z; simp [finalState]
  | cons a w ih =>
    have ht : (0 : ℝ) < a.2 := a.2.2
    obtain ⟨b₁, hb₁, h₁⟩ := hold_mem hQ C N hcl a.1 ht hp
    obtain ⟨b₂, hb₂, h₂⟩ := ih ((hQ a.1).flow_prob ht.le hp)
    have hd : 0 < (a.2 : ℝ) + duration w := add_pos_of_pos_of_nonneg ht (duration_nonneg w)
    refine ⟨((a.2 : ℝ) / (a.2 + duration w)) • b₁ + (duration w / (a.2 + duration w)) • b₂,
      (convex_convexHull ℝ _) hb₁ hb₂ (by positivity) (div_nonneg (duration_nonneg w) hd.le)
        (by rw [← add_div, div_self hd.ne']), ?_⟩
    rw [duration_cons, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne',
      ← h₁, ← h₂]
    refine Prod.ext rfl ?_
    ext z
    simp only [finalState, Prod.snd_add, Pi.add_apply]; ring

variable [TopologicalSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSingletonClass U]

lemma region_subset_outer (hn : 1 ≤ n) {Q : U → Matrix (Fin n) (Fin n) ℝ} {C : U → Vec n →ₗ[ℝ] F}
    (hQ : ∀ u, IsGenerator (Q u)) (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) {N : ℕ}
    (hN : 1 ≤ N) : region Q C ⊆ outerRegion Q C N := by
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine closure_minimal ?_ (outer_isCompact hn hQc hCc _).isClosed
  rintro y ⟨w, p, hw, -, hp, hper, rfl⟩
  obtain ⟨k₀, hk₀⟩ := grid_nonempty hn (N + 1)
  obtain ⟨b, hb, h⟩ := word_mem hQ C N (isCompact_sliceBody hQc hCc _).isClosed
    ⟨_, slicePoint_mem Q C hk₀ (Classical.arbitrary U)⟩ w hp
  refine mem_outer_of_slice ?_
  have hd := (duration_pos hw).ne'
  have h1 : b = ((duration w)⁻¹ • totalOutput Q C w p, (0 : GridPt n (N + 1) → ℝ)) := by
    have h2 : b = (duration w)⁻¹ • (duration w • b) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [h2, ← h, hper]
    refine Prod.ext rfl ?_
    ext z; simp
  rw [← h1]; exact hb

end Inclusion

end

end NoPumping
