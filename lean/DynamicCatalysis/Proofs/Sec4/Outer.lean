-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Programs
public import DynamicCatalysis.Proofs.Core.Words

/-! # Section 4: replica chains, their stationary laws and points of the outer region -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The replica generator on the grid -/

/-- One particle jumps from `i` to `j`. -/
abbrev jump (k : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  k - (Pi.single i 1 : Fin n → ℕ) + (Pi.single j 1 : Fin n → ℕ)

lemma jump_mem {N : ℕ} {k : Fin n → ℕ} (hk : k ∈ grid n N) {i : Fin n} (hi : k i ≠ 0) (j : Fin n) :
    jump k i j ∈ grid n N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
    refine ⟨N - 1, ?_⟩
    have h1 : k i ≤ ∑ i, k i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [mem_grid.1 hk] at h1; omega
  exact add_single_mem (sub_single_mem hk hi) j

/-- On the grid the replica generator sees only the values on the grid. -/
lemma replicaGen_congr {A : Matrix (Fin n) (Fin n) ℝ} {N : ℕ} {φ ψ : (Fin n → ℕ) → ℝ}
    (h : ∀ k ∈ grid n N, φ k = ψ k) {k : Fin n → ℕ} (hk : k ∈ grid n N) :
    replicaGen A φ k = replicaGen A ψ k := by
  unfold replicaGen
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rfl
  · by_cases hi : k i = 0
    · simp [hi]
    · rw [h k hk, h _ (jump_mem hk hi j)]

lemma replicaGen_add (A : Matrix (Fin n) (Fin n) ℝ) (φ ψ : (Fin n → ℕ) → ℝ) (k : Fin n → ℕ) :
    replicaGen A (φ + ψ) k = replicaGen A φ k + replicaGen A ψ k := by
  unfold replicaGen
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · simp only [Pi.add_apply]; ring

lemma replicaGen_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (φ : (Fin n → ℕ) → ℝ) (k : Fin n → ℕ) :
    replicaGen A (c • φ) k = c * replicaGen A φ k := by
  unfold replicaGen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The maximum principle. -/
lemma replicaGen_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {N : ℕ}
    {φ : (Fin n → ℕ) → ℝ} {k : Fin n → ℕ} (hk : k ∈ grid n N) (hmax : ∀ l ∈ grid n N, φ l ≤ φ k) :
    replicaGen A φ k ≤ 0 := by
  unfold replicaGen
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  split_ifs with hij
  · exact le_rfl
  · by_cases hi : k i = 0
    · simp [hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (hA.rate_nonneg i j hij))
        (sub_nonpos.2 (hmax _ (jump_mem hk hi j)))

/-- The replica generator for functions of real coordinates: no truncated subtraction. -/
lemma replicaGen_real (A : Matrix (Fin n) (Fin n) ℝ) (g : Vec n → ℝ) (k : Fin n → ℕ) :
    replicaGen A (fun k => g fun l => (k l : ℝ)) k = ∑ i, ∑ j, if i = j then 0 else
      (k i : ℝ) * A j i * (g (fun l => (k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l) -
        g fun l => (k l : ℝ)) := by
  unfold replicaGen
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rfl
  · by_cases hi : k i = 0
    · simp [hi]
    · have hfun : (fun l => ((jump k i j l : ℕ) : ℝ)) =
          fun l => (k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l := ?_
      · change (k i : ℝ) * A j i * (g (fun l => ((jump k i j l : ℕ) : ℝ)) - _) = _
        rw [hfun]
      ext l
      have h1 : (Pi.single i 1 : Fin n → ℕ) l ≤ k l := by
        by_cases hl : l = i
        · subst hl; simp; omega
        · simp [Pi.single_eq_of_ne hl]
      have h2 : ∀ m : Fin n, (((Pi.single m 1 : Fin n → ℕ) l : ℕ) : ℝ) = (Pi.single m 1 : Vec n) l := by
        intro m
        by_cases hl : l = m
        · subst hl; simp
        · simp [Pi.single_eq_of_ne hl]
      simp only [jump, Pi.add_apply, Pi.sub_apply]
      rw [Nat.cast_add, Nat.cast_sub h1, h2, h2]

lemma grid_nonempty (hn : 1 ≤ n) (N : ℕ) : (grid n N).Nonempty :=
  ⟨Pi.single ⟨0, hn⟩ N, by rw [mem_grid]; simp⟩

/-! ## Stationary laws of finite chains -/

/-- A linear operator with the maximum principle has a stationary probability vector. -/
lemma exists_stationary {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hmax : ∀ φ : ι → ℝ, ∃ x, L φ x ≤ 0) :
    ∃ ν : ι → ℝ, (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧ ∀ φ, ∑ i, ν i * L φ i = 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w y => ∑ x, w x * L (Pi.single y 1) x
      map_add' := fun v w => by ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by ext y; simp [Finset.mul_sum, mul_assoc] }
  have hL : ∀ φ x, L φ x = ∑ y, φ y * L (Pi.single y 1) x := by
    intro φ x
    conv_lhs => rw [show φ = ∑ y, φ y • (Pi.single y 1 : ι → ℝ) from by
      ext z; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul]; rfl
  have hT : ∀ w φ, ∑ y, φ y * T w y = ∑ x, w x * L φ x := by
    intro w φ
    simp only [hL φ, Finset.mul_sum]
    change ∑ y, φ y * ∑ x, w x * L (Pi.single y 1) x = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  by_cases h0 : (0 : ι → ℝ) ∈ T '' stdSimplex ℝ ι
  · obtain ⟨ν, hν, hν0⟩ := h0
    refine ⟨ν, hν.1, hν.2, fun φ => ?_⟩
    rw [← hT, hν0]; simp
  · exfalso
    have hcomp : IsCompact (T '' stdSimplex ℝ ι) :=
      (isCompact_stdSimplex ℝ ι).image T.continuous_of_finiteDimensional
    obtain ⟨f, u, hf0, hf⟩ := geometric_hahn_banach_point_closed
      ((convex_stdSimplex ℝ ι).linear_image T) hcomp.isClosed h0
    rw [map_zero] at hf0
    obtain ⟨x, hx⟩ := hmax fun y => f (Pi.single y 1)
    have h1 := hf (T (Pi.single x 1)) ⟨_, single_mem_stdSimplex ℝ x, rfl⟩
    have h2 : f (T (Pi.single x 1)) = ∑ y, f (Pi.single y 1) * T (Pi.single x 1) y := by
      conv_lhs => rw [show T (Pi.single x 1) = ∑ y, T (Pi.single x 1) y • (Pi.single y 1 : ι → ℝ) from by
        ext z; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, mul_comm]
    rw [h2, hT] at h1
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    linarith

/-! ## Finite measures of the outer region -/

section Finite

variable [MeasurableSpace U] [MeasurableSingletonClass U]

/-- The integral with respect to a finite sum of point masses. -/
lemma integral_sum_dirac {Z ι G : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (z : ι → Z)
    (f : Z → G) : ∫ x, f x ∂(∑ a, ENNReal.ofReal (w a) • Measure.dirac (z a)) = ∑ a, w a • f (z a) := by
  have h1 : ∀ a ∈ Finset.univ, Integrable f (ENNReal.ofReal (w a) • Measure.dirac (z a)) := fun a _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw a)]

/-- A finite combination of points `(x, u)` that satisfies the balance equations gives a point of the
outer region. -/
lemma mem_outer_of_finite {ι : Type*} [Fintype ι] {Q : U → Matrix (Fin n) (Fin n) ℝ}
    {C : U → Vec n →ₗ[ℝ] F} [CompleteSpace F] {N : ℕ} {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    {x : ι → Fin n → ℕ} (hx : ∀ a, x a ∈ grid n N) (u : ι → U)
    (hbal : ∀ φ, ∑ a, w a * replicaGen (Q (u a)) φ (x a) = 0) :
    ∑ a, w a • C (u a) (frequency N (x a)) ∈ outerRegion Q C N := by
  classical
  let μ : Measure ((Fin n → ℕ) × U) := ∑ a, ENNReal.ofReal (w a) • Measure.dirac (x a, u a)
  refine ⟨μ, ⟨?_⟩, ?_, fun φ => ?_, ?_⟩
  · simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hw a, hw1, ENNReal.ofReal_one]
  · have hmeas : MeasurableSet {z : (Fin n → ℕ) × U | z.1 ∈ grid n N} :=
      measurable_fst (Finset.measurableSet (grid n N))
    rw [ae_iff]
    have h2 : {z : (Fin n → ℕ) × U | ¬ z.1 ∈ grid n N} = {z : (Fin n → ℕ) × U | z.1 ∈ grid n N}ᶜ := rfl
    rw [h2]
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Measure.dirac_apply' _ hmeas.compl, indicator_of_notMem (by simpa using hx a), mul_zero]
  · rw [integral_sum_dirac hw]; simpa using hbal φ
  · rw [integral_sum_dirac hw]

end Finite

end NoPumping
