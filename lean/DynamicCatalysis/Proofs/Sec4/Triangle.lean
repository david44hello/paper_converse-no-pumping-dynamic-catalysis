-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Outer

/-! # Theorem 4.3 (1): the reversible triangle -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

/-! ## The region is `{0}` -/

lemma triangleRate_pos (u : Fin 2) : 0 < triangleRate u := by fin_cases u <;> simp [triangleRate]

lemma isGenerator_triangle {r : ℝ} (hr : 0 < r) : IsGenerator (triangleGen r) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [triangleGen, hr.le]
  · intro i
    fin_cases i <;> simp [triangleGen, Fin.sum_univ_three] <;> ring

lemma isIrreducible_triangle {r : ℝ} (hr : 0 < r) : IsIrreducible (triangleGen r) := by
  intro i j
  by_cases hij : i = j
  · rw [hij]
  · refine Relation.ReflTransGen.single ⟨hij, ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [triangleGen]

/-- The uniform state. -/
noncomputable def uniform3 : Vec 3 := fun _ => 1 / 3

lemma uniform3_prob : IsProb uniform3 := ⟨fun _ => by norm_num [uniform3], by simp [uniform3]⟩

lemma triangle_uniform (r : ℝ) : triangleGen r *ᵥ uniform3 = 0 := by
  ext i
  fin_cases i <;> simp [triangleGen, uniform3, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma flow_eq_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {p : Vec n} (h : A *ᵥ p = 0) (t : ℝ) :
    flow A t p = p :=
  (eq_flow_of_hasDerivAt A (fun _ => p) (fun t => by simpa [h] using hasDerivAt_const t p) t).symm

lemma triangle_current (r s : ℝ) (i j : Fin 3) : scalarCurrent (triangleGen r) s i j uniform3 = 0 := by
  have h : ∀ i j, triangleGen r i j = triangleGen r j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [triangleGen]
  simp only [scalarCurrent, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  change s • (uniform3 i * triangleGen r j i - uniform3 j * triangleGen r i j) = 0
  rw [h i j]; simp [uniform3]

theorem triangle_region (i j : Fin 3) : region (fun u => triangleGen (triangleRate u))
    (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 i j) = {0} := by
  set Q : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun u => triangleGen (triangleRate u) with hQdef
  set C : Fin 2 → Vec 3 →ₗ[ℝ] ℝ := fun u => scalarCurrent (triangleGen (triangleRate u)) 1 i j with hCdef
  have hQ : ∀ u, IsGenerator (Q u) := fun u => isGenerator_triangle (triangleRate_pos u)
  have hirr : ∀ u, IsIrreducible (Q u) := fun u => isIrreducible_triangle (triangleRate_pos u)
  have hfix : ∀ w : Word (Fin 2), finalState Q w uniform3 = uniform3 := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih => rw [finalState, flow_eq_self (triangle_uniform _), ih]
  have hout : ∀ w : Word (Fin 2), totalOutput Q C w uniform3 = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [totalOutput, flow_eq_self (triangle_uniform _), ih]
      have : ∀ s, C a.1 (flow (Q a.1) s uniform3) = 0 := fun s => by
        rw [flow_eq_self (triangle_uniform _)]; exact triangle_current _ _ _ _
      simp [this]
  have hA : attainable Q C = {0} := by
    ext y
    constructor
    · rintro ⟨w, p, hw, -, hp, hper, rfl⟩
      have h1 := (existsUnique_periodic (by norm_num) hQ hirr hw).unique ⟨hp, hper⟩ ⟨uniform3_prob, hfix w⟩
      rw [h1, hout w, smul_zero]; rfl
    · intro hy
      rw [mem_singleton_iff] at hy
      exact ⟨[(0, ⟨1, one_pos⟩)], uniform3, by simp, trivial, uniform3_prob, hfix _, by rw [hout, hy, smul_zero]⟩
  rw [region, hA, closure_singleton]

/-! ## The feedback chain -/

/-- The feedback: the fast setting while state 1 has at least as many particles as state 2. -/
def feedback (k : Fin 3 → ℕ) : Fin 2 := if k 1 ≤ k 0 then 1 else 0

/-- The difference `k₁ - k₂`. -/
noncomputable def gap (k : Fin 3 → ℕ) : ℝ := (k 0 : ℝ) - k 1

lemma feedback_cases (k : Fin 3 → ℕ) : (triangleRate (feedback k) = 3 / 2 ∧ 0 ≤ gap k) ∨
    (triangleRate (feedback k) = 1 / 2 ∧ gap k < 0) := by
  unfold feedback gap
  split_ifs with h
  · left; exact ⟨by simp [triangleRate], sub_nonneg.2 (by exact_mod_cast h)⟩
  · right; exact ⟨by simp [triangleRate], sub_neg.2 (by exact_mod_cast not_le.1 h)⟩

lemma replica_gap (r : ℝ) (k : Fin 3 → ℕ) :
    replicaGen (triangleGen r) gap k = -(1 + 2 * r) * gap k := by
  have h := replicaGen_real (triangleGen r) (fun v => v 0 - v 1) k
  unfold gap
  rw [h]
  simp [Fin.sum_univ_three, triangleGen, Pi.single_apply]
  ring

lemma replica_gap2 (r : ℝ) (k : Fin 3 → ℕ) :
    replicaGen (triangleGen r) (fun k => gap k ^ 2) k =
      -2 * (1 + 2 * r) * gap k ^ 2 + (4 * r + 1) * ((k 0 : ℝ) + k 1) + 2 * k 2 := by
  have h := replicaGen_real (triangleGen r) (fun v => (v 0 - v 1) ^ 2) k
  unfold gap
  rw [h]
  simp [Fin.sum_univ_three, triangleGen, Pi.single_apply]
  ring

lemma replica_gap4 (r : ℝ) (k : Fin 3 → ℕ) :
    replicaGen (triangleGen r) (fun k => gap k ^ 4) k =
      -(8 * r + 4) * gap k ^ 4 +
        gap k ^ 2 * ((24 * r + 6) * ((k 0 : ℝ) + k 1) + 12 * k 2 - 32 * r - 4) +
        (16 * r + 1) * ((k 0 : ℝ) + k 1) + 2 * k 2 := by
  have h := replicaGen_real (triangleGen r) (fun v => (v 0 - v 1) ^ 4) k
  unfold gap
  rw [h]
  simp [Fin.sum_univ_three, triangleGen, Pi.single_apply]
  ring

/-- `t ≥ (3/(2s)) t² - t⁴/(2 s³)` for `t ≥ 0`. -/
lemma abs_lower {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    3 / (2 * s) * t ^ 2 - t ^ 4 / (2 * s ^ 3) ≤ t := by
  have h : t - (3 / (2 * s) * t ^ 2 - t ^ 4 / (2 * s ^ 3)) =
      t * (t - s) ^ 2 * (t + 2 * s) / (2 * s ^ 3) := by field_simp; ring
  have : 0 ≤ t * (t - s) ^ 2 * (t + 2 * s) / (2 * s ^ 3) := by positivity
  linarith

theorem theorem_4_3_triangle_proof :
    (∀ i j, region (fun u => triangleGen (triangleRate u))
        (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 i j) = {0}) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ J ∈ outerRegion (fun u => triangleGen (triangleRate u))
        (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 0 1) N,
        1 / (48 * Real.sqrt (20 * N)) ≤ J := by
  refine ⟨triangle_region, fun N hN => ?_⟩
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ : ∀ k, IsGenerator (triangleGen (triangleRate (feedback k))) := fun k =>
    isGenerator_triangle (triangleRate_pos _)
  let ι := {k // k ∈ grid 3 N}
  haveI : Nonempty ι := (grid_nonempty (by norm_num) N).to_subtype
  let ext0 : (ι → ℝ) → (Fin 3 → ℕ) → ℝ := fun φ k => if h : k ∈ grid 3 N then φ ⟨k, h⟩ else 0
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun φ k => replicaGen (triangleGen (triangleRate (feedback k.1))) (ext0 φ) k.1
      map_add' := fun φ ψ => by
        ext k
        rw [show ext0 (φ + ψ) = ext0 φ + ext0 ψ from by
          ext l; simp only [ext0, Pi.add_apply]; split_ifs <;> simp]
        exact replicaGen_add _ _ _ _
      map_smul' := fun c φ => by
        ext k
        rw [show ext0 (c • φ) = c • ext0 φ from by
          ext l; simp only [ext0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp]
        exact replicaGen_smul _ _ _ _ }
  obtain ⟨ν, hν0, hν1, hνL⟩ := exists_stationary L fun φ => by
    obtain ⟨k, hk⟩ := Finite.exists_max φ
    refine ⟨k, replicaGen_nonpos (hQ _) k.2 fun l hl => ?_⟩
    simp only [ext0, dite_eq_left hl, dite_eq_left k.2]; exact hk ⟨l, hl⟩
  have hbal : ∀ φ : (Fin 3 → ℕ) → ℝ,
      ∑ k : ι, ν k * replicaGen (triangleGen (triangleRate (feedback k.1))) φ k.1 = 0 := by
    intro φ
    rw [← hνL fun k => φ k.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact replicaGen_congr (N := N) (fun l hl => by simp only [ext0, dite_eq_left hl]) k.2
  have hmem := mem_outer_of_finite (Q := fun u => triangleGen (triangleRate u))
    (C := fun u => scalarCurrent (triangleGen (triangleRate u)) 1 0 1) hν0 hν1
    (fun k : ι => k.2) (fun k => feedback k.1) hbal
  refine ⟨_, hmem, ?_⟩
  -- expectations
  have hsum : ∀ k : ι, ((k.1 0 : ℝ) + k.1 1) + k.1 2 = N := fun k => by
    have := mem_grid.1 k.2
    rw [Fin.sum_univ_three] at this; exact_mod_cast this
  have hE : ∀ f g : ι → ℝ, (∀ k, f k ≤ g k) → ∑ k, ν k * f k ≤ ∑ k, ν k * g k := fun f g h =>
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hν0 k)
  have hconst : ∀ c : ℝ, ∑ k, ν k * c = c := fun c => by rw [← Finset.sum_mul, hν1, one_mul]
  set E1 := ∑ k : ι, ν k * |gap k.1| with hE1
  set E2 := ∑ k : ι, ν k * gap k.1 ^ 2 with hE2
  set E4 := ∑ k : ι, ν k * gap k.1 ^ 4 with hE4
  have h1 := hbal gap
  have h2 := hbal fun k => gap k ^ 2
  have h4 := hbal fun k => gap k ^ 4
  simp only [replica_gap, replica_gap2, replica_gap4] at h1 h2 h4
  -- the second moment from below and from above
  have h2low : N / 4 ≤ E2 := by
    have := hE (fun k => -8 * gap k.1 ^ 2 + 2 * N) _ fun k => by
      show -8 * gap k.1 ^ 2 + 2 * N ≤ -2 * (1 + 2 * triangleRate (feedback k.1)) * gap k.1 ^ 2 +
        (4 * triangleRate (feedback k.1) + 1) * ((k.1 0 : ℝ) + k.1 1) + 2 * k.1 2
      have h3 := hsum k
      have h5 : (0 : ℝ) ≤ (k.1 0 : ℝ) + k.1 1 := by positivity
      rcases feedback_cases k.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg (gap k.1)]
    rw [h2] at this
    simp only [mul_add, Finset.sum_add_distrib, hconst] at this
    have h6 : ∑ k : ι, ν k * (-8 * gap k.1 ^ 2) = -8 * E2 := by
      rw [hE2, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h6] at this; linarith
  have h2upp : E2 ≤ 7 * N / 4 := by
    have := hE _ (fun k => -4 * gap k.1 ^ 2 + 7 * N) fun k => by
      show -2 * (1 + 2 * triangleRate (feedback k.1)) * gap k.1 ^ 2 +
        (4 * triangleRate (feedback k.1) + 1) * ((k.1 0 : ℝ) + k.1 1) + 2 * k.1 2 ≤
          -4 * gap k.1 ^ 2 + 7 * N
      have h3 := hsum k
      have h5 : (0 : ℝ) ≤ (k.1 0 : ℝ) + k.1 1 := by positivity
      have h7 : (0 : ℝ) ≤ k.1 2 := by positivity
      rcases feedback_cases k.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg (gap k.1)]
    rw [h2] at this
    simp only [mul_add, Finset.sum_add_distrib, hconst] at this
    have h6 : ∑ k : ι, ν k * (-4 * gap k.1 ^ 2) = -4 * E2 := by
      rw [hE2, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h6] at this; linarith
  -- the fourth moment from above
  have h4upp : 8 * E4 ≤ 42 * N * E2 + 25 * N := by
    have := hE _ (fun k => -8 * gap k.1 ^ 4 + 42 * N * gap k.1 ^ 2 + 25 * N) fun k => by
      show -(8 * triangleRate (feedback k.1) + 4) * gap k.1 ^ 4 +
        gap k.1 ^ 2 * ((24 * triangleRate (feedback k.1) + 6) * ((k.1 0 : ℝ) + k.1 1) + 12 * k.1 2 -
          32 * triangleRate (feedback k.1) - 4) +
        (16 * triangleRate (feedback k.1) + 1) * ((k.1 0 : ℝ) + k.1 1) + 2 * k.1 2 ≤ _
      have h3 := hsum k
      have h5 : (0 : ℝ) ≤ (k.1 0 : ℝ) + k.1 1 := by positivity
      have h7 : (0 : ℝ) ≤ k.1 2 := by positivity
      have h8 : 0 ≤ gap k.1 ^ 4 := by positivity
      have h9 := sq_nonneg (gap k.1)
      have h10 : gap k.1 ^ 2 * ((24 * triangleRate (feedback k.1) + 6) * ((k.1 0 : ℝ) + k.1 1) + 12 * k.1 2 -
          32 * triangleRate (feedback k.1) - 4) ≤ gap k.1 ^ 2 * (42 * N) := by
        refine mul_le_mul_of_nonneg_left ?_ h9
        rcases feedback_cases k.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
      rcases feedback_cases k.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h10 ⊢ <;> linarith
    rw [h4] at this
    simp only [mul_add, Finset.sum_add_distrib, hconst] at this
    have h6 : ∑ k : ι, ν k * (-8 * gap k.1 ^ 4) = -8 * E4 := by
      rw [hE4, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h7 : ∑ k : ι, ν k * (42 * N * gap k.1 ^ 2) = 42 * N * E2 := by
      rw [hE2, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h6, h7] at this; linarith
  -- the current
  have hcur : ∑ k : ι, ν k • scalarCurrent (triangleGen (triangleRate (feedback k.1))) 1 0 1
      (frequency N k.1) = E1 / (6 * N) := by
    have h5 : ∀ k : ι, scalarCurrent (triangleGen (triangleRate (feedback k.1))) 1 0 1 (frequency N k.1) =
        (1 / (3 * N)) * ((1 + 2 * triangleRate (feedback k.1)) * gap k.1) + |gap k.1| / (6 * N) := by
      intro k
      have h6 : scalarCurrent (triangleGen (triangleRate (feedback k.1))) 1 0 1 (frequency N k.1) =
          triangleRate (feedback k.1) * gap k.1 / N := by
        simp only [scalarCurrent, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, one_smul]
        change frequency N k.1 0 * triangleGen _ 1 0 - frequency N k.1 1 * triangleGen _ 0 1 = _
        simp [triangleGen, frequency, gap]; ring
      rw [h6]
      rcases feedback_cases k.1 with ⟨h, hg⟩ | ⟨h, hg⟩
      · rw [h, abs_of_nonneg hg]; field_simp; ring
      · rw [h, abs_of_neg hg]; field_simp; ring
    simp only [h5, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h7 : ∑ k : ι, ν k * (1 / (3 * N) * ((1 + 2 * triangleRate (feedback k.1)) * gap k.1)) = 0 := by
      have h8 : ∑ k : ι, ν k * (1 / (3 * N) * ((1 + 2 * triangleRate (feedback k.1)) * gap k.1)) =
          -(1 / (3 * N)) * ∑ k : ι, ν k * (-(1 + 2 * triangleRate (feedback k.1)) * gap k.1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h8, h1, mul_zero]
    rw [h7, zero_add, hE1, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hcur]
  -- the first moment from below
  set q := Real.sqrt (20 * N) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = 20 * N := Real.sq_sqrt (by positivity)
  have hfirst : 3 / (2 * (2 * q)) * E2 - E4 / (2 * (2 * q) ^ 3) ≤ E1 := by
    have := hE (fun k => 3 / (2 * (2 * q)) * gap k.1 ^ 2 - gap k.1 ^ 4 / (2 * (2 * q) ^ 3))
      (fun k => |gap k.1|) fun k => by
        have h5 := abs_lower (s := 2 * q) (by positivity) (abs_nonneg (gap k.1))
        rwa [sq_abs, show |gap k.1| ^ 4 = gap k.1 ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] at h5
    refine le_trans (le_of_eq ?_) this
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hE2, hE4, Finset.mul_sum, Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  have hNq : (N : ℝ) = q ^ 2 / 20 := by rw [hq2]; ring
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hE4N : E4 ≤ 25 / 2 * N ^ 2 := by nlinarith
  have hgoal : q / 160 ≤ E1 := by
    refine le_trans ?_ hfirst
    have h5 : 3 / (2 * (2 * q)) * (N / 4) ≤ 3 / (2 * (2 * q)) * E2 :=
      mul_le_mul_of_nonneg_left h2low (by positivity)
    have h6 : E4 / (2 * (2 * q) ^ 3) ≤ 25 / 2 * N ^ 2 / (2 * (2 * q) ^ 3) :=
      div_le_div_of_nonneg_right hE4N (by positivity)
    have h7 : 3 / (2 * (2 * q)) * (N / 4) = 3 * q / 320 := by rw [hNq]; field_simp; ring
    have h8 : 25 / 2 * (N : ℝ) ^ 2 / (2 * (2 * q) ^ 3) = q / 512 := by rw [hNq]; field_simp; ring
    rw [h7] at h5; rw [h8] at h6
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith

end NoPumping
