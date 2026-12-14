/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 4 Proofs: N-Replica Empirical-Histogram LP Hierarchy

Proves exact Bernstein-Handelman storage-function equivalence, uniform one-particle
deletion-kernel intertwining and finite-alphabet nesting, Dobrushin contraction
iteration and Hausdorff rate, reversible triangle `Ω(1/√N)` lower bound, and
parallel two-channel exact binomial sharpness.
-/

@[expose] public section

namespace DynamicCatalysis

noncomputable section

open Finset Filter

/-! ### Helper Combinatorics on `HistGrid` -/

private def addHist {n N : ℕ} (k : HistGrid n N) (r : Fin n) : HistGrid n (N + 1) :=
  let f : Fin n → Fin (N + 2) := fun s =>
    if s = r then ⟨(k.1 r : ℕ) + 1, by have := (k.1 r).2; omega⟩
    else ⟨(k.1 s : ℕ), by have := (k.1 s).2; omega⟩
  ⟨f, by
    have hr_mem : r ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ r
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hrest :
        ∑ s ∈ Finset.univ.erase r, (f s : ℕ) =
          ∑ s ∈ Finset.univ.erase r, (k.1 s : ℕ) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      simp [f, hsr]
    have hfr : (f r : ℕ) = (k.1 r : ℕ) + 1 := by simp [f]
    rw [hfr, hrest]
    have hk := k.2
    rw [← Finset.add_sum_erase _ _ hr_mem] at hk
    omega⟩

private lemma addHist_coord_self {n N : ℕ} (k : HistGrid n N) (r : Fin n) :
    ((addHist k r).1 r : ℕ) = (k.1 r : ℕ) + 1 := by
  simp [addHist]

private lemma addHist_coord_ne {n N : ℕ} (k : HistGrid n N) {r s : Fin n} (hsr : s ≠ r) :
    ((addHist k r).1 s : ℕ) = (k.1 s : ℕ) := by
  simp [addHist, hsr]

private lemma delHist_coord_self {n N : ℕ} (k : HistGrid n (N + 1)) (r : Fin n)
    (hr : 0 < (k.1 r : ℕ)) :
    ((delHist k r hr).1 r : ℕ) = (k.1 r : ℕ) - 1 := by
  simp [delHist]

private lemma delHist_coord_ne {n N : ℕ} (k : HistGrid n (N + 1)) {r s : Fin n}
    (hsr : s ≠ r) (hr : 0 < (k.1 r : ℕ)) :
    ((delHist k r hr).1 s : ℕ) = (k.1 s : ℕ) := by
  simp [delHist, hsr]

private lemma stepHist_coord_fst {n N : ℕ} (k : HistGrid n N) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) :
    ((stepHist k i j hij hi).1 i : ℕ) = (k.1 i : ℕ) - 1 := by
  simp [stepHist]

private lemma stepHist_coord_snd {n N : ℕ} (k : HistGrid n N) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) :
    ((stepHist k i j hij hi).1 j : ℕ) = (k.1 j : ℕ) + 1 := by
  simp [stepHist, hij.symm]

private lemma stepHist_coord_other {n N : ℕ} (k : HistGrid n N) {i j r : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) (hri : r ≠ i) (hrj : r ≠ j) :
    ((stepHist k i j hij hi).1 r : ℕ) = (k.1 r : ℕ) := by
  simp [stepHist, hri, hrj]

private lemma histGrid_ext {n N : ℕ} {k₁ k₂ : HistGrid n N}
    (h : ∀ r : Fin n, (k₁.1 r : ℕ) = (k₂.1 r : ℕ)) : k₁ = k₂ := by
  apply Subtype.ext
  funext r
  exact Fin.ext (h r)

private lemma delHist_addHist {n N : ℕ} (k : HistGrid n N) (r : Fin n)
    (hr : 0 < ((addHist k r).1 r : ℕ)) :
    delHist (addHist k r) r hr = k := by
  apply histGrid_ext
  intro s
  by_cases hsr : s = r
  · subst hsr
    rw [delHist_coord_self, addHist_coord_self]
    omega
  · rw [delHist_coord_ne _ hsr, addHist_coord_ne _ hsr]

private lemma addHist_delHist {n N : ℕ} (k : HistGrid n (N + 1)) (r : Fin n)
    (hr : 0 < (k.1 r : ℕ)) :
    addHist (delHist k r hr) r = k := by
  apply histGrid_ext
  intro s
  by_cases hsr : s = r
  · subst hsr
    rw [addHist_coord_self, delHist_coord_self]
    omega
  · rw [addHist_coord_ne _ hsr, delHist_coord_ne _ hsr]

private lemma stepHist_stepHist_cancel {n N : ℕ} (k : HistGrid n N) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ))
    (hj' : 0 < ((stepHist k i j hij hi).1 j : ℕ)) :
    stepHist (stepHist k i j hij hi) j i hij.symm hj' = k := by
  apply histGrid_ext
  intro r
  by_cases hri : r = i
  · subst hri
    rw [stepHist_coord_snd, stepHist_coord_fst]
    omega
  · by_cases hrj : r = j
    · subst hrj
      rw [stepHist_coord_fst, stepHist_coord_snd]
      omega
    · rw [stepHist_coord_other _ _ _ hrj hri, stepHist_coord_other _ _ _ hri hrj]

private lemma multWeight_addHist {n N : ℕ} (p : Fin n → ℝ) (k : HistGrid n N) (r : Fin n) :
    ((addHist k r).1 r : ℝ) * multWeight (N + 1) p (addHist k r) =
      ((N + 1 : ℕ) : ℝ) * p r * multWeight N p k := by
  unfold multWeight
  have hprod_fact :
      (∏ i : Fin n, (Nat.factorial ((addHist k r).1 i : ℕ) : ℝ)) =
        (((k.1 r : ℕ) + 1 : ℕ) : ℝ) * (∏ i : Fin n, (Nat.factorial (k.1 i : ℕ) : ℝ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase (s := Finset.univ)
        (f := fun i : Fin n => (Nat.factorial (k.1 i : ℕ) : ℝ)) (Finset.mem_univ r)]
    have hrest :
        ∏ i ∈ Finset.univ.erase r, (Nat.factorial ((addHist k r).1 i : ℕ) : ℝ) =
          ∏ i ∈ Finset.univ.erase r, (Nat.factorial (k.1 i : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [addHist_coord_ne _ (Finset.mem_erase.mp hi).1]
    rw [hrest, addHist_coord_self, Nat.factorial_succ, Nat.cast_mul]
    ring
  have hprod_pow :
      (∏ i : Fin n, p i ^ ((addHist k r).1 i : ℕ)) =
        p r * (∏ i : Fin n, p i ^ (k.1 i : ℕ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase (s := Finset.univ)
        (f := fun i : Fin n => p i ^ (k.1 i : ℕ)) (Finset.mem_univ r)]
    have hrest :
        ∏ i ∈ Finset.univ.erase r, p i ^ ((addHist k r).1 i : ℕ) =
          ∏ i ∈ Finset.univ.erase r, p i ^ (k.1 i : ℕ) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [addHist_coord_ne _ (Finset.mem_erase.mp hi).1]
    rw [hrest, addHist_coord_self, pow_succ']
    ring
  have hfact_pos : (∏ i : Fin n, (Nat.factorial (k.1 i : ℕ) : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkr1_ne : (((k.1 r : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [hprod_fact, hprod_pow, addHist_coord_self, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hfact_pos, hkr1_ne]

private lemma sum_multWeight_coord {n N : ℕ} (p : Fin n → ℝ) (r : Fin n) :
    ∑ k : HistGrid n (N + 1), (k.1 r : ℝ) * multWeight (N + 1) p k =
      ((N + 1 : ℕ) : ℝ) * p r * ∑ k' : HistGrid n N, multWeight N p k' := by
  have hfilter :
      ∑ k : HistGrid n (N + 1), (k.1 r : ℝ) * multWeight (N + 1) p k =
        ∑ k ∈ Finset.univ.filter (fun k : HistGrid n (N + 1) => 0 < (k.1 r : ℕ)),
          (k.1 r : ℝ) * multWeight (N + 1) p k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnot
    have hk0 : (k.1 r : ℕ) = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      omega
    simp [hk0]
  rw [hfilter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k' _ => addHist k' r) ?_ ?_ ?_ ?_
  · intro k' _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, addHist_coord_self]
    omega
  · intro k₁ _ k₂ _ heq
    have h1 : 0 < ((addHist k₁ r).1 r : ℕ) := by rw [addHist_coord_self]; omega
    have h2 : 0 < ((addHist k₂ r).1 r : ℕ) := by rw [addHist_coord_self]; omega
    calc k₁ = delHist (addHist k₁ r) r h1 := (delHist_addHist k₁ r h1).symm
      _ = delHist (addHist k₂ r) r h2 := by simp [heq]
      _ = k₂ := delHist_addHist k₂ r h2
  · intro k hk
    have hr : 0 < (k.1 r : ℕ) := (Finset.mem_filter.mp hk).2
    exact ⟨delHist k r hr, Finset.mem_univ _, addHist_delHist k r hr⟩
  · intro k' _
    exact (multWeight_addHist p k' r).symm

private lemma sum_multWeight_eq_pow {n : ℕ} :
    ∀ (N : ℕ) (p : Fin n → ℝ),
      ∑ k : HistGrid n N, multWeight N p k = (∑ i : Fin n, p i) ^ N := by
  intro N
  induction N with
  | zero =>
      intro p
      have huniq : ∀ k : HistGrid n 0, k = ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, by simp⟩ := by
        intro k
        apply histGrid_ext
        intro r
        have := (k.1 r).2
        omega
      have hcard : (Finset.univ : Finset (HistGrid n 0)) =
          {⟨fun _ => ⟨0, Nat.zero_lt_one⟩, by simp⟩} := by
        ext k
        simp [huniq k]
      rw [hcard, Finset.sum_singleton]
      simp [multWeight]
  | succ N ih =>
      intro p
      have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have htot :
          ((N + 1 : ℕ) : ℝ) * ∑ k : HistGrid n (N + 1), multWeight (N + 1) p k =
            ((N + 1 : ℕ) : ℝ) * (∑ r : Fin n, p r) * (∑ i : Fin n, p i) ^ N := by
        calc ((N + 1 : ℕ) : ℝ) * ∑ k : HistGrid n (N + 1), multWeight (N + 1) p k
            = ∑ k : HistGrid n (N + 1), (∑ r : Fin n, (k.1 r : ℝ)) * multWeight (N + 1) p k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk_sum : ∑ r : Fin n, (k.1 r : ℝ) = ((N + 1 : ℕ) : ℝ) := by
                exact_mod_cast k.2
              rw [hk_sum]
          _ = ∑ k : HistGrid n (N + 1), ∑ r : Fin n, (k.1 r : ℝ) * multWeight (N + 1) p k := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
          _ = ∑ r : Fin n, ∑ k : HistGrid n (N + 1), (k.1 r : ℝ) * multWeight (N + 1) p k :=
              Finset.sum_comm
          _ = ∑ r : Fin n, ((N + 1 : ℕ) : ℝ) * p r * ∑ k' : HistGrid n N, multWeight N p k' := by
              refine Finset.sum_congr rfl fun r _ => sum_multWeight_coord p r
          _ = ((N + 1 : ℕ) : ℝ) * (∑ r : Fin n, p r) * (∑ i : Fin n, p i) ^ N := by
              rw [ih p, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [pow_succ']
      exact mul_left_cancel₀ hN1_ne (by linarith)

/-! ### Theorem 4.1: Bernstein-Handelman Storage Equivalence -/

private lemma hasDerivAt_multWeight_update {n N : ℕ} (p : Fin n → ℝ)
    (k : HistGrid n N) (j : Fin n) :
    HasDerivAt
      (fun t => multWeight N (Function.update p j t) k)
      (((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
        (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1) *
          (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ))))
      (p j) := by
  let c : ℝ := (Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))
  let R : ℝ := ∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)
  have hfun : (fun t => multWeight N (Function.update p j t) k) =
      fun t => c * (t ^ (k.1 j : ℕ) * R) := by
    funext t
    unfold multWeight
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
  rw [hfun]
  have hd : HasDerivAt (fun t => t ^ (k.1 j : ℕ)) (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1))
      (p j) := hasDerivAt_pow (k.1 j : ℕ) (p j)
  simpa only [mul_assoc] using (hd.mul_const R).const_mul c

private lemma hasDerivAt_bernsteinPoly_update {n N : ℕ} (φ : HistGrid n N → ℝ)
    (p : Fin n → ℝ) (j : Fin n) :
    HasDerivAt
      (fun t => bernsteinPoly N φ (Function.update p j t))
      (∑ k : HistGrid n N,
        (((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
          (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1) *
            (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)))) * φ k)
      (p j) := by
  have hfun : (fun t => bernsteinPoly N φ (Function.update p j t)) =
      fun t => ∑ k : HistGrid n N, multWeight N (Function.update p j t) k * φ k := by
    funext t; rfl
  rw [hfun]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_multWeight_update p k j).mul_const (φ k)

private lemma multWeight_step_shift {n N : ℕ} (p : Fin n → ℝ) (k : HistGrid n N)
    {i j : Fin n} (hij : i ≠ j) (hj : 0 < (k.1 j : ℕ)) :
    p i * (((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
        (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1) *
          (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)))) =
      multWeight N p (stepHist k j i hij.symm hj) *
        ((stepHist k j i hij.symm hj).1 i : ℝ) := by
  set k' : HistGrid n N := stepHist k j i hij.symm hj
  have hkj : (k'.1 j : ℕ) = (k.1 j : ℕ) - 1 := stepHist_coord_fst k hij.symm hj
  have hki : (k'.1 i : ℕ) = (k.1 i : ℕ) + 1 := stepHist_coord_snd k hij.symm hj
  have hk_other : ∀ r ∈ (Finset.univ.erase j).erase i, (k'.1 r : ℕ) = (k.1 r : ℕ) := by
    intro r hr
    have hri : r ≠ i := (Finset.mem_erase.mp hr).1
    have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    exact stepHist_coord_other k hij.symm hj hrj hri
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hpow_eq :
      p i * ((p j) ^ ((k.1 j : ℕ) - 1) * (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ))) =
        ∏ r : Fin n, (p r) ^ (k'.1 r : ℕ) := by
    rw [← Finset.mul_prod_erase (s := Finset.univ.erase j)
      (f := fun r : Fin n => (p r) ^ (k.1 r : ℕ)) hi_mem]
    symm
    rw [← Finset.mul_prod_erase (s := Finset.univ)
      (f := fun r : Fin n => (p r) ^ (k'.1 r : ℕ)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (s := Finset.univ.erase j)
        (f := fun r : Fin n => (p r) ^ (k'.1 r : ℕ)) hi_mem]
    have hrest :
        ∏ r ∈ (Finset.univ.erase j).erase i, (p r) ^ (k'.1 r : ℕ) =
          ∏ r ∈ (Finset.univ.erase j).erase i, (p r) ^ (k.1 r : ℕ) :=
      Finset.prod_congr rfl fun r hr => by rw [hk_other r hr]
    rw [hrest, hkj, hki, pow_succ']
    ring
  have hfact_eq :
      ((k.1 j : ℕ) : ℝ) * (∏ r : Fin n, (Nat.factorial (k'.1 r : ℕ) : ℝ)) =
        ((k'.1 i : ℕ) : ℝ) * (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ)) := by
    rw [← Finset.mul_prod_erase (s := Finset.univ)
      (f := fun r : Fin n => (Nat.factorial (k'.1 r : ℕ) : ℝ)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (s := Finset.univ.erase j)
        (f := fun r : Fin n => (Nat.factorial (k'.1 r : ℕ) : ℝ)) hi_mem,
      ← Finset.mul_prod_erase (s := Finset.univ)
        (f := fun r : Fin n => (Nat.factorial (k.1 r : ℕ) : ℝ)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (s := Finset.univ.erase j)
        (f := fun r : Fin n => (Nat.factorial (k.1 r : ℕ) : ℝ)) hi_mem]
    have hrest :
        ∏ r ∈ (Finset.univ.erase j).erase i, (Nat.factorial (k'.1 r : ℕ) : ℝ) =
          ∏ r ∈ (Finset.univ.erase j).erase i, (Nat.factorial (k.1 r : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun r hr => by rw [hk_other r hr]
    have hfj : ((k.1 j : ℕ) : ℝ) * (Nat.factorial ((k.1 j : ℕ) - 1) : ℝ) =
        (Nat.factorial (k.1 j : ℕ) : ℝ) := by
      have hsucc : (k.1 j : ℕ) - 1 + 1 = (k.1 j : ℕ) := by omega
      have := Nat.factorial_succ ((k.1 j : ℕ) - 1)
      rw [hsucc] at this
      exact_mod_cast this.symm
    have hfi : (Nat.factorial ((k.1 i : ℕ) + 1) : ℝ) =
        (((k.1 i : ℕ) + 1 : ℕ) : ℝ) * (Nat.factorial (k.1 i : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hrest, hkj, hki, hfi]
    have hcomb :
        ((k.1 j : ℕ) : ℝ) * ((Nat.factorial ((k.1 j : ℕ) - 1) : ℝ) *
          ((((k.1 i : ℕ) + 1 : ℕ) : ℝ) * (Nat.factorial (k.1 i : ℕ) : ℝ) *
            ∏ r ∈ (Finset.univ.erase j).erase i, (Nat.factorial (k.1 r : ℕ) : ℝ))) =
        (((k.1 i : ℕ) + 1 : ℕ) : ℝ) *
          ((((k.1 j : ℕ) : ℝ) * (Nat.factorial ((k.1 j : ℕ) - 1) : ℝ)) *
            ((Nat.factorial (k.1 i : ℕ) : ℝ) *
              ∏ r ∈ (Finset.univ.erase j).erase i, (Nat.factorial (k.1 r : ℕ) : ℝ))) := by ring
    rw [hcomb, hfj]
  have hf1 : (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (∏ r : Fin n, (Nat.factorial (k'.1 r : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold multWeight
  calc p i * (((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
          (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1) *
            (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ))))
      = ((Nat.factorial N : ℝ) * ((k.1 j : ℕ) : ℝ) /
          (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
        (p i * ((p j) ^ ((k.1 j : ℕ) - 1) *
          (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)))) := by ring
    _ = ((Nat.factorial N : ℝ) * ((k'.1 i : ℕ) : ℝ) /
          (∏ r : Fin n, (Nat.factorial (k'.1 r : ℕ) : ℝ))) *
        (∏ r : Fin n, (p r) ^ (k'.1 r : ℕ)) := by
        rw [hpow_eq]
        congr 1
        rw [div_eq_div_iff hf1 hf2]
        calc (Nat.factorial N : ℝ) * ((k.1 j : ℕ) : ℝ) *
              ∏ r : Fin n, (Nat.factorial (k'.1 r : ℕ) : ℝ)
            = (Nat.factorial N : ℝ) *
                (((k.1 j : ℕ) : ℝ) * ∏ r : Fin n, (Nat.factorial (k'.1 r : ℕ) : ℝ)) := by ring
          _ = (Nat.factorial N : ℝ) *
                (((k'.1 i : ℕ) : ℝ) * ∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ)) := by
                rw [hfact_eq]
          _ = (Nat.factorial N : ℝ) * ((k'.1 i : ℕ) : ℝ) *
              ∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ) := by ring
    _ = (Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k'.1 r : ℕ) : ℝ)) *
          (∏ r : Fin n, (p r) ^ (k'.1 r : ℕ)) * (k'.1 i : ℝ) := by ring

theorem bernstein_storage_generator_equivalence_proof
    {n N : ℕ} (hN : 1 ≤ N) :
    (∀ (kRate : Fin n → Fin n → ℝ) (φ : HistGrid n N → ℝ) (p : Fin n → ℝ),
      ∑ j : Fin n,
        genAction kRate p j *
          deriv (fun t => bernsteinPoly N φ (Function.update p j t)) (p j) =
      ∑ k : HistGrid n N, multWeight N p k * replicaGen kRate φ k) ∧
    (∀ (c p : Fin n → ℝ), ∑ i, p i = 1 →
      ∑ k : HistGrid n N, multWeight N p k * (∑ i, c i * histFreq k i) =
        ∑ i, c i * p i) ∧
    (∀ {U : Type} [Fintype U] [Nonempty U]
      (kRateU : U → Fin n → Fin n → ℝ)
      (cU : U → Fin n → ℝ)
      (μ : HistGrid n N → U → ℝ)
      (φ : HistGrid n N → ℝ) (lam : ℝ),
      (∀ k u, 0 ≤ μ k u) →
      (∑ k : HistGrid n N, ∑ u : U, μ k u = 1) →
      (∀ ψ : HistGrid n N → ℝ,
        ∑ k : HistGrid n N, ∑ u : U, μ k u * replicaGen (kRateU u) ψ k = 0) →
      (∀ k u, (∑ i, cU u i * histFreq k i) + replicaGen (kRateU u) φ k ≤ lam) →
      ∑ k : HistGrid n N, ∑ u : U, μ k u * (∑ i, cU u i * histFreq k i) ≤ lam) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: exact polynomial derivative identity
    intro kRate φ p
    let dW : Fin n → HistGrid n N → ℝ := fun j k =>
      ((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
        (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1) *
          (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)))
    have hderiv_eq : ∀ j : Fin n,
        deriv (fun t => bernsteinPoly N φ (Function.update p j t)) (p j) =
          ∑ k : HistGrid n N, dW j k * φ k := fun j =>
      (hasDerivAt_bernsteinPoly_update φ p j).deriv
    simp_rw [hderiv_eq, genAction, sub_mul]
    rw [Finset.sum_sub_distrib]
    -- Gain term: ∑_j (∑_{i ≠ j} k_{ij} p_i) (∑_k dW j k * φ k)
    have hgain :
        ∑ j : Fin n, (∑ i : Fin n, if i ≠ j then kRate i j * p i else 0) *
            (∑ k : HistGrid n N, dW j k * φ k) =
          ∑ k : HistGrid n N, multWeight N p k *
            ∑ i : Fin n, ∑ j : Fin n,
              if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
                (k.1 i : ℝ) * kRate i j * φ (stepHist k i j h.1 h.2)
              else 0 := by
      have h1 :
          ∑ j : Fin n, (∑ i : Fin n, if i ≠ j then kRate i j * p i else 0) *
              (∑ k : HistGrid n N, dW j k * φ k) =
            ∑ i : Fin n, ∑ j : Fin n,
              if hij : i ≠ j then
                kRate i j * ∑ k : HistGrid n N, (p i * dW j k) * φ k
              else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i ≠ j
        · simp only [eq_true hij, ↓reduceIte, ↓reduceDIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · simp [hij]
      rw [h1]
      have hpair : ∀ i j : Fin n,
          (if hij : i ≠ j then
            kRate i j * ∑ k : HistGrid n N, (p i * dW j k) * φ k
          else 0) =
          ∑ k : HistGrid n N, multWeight N p k *
            (if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
              (k.1 i : ℝ) * kRate i j * φ (stepHist k i j h.1 h.2)
            else 0) := by
        intro i j
        by_cases hij : i ≠ j
        · rw [dite_eq_left_of_eq_true (eq_true hij)]
          have hfilt_l :
              ∑ k : HistGrid n N, (p i * dW j k) * φ k =
                ∑ k ∈ Finset.univ.filter (fun k : HistGrid n N => 0 < (k.1 j : ℕ)),
                  (p i * dW j k) * φ k := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hnot
            have hk0 : (k.1 j : ℕ) = 0 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              omega
            simp [dW, hk0]
          rw [hfilt_l, Finset.mul_sum]
          have hr_clean :
              ∑ k : HistGrid n N, multWeight N p k *
                (if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
                  (k.1 i : ℝ) * kRate i j * φ (stepHist k i j h.1 h.2)
                else 0) =
              ∑ k ∈ Finset.univ.filter (fun k : HistGrid n N => 0 < (k.1 i : ℕ)),
                multWeight N p k *
                  (if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
                    (k.1 i : ℝ) * kRate i j * φ (stepHist k i j h.1 h.2)
                  else 0) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro k _ hnot
            have hk0 : ¬ (0 < (k.1 i : ℕ)) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              exact hnot
            simp [hk0]
          rw [hr_clean]
          refine Finset.sum_bij
            (fun k hk => stepHist k j i hij.symm (Finset.mem_filter.mp hk).2) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepHist_coord_snd]
            omega
          · intro k₁ hk₁ k₂ hk₂ heq
            have hj₁ : 0 < (k₁.1 j : ℕ) := (Finset.mem_filter.mp hk₁).2
            have hj₂ : 0 < (k₂.1 j : ℕ) := (Finset.mem_filter.mp hk₂).2
            have hi₁ : 0 < ((stepHist k₁ j i hij.symm hj₁).1 i : ℕ) := by
              rw [stepHist_coord_snd]; omega
            have hi₂ : 0 < ((stepHist k₂ j i hij.symm hj₂).1 i : ℕ) := by
              rw [stepHist_coord_snd]; omega
            calc k₁ = stepHist (stepHist k₁ j i hij.symm hj₁) i j hij hi₁ :=
                  (stepHist_stepHist_cancel k₁ hij.symm hj₁ hi₁).symm
              _ = stepHist (stepHist k₂ j i hij.symm hj₂) i j hij hi₂ := by
                  simp [heq]
              _ = k₂ := stepHist_stepHist_cancel k₂ hij.symm hj₂ hi₂
          · intro k' hk'
            have hi' : 0 < (k'.1 i : ℕ) := (Finset.mem_filter.mp hk').2
            refine ⟨stepHist k' i j hij hi', ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepHist_coord_snd]
              omega
            · exact stepHist_stepHist_cancel k' hij hi' _
          · intro k hk
            have hj : 0 < (k.1 j : ℕ) := (Finset.mem_filter.mp hk).2
            have hi' : 0 < ((stepHist k j i hij.symm hj).1 i : ℕ) := by
              rw [stepHist_coord_snd]; omega
            have hcond : i ≠ j ∧ 0 < ((stepHist k j i hij.symm hj).1 i : ℕ) := ⟨hij, hi'⟩
            rw [dite_eq_left_of_eq_true (eq_true hcond), stepHist_stepHist_cancel k hij.symm hj hi']
            have hshift := multWeight_step_shift p k hij hj
            calc kRate i j * (p i * dW j k * φ k)
                = kRate i j * (p i * dW j k) * φ k := by ring
              _ = kRate i j * (multWeight N p (stepHist k j i hij.symm hj) *
                    ((stepHist k j i hij.symm hj).1 i : ℝ)) * φ k := by rw [hshift]
              _ = multWeight N p (stepHist k j i hij.symm hj) *
                    (((stepHist k j i hij.symm hj).1 i : ℝ) * kRate i j * φ k) := by ring
        · simp [hij]
      simp_rw [hpair]
      trans (∑ i : Fin n, ∑ k : HistGrid n N, ∑ j : Fin n,
        multWeight N p k *
          if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
            (k.1 i : ℝ) * kRate i j * φ (stepHist k i j h.1 h.2)
          else 0)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    -- Loss term: ∑_j (∑_{r ≠ j} k_{jr}) p_j (∑_k dW j k * φ k)
    have hloss :
        ∑ j : Fin n, (∑ r : Fin n, if j ≠ r then kRate j r else 0) * p j *
            (∑ k : HistGrid n N, dW j k * φ k) =
          ∑ k : HistGrid n N, multWeight N p k *
            ∑ i : Fin n, ∑ j : Fin n,
              if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
                (k.1 i : ℝ) * kRate i j * φ k
              else 0 := by
      have hp_dW : ∀ j : Fin n, ∀ k : HistGrid n N,
          p j * dW j k = (k.1 j : ℝ) * multWeight N p k := by
        intro j k
        by_cases hkj : (k.1 j : ℕ) = 0
        · simp [dW, hkj]
        · have hpos : 0 < (k.1 j : ℕ) := Nat.pos_of_ne_zero hkj
          have hpow : p j * (p j) ^ ((k.1 j : ℕ) - 1) = (p j) ^ (k.1 j : ℕ) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          unfold multWeight
          simp only [dW]
          rw [← Finset.mul_prod_erase (s := Finset.univ)
            (f := fun r : Fin n => (p r) ^ (k.1 r : ℕ)) (Finset.mem_univ j)]
          calc p j * (((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
                (((k.1 j : ℕ) : ℝ) * (p j) ^ ((k.1 j : ℕ) - 1) *
                  (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ))))
              = ((k.1 j : ℕ) : ℝ) *
                (((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ))) *
                  ((p j * (p j) ^ ((k.1 j : ℕ) - 1)) *
                    (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)))) := by ring
            _ = (k.1 j : ℝ) *
                ((Nat.factorial N : ℝ) / (∏ r : Fin n, (Nat.factorial (k.1 r : ℕ) : ℝ)) *
                  ((p j) ^ (k.1 j : ℕ) *
                    (∏ r ∈ Finset.univ.erase j, (p r) ^ (k.1 r : ℕ)))) := by rw [hpow]
      calc ∑ i : Fin n, (∑ j : Fin n, if i ≠ j then kRate i j else 0) * p i *
              (∑ k : HistGrid n N, dW i k * φ k)
          = ∑ i : Fin n, ∑ k : HistGrid n N,
              (∑ j : Fin n, if i ≠ j then kRate i j else 0) * ((p i * dW i k) * φ k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : HistGrid n N, ∑ i : Fin n,
              (∑ j : Fin n, if i ≠ j then kRate i j else 0) * ((k.1 i : ℝ) * multWeight N p k * φ k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hp_dW i k]
        _ = ∑ k : HistGrid n N, multWeight N p k *
              ∑ i : Fin n, ∑ j : Fin n,
                if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
                  (k.1 i : ℝ) * kRate i j * φ k
                else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i ≠ j
            · by_cases hki : 0 < (k.1 i : ℕ)
              · simp [hij, hki]; ring
              · have hk0 : (k.1 i : ℕ) = 0 := by omega
                simp [hk0]
            · simp [hij]
    rw [hgain, hloss, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    congr 1
    unfold replicaGen
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · ring
  · -- Part 2: linear output expectation
    intro c p hpsum
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    have hM1_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
    calc ∑ k : HistGrid n (M + 1), multWeight (M + 1) p k * (∑ i, c i * histFreq k i)
        = ∑ k : HistGrid n (M + 1), ∑ i : Fin n,
            c i * (((k.1 i : ℝ) * multWeight (M + 1) p k) / ((M + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold histFreq
          push_cast
          ring
      _ = ∑ i : Fin n, ∑ k : HistGrid n (M + 1),
            c i * (((k.1 i : ℝ) * multWeight (M + 1) p k) / ((M + 1 : ℕ) : ℝ)) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, c i *
            ((∑ k : HistGrid n (M + 1), (k.1 i : ℝ) * multWeight (M + 1) p k) /
              ((M + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = ∑ i : Fin n, c i * p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_multWeight_coord p i, sum_multWeight_eq_pow M p, hpsum, one_pow, mul_one]
          congr 1
          field_simp [hM1_ne]
  · -- Part 3: weak LP duality
    intro U _ _ kRateU cU μ φ lam hμ0 hμ1 hbal hle
    have hsum_le :
        ∑ k : HistGrid n N, ∑ u : U,
          μ k u * ((∑ i, cU u i * histFreq k i) + replicaGen (kRateU u) φ k) ≤
        ∑ k : HistGrid n N, ∑ u : U, μ k u * lam := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun u _ => ?_
      exact mul_le_mul_of_nonneg_left (hle k u) (hμ0 k u)
    have hlhs :
        ∑ k : HistGrid n N, ∑ u : U,
          μ k u * ((∑ i, cU u i * histFreq k i) + replicaGen (kRateU u) φ k) =
        (∑ k : HistGrid n N, ∑ u : U, μ k u * (∑ i, cU u i * histFreq k i)) +
        (∑ k : HistGrid n N, ∑ u : U, μ k u * replicaGen (kRateU u) φ k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hrhs : ∑ k : HistGrid n N, ∑ u : U, μ k u * lam = lam := by
      simp_rw [← Finset.sum_mul, hμ1, one_mul]
    rw [hlhs, hbal φ, add_zero, hrhs] at hsum_le
    exact hsum_le

/-! ### Theorem 4.2 (Part A): Deletion-Kernel Intertwining & Nesting -/

private lemma delHist_stepHist_other {n N : ℕ} (k : HistGrid n (N + 1)) {i j r : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) (hri : r ≠ i) (hrj : r ≠ j)
    (hr : 0 < (k.1 r : ℕ))
    (hr' : 0 < ((stepHist k i j hij hi).1 r : ℕ))
    (hi' : 0 < ((delHist k r hr).1 i : ℕ)) :
    delHist (stepHist k i j hij hi) r hr' = stepHist (delHist k r hr) i j hij hi' := by
  apply histGrid_ext
  intro s
  by_cases hsr : s = r
  · subst hsr
    rw [delHist_coord_self, stepHist_coord_other _ _ _ hri hrj,
      stepHist_coord_other _ _ _ hri hrj, delHist_coord_self]
  · by_cases hsi : s = i
    · subst hsi
      rw [delHist_coord_ne _ hsr, stepHist_coord_fst, stepHist_coord_fst,
        delHist_coord_ne _ hri.symm]
    · by_cases hsj : s = j
      · subst hsj
        rw [delHist_coord_ne _ hsr, stepHist_coord_snd, stepHist_coord_snd,
          delHist_coord_ne _ hrj.symm]
      · rw [delHist_coord_ne _ hsr, stepHist_coord_other _ _ _ hsi hsj,
          stepHist_coord_other _ _ _ hsi hsj, delHist_coord_ne _ hsr]

private lemma delHist_stepHist_snd {n N : ℕ} (k : HistGrid n (N + 1)) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ))
    (hj' : 0 < ((stepHist k i j hij hi).1 j : ℕ)) :
    delHist (stepHist k i j hij hi) j hj' = delHist k i hi := by
  apply histGrid_ext
  intro s
  by_cases hsj : s = j
  · subst hsj
    rw [delHist_coord_self, stepHist_coord_snd, delHist_coord_ne _ hij.symm]
    omega
  · by_cases hsi : s = i
    · subst hsi
      rw [delHist_coord_ne _ hij, stepHist_coord_fst, delHist_coord_self]
    · rw [delHist_coord_ne _ hsj, stepHist_coord_other _ _ _ hsi hsj, delHist_coord_ne _ hsi]

private lemma stepHist_delHist_snd {n N : ℕ} (k : HistGrid n (N + 1)) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) (hj : 0 < (k.1 j : ℕ))
    (hi' : 0 < ((delHist k j hj).1 i : ℕ)) :
    stepHist (delHist k j hj) i j hij hi' = delHist k i hi := by
  apply histGrid_ext
  intro s
  by_cases hsi : s = i
  · subst hsi
    rw [stepHist_coord_fst, delHist_coord_ne _ hij, delHist_coord_self]
  · by_cases hsj : s = j
    · subst hsj
      rw [stepHist_coord_snd, delHist_coord_self, delHist_coord_ne _ hij.symm]
      omega
    · rw [stepHist_coord_other _ _ _ hsi hsj, delHist_coord_ne _ hsj, delHist_coord_ne _ hsi]

private lemma delHist_stepHist_fst {n N : ℕ} (k : HistGrid n (N + 1)) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ))
    (hi1 : 0 < ((stepHist k i j hij hi).1 i : ℕ))
    (hi2 : 0 < ((delHist k i hi).1 i : ℕ)) :
    delHist (stepHist k i j hij hi) i hi1 = stepHist (delHist k i hi) i j hij hi2 := by
  apply histGrid_ext
  intro s
  by_cases hsi : s = i
  · subst hsi
    rw [delHist_coord_self, stepHist_coord_fst, stepHist_coord_fst, delHist_coord_self]
  · by_cases hsj : s = j
    · subst hsj
      rw [delHist_coord_ne _ hij.symm, stepHist_coord_snd, stepHist_coord_snd,
        delHist_coord_ne _ hij.symm]
    · rw [delHist_coord_ne _ hsi, stepHist_coord_other _ _ _ hsi hsj,
        stepHist_coord_other _ _ _ hsi hsj, delHist_coord_ne _ hsi]

private lemma deletionKernel_const {n N : ℕ} (c : ℝ) (k : HistGrid n (N + 1)) :
    deletionKernel (fun _ : HistGrid n N => c) k = c := by
  unfold deletionKernel
  have hterm : ∀ r : Fin n,
      (if hr : 0 < (k.1 r : ℕ) then ((k.1 r : ℝ) / (N + 1 : ℝ)) * c else 0) =
        ((k.1 r : ℝ) / (N + 1 : ℝ)) * c := by
    intro r
    by_cases hr : 0 < (k.1 r : ℕ)
    · simp [hr]
    · have hk0 : (k.1 r : ℕ) = 0 := by omega
      simp [hk0]
  simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : ∑ r : Fin n, (k.1 r : ℝ) = (N + 1 : ℝ) := by exact_mod_cast k.2
  have hne : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [hsum, mul_inv_cancel₀ hne, one_mul]

private lemma deletionKernel_add {n N : ℕ} (f g : HistGrid n N → ℝ) (k : HistGrid n (N + 1)) :
    deletionKernel (fun x => f x + g x) k = deletionKernel f k + deletionKernel g k := by
  unfold deletionKernel
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : 0 < (k.1 r : ℕ)
  · simp only [hr, ↓reduceDIte]; ring
  · simp [hr]

private lemma deletionKernel_const_mul {n N : ℕ} (c : ℝ) (f : HistGrid n N → ℝ)
    (k : HistGrid n (N + 1)) :
    deletionKernel (fun x => c * f x) k = c * deletionKernel f k := by
  unfold deletionKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : 0 < (k.1 r : ℕ)
  · simp only [hr, ↓reduceDIte]; ring
  · simp [hr]

private lemma deletionKernel_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → HistGrid n N → ℝ) (k : HistGrid n (N + 1)) :
    deletionKernel (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, deletionKernel (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact deletionKernel_const 0 k
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [deletionKernel_add, ih]

private lemma deletionKernel_nonneg {n N : ℕ} {f : HistGrid n N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (k : HistGrid n (N + 1)) :
    0 ≤ deletionKernel f k := by
  unfold deletionKernel
  refine Finset.sum_nonneg fun r _ => ?_
  by_cases hr : 0 < (k.1 r : ℕ)
  · simp only [hr, ↓reduceDIte]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (hf _)
  · simp [hr]

private lemma sum_deletionKernel_indicator {n N : ℕ} (f : HistGrid n N → ℝ)
    (k : HistGrid n (N + 1)) :
    ∑ k' : HistGrid n N, deletionKernel (fun x => if x = k' then 1 else 0) k * f k' =
      deletionKernel f k := by
  unfold deletionKernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : 0 < (k.1 r : ℕ)
  · simp only [hr, ↓reduceDIte]
    have hpt : ∀ k' : HistGrid n N,
        (k.1 r : ℝ) / (N + 1 : ℝ) * (if delHist k r hr = k' then 1 else 0) * f k' =
          if delHist k r hr = k' then (k.1 r : ℝ) / (N + 1 : ℝ) * f k' else 0 := by
      intro k'
      split_ifs <;> ring
    simp_rw [hpt]
    simp
  · simp [hr]

theorem deletion_kernel_intertwining_and_nesting_proof
    {n N : ℕ} (hN : 1 ≤ N) :
    (∀ (k : HistGrid n (N + 1)) (i : Fin n),
      deletionKernel (fun k' : HistGrid n N => histFreq k' i) k = histFreq k i) ∧
    (∀ (kRate : Fin n → Fin n → ℝ) (φ : HistGrid n N → ℝ) (k : HistGrid n (N + 1)),
      replicaGen kRate (deletionKernel φ) k = deletionKernel (replicaGen kRate φ) k) ∧
    (∀ {U : Type} [Fintype U]
      (kRateU : U → Fin n → Fin n → ℝ)
      (cU : U → Fin n → ℝ)
      (μ : HistGrid n (N + 1) → U → ℝ),
      (∀ k u, 0 ≤ μ k u) →
      (∑ k : HistGrid n (N + 1), ∑ u : U, μ k u = 1) →
      (∀ ψ : HistGrid n (N + 1) → ℝ,
        ∑ k : HistGrid n (N + 1), ∑ u : U, μ k u * replicaGen (kRateU u) ψ k = 0) →
      ∃ ν : HistGrid n N → U → ℝ,
        (∀ k' u, 0 ≤ ν k' u) ∧
        (∑ k' : HistGrid n N, ∑ u : U, ν k' u = 1) ∧
        (∀ φ : HistGrid n N → ℝ,
          ∑ k' : HistGrid n N, ∑ u : U, ν k' u * replicaGen (kRateU u) φ k' = 0) ∧
        (∑ k' : HistGrid n N, ∑ u : U, ν k' u * (∑ i, cU u i * histFreq k' i) =
          ∑ k : HistGrid n (N + 1), ∑ u : U, μ k u * (∑ i, cU u i * histFreq k i))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN1_ne : (N + 1 : ℝ) ≠ 0 := by positivity
  -- Part 1: P(histFreq · i) = histFreq · i
  have hP_freq : ∀ (k : HistGrid n (N + 1)) (i : Fin n),
      deletionKernel (fun k' : HistGrid n N => histFreq k' i) k = histFreq k i := by
    intro k i
    unfold deletionKernel histFreq
    have hterm : ∀ r : Fin n,
        (if hr : 0 < (k.1 r : ℕ) then
          ((k.1 r : ℝ) / (N + 1 : ℝ)) * (((delHist k r hr).1 i : ℝ) / (N : ℝ))
        else 0) =
        ((k.1 r : ℝ) * (k.1 i : ℝ) - if r = i then (k.1 i : ℝ) else 0) /
          ((N + 1 : ℝ) * (N : ℝ)) := by
      intro r
      by_cases hr : 0 < (k.1 r : ℕ)
      · simp only [hr, ↓reduceDIte]
        by_cases hri : r = i
        · subst hri
          rw [delHist_coord_self]
          have hsub : (((k.1 r : ℕ) - 1 : ℕ) : ℝ) = (k.1 r : ℝ) - 1 := by
            rw [Nat.cast_sub hr, Nat.cast_one]
          rw [hsub]
          simp only [↓reduceIte]
          field_simp [hN_ne, hN1_ne]
        · rw [delHist_coord_ne _ (Ne.symm hri)]
          simp only [hri, ↓reduceIte, sub_zero]
          field_simp [hN_ne, hN1_ne]
      · have hk0 : (k.1 r : ℕ) = 0 := by omega
        simp only [hk0, Nat.cast_zero, zero_mul, lt_self_iff_false, ↓reduceDIte]
        by_cases hri : r = i
        · subst hri; simp [hk0]
        · simp [hri]
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum : ∑ r : Fin n, (k.1 r : ℝ) = (N + 1 : ℝ) := by exact_mod_cast k.2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsum]
    push_cast
    field_simp [hN_ne, hN1_ne]
    ring
  -- Part 2: exact intertwining L^(N+1)(P φ) = P(L^N φ)
  have hInter : ∀ (kRate : Fin n → Fin n → ℝ) (φ : HistGrid n N → ℝ) (k : HistGrid n (N + 1)),
      replicaGen kRate (deletionKernel φ) k = deletionKernel (replicaGen kRate φ) k := by
    intro kRate φ k
    unfold replicaGen
    rw [deletionKernel_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deletionKernel_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Term-by-term identity for fixed (i, j)
    by_cases h : i ≠ j ∧ 0 < (k.1 i : ℕ)
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      rcases h with ⟨hij, hi⟩
      set k' : HistGrid n (N + 1) := stepHist k i j hij hi
      have hki_sub : (((k.1 i : ℕ) - 1 : ℕ) : ℝ) = (k.1 i : ℝ) - 1 := by
        rw [Nat.cast_sub hi, Nat.cast_one]
      have hkj'_pos : 0 < (k'.1 j : ℕ) := by rw [stepHist_coord_snd]; omega
      -- Split both sides into r = i, r = j, and r ∉ {i, j}
      have hsplit : ∀ g : Fin n → ℝ,
          ∑ r : Fin n, g r = g i + g j + ∑ r ∈ (Finset.univ.erase i).erase j, g r := by
        intro g
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
      unfold deletionKernel
      rw [hsplit (fun r => if hr : 0 < (k'.1 r : ℕ) then
            (k'.1 r : ℝ) / (N + 1 : ℝ) * φ (delHist k' r hr) else 0),
        hsplit (fun r => if hr : 0 < (k.1 r : ℕ) then
            (k.1 r : ℝ) / (N + 1 : ℝ) * φ (delHist k r hr) else 0),
        hsplit (fun r => if hr : 0 < (k.1 r : ℕ) then
            (k.1 r : ℝ) / (N + 1 : ℝ) *
              (if h' : i ≠ j ∧ 0 < ((delHist k r hr).1 i : ℕ) then
                ((delHist k r hr).1 i : ℝ) * kRate i j *
                  (φ (stepHist (delHist k r hr) i j h'.1 h'.2) - φ (delHist k r hr))
              else 0)
          else 0)]
      -- Match the r ∉ {i, j} sums identically
      have hrest :
          (k.1 i : ℝ) * kRate i j *
            ((∑ r ∈ (Finset.univ.erase i).erase j,
                if hr : 0 < (k'.1 r : ℕ) then (k'.1 r : ℝ) / (N + 1 : ℝ) * φ (delHist k' r hr) else 0) -
             (∑ r ∈ (Finset.univ.erase i).erase j,
                if hr : 0 < (k.1 r : ℕ) then (k.1 r : ℝ) / (N + 1 : ℝ) * φ (delHist k r hr) else 0)) =
          ∑ r ∈ (Finset.univ.erase i).erase j,
            if hr : 0 < (k.1 r : ℕ) then
              (k.1 r : ℝ) / (N + 1 : ℝ) *
                (if h' : i ≠ j ∧ 0 < ((delHist k r hr).1 i : ℕ) then
                  ((delHist k r hr).1 i : ℝ) * kRate i j *
                    (φ (stepHist (delHist k r hr) i j h'.1 h'.2) - φ (delHist k r hr))
                else 0)
            else 0 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr_mem => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr_mem).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).1
        have hkr_eq : (k'.1 r : ℕ) = (k.1 r : ℕ) := stepHist_coord_other k hij hi hri hrj
        by_cases hr : 0 < (k.1 r : ℕ)
        · have hr' : 0 < (k'.1 r : ℕ) := by omega
          have hi' : 0 < ((delHist k r hr).1 i : ℕ) := by
            rw [delHist_coord_ne _ hri.symm]; exact hi
          have hh' : i ≠ j ∧ 0 < ((delHist k r hr).1 i : ℕ) := ⟨hij, hi'⟩
          have hkr_cast : (k'.1 r : ℝ) = (k.1 r : ℝ) := by exact_mod_cast hkr_eq
          have hdi_cast : ((delHist k r hr).1 i : ℝ) = (k.1 i : ℝ) := by
            exact_mod_cast delHist_coord_ne k hri.symm hr
          simp only [dite_eq_left_of_eq_true (eq_true hr'),
            dite_eq_left_of_eq_true (eq_true hr),
            dite_eq_left_of_eq_true (eq_true hh')]
          rw [delHist_stepHist_other k hij hi hri hrj hr hr' hi', hdi_cast, hkr_cast]
          ring
        · have hr' : ¬ (0 < (k'.1 r : ℕ)) := by omega
          simp [hr, hr']
      -- Match the (r = i) + (r = j) contribution
      have hij_part :
          (k.1 i : ℝ) * kRate i j *
            (((if hr : 0 < (k'.1 i : ℕ) then (k'.1 i : ℝ) / (N + 1 : ℝ) * φ (delHist k' i hr) else 0) +
              (if hr : 0 < (k'.1 j : ℕ) then (k'.1 j : ℝ) / (N + 1 : ℝ) * φ (delHist k' j hr) else 0)) -
             ((if hr : 0 < (k.1 i : ℕ) then (k.1 i : ℝ) / (N + 1 : ℝ) * φ (delHist k i hr) else 0) +
              (if hr : 0 < (k.1 j : ℕ) then (k.1 j : ℝ) / (N + 1 : ℝ) * φ (delHist k j hr) else 0))) =
          (if hr : 0 < (k.1 i : ℕ) then
            (k.1 i : ℝ) / (N + 1 : ℝ) *
              (if h' : i ≠ j ∧ 0 < ((delHist k i hr).1 i : ℕ) then
                ((delHist k i hr).1 i : ℝ) * kRate i j *
                  (φ (stepHist (delHist k i hr) i j h'.1 h'.2) - φ (delHist k i hr))
              else 0)
          else 0) +
          (if hr : 0 < (k.1 j : ℕ) then
            (k.1 j : ℝ) / (N + 1 : ℝ) *
              (if h' : i ≠ j ∧ 0 < ((delHist k j hr).1 i : ℕ) then
                ((delHist k j hr).1 i : ℝ) * kRate i j *
                  (φ (stepHist (delHist k j hr) i j h'.1 h'.2) - φ (delHist k j hr))
              else 0)
          else 0) := by
        simp only [hi, hkj'_pos, ↓reduceDIte]
        have hdel_j : delHist k' j hkj'_pos = delHist k i hi := delHist_stepHist_snd k hij hi hkj'_pos
        have hkj'_val : (k'.1 j : ℝ) = (k.1 j : ℝ) + 1 := by
          rw [stepHist_coord_snd, Nat.cast_add, Nat.cast_one]
        rw [hdel_j, hkj'_val]
        -- Case split on whether k_i > 1 and whether k_j > 0
        have h_i_term :
            (if hr : 0 < (k'.1 i : ℕ) then (k'.1 i : ℝ) / (N + 1 : ℝ) * φ (delHist k' i hr) else 0) -
              ((k.1 i : ℝ) - 1) / (N + 1 : ℝ) * φ (delHist k i hi) =
            (if h' : i ≠ j ∧ 0 < ((delHist k i hi).1 i : ℕ) then
              ((delHist k i hi).1 i : ℝ) / (N + 1 : ℝ) *
                (φ (stepHist (delHist k i hi) i j h'.1 h'.2) - φ (delHist k i hi))
            else 0) := by
          have hk'i : (k'.1 i : ℕ) = (k.1 i : ℕ) - 1 := stepHist_coord_fst k hij hi
          have hdi : ((delHist k i hi).1 i : ℕ) = (k.1 i : ℕ) - 1 := delHist_coord_self k i hi
          by_cases hgt1 : 0 < (k.1 i : ℕ) - 1
          · have h1 : 0 < (k'.1 i : ℕ) := by omega
            have h2 : 0 < ((delHist k i hi).1 i : ℕ) := by omega
            have hh2 : i ≠ j ∧ 0 < ((delHist k i hi).1 i : ℕ) := ⟨hij, h2⟩
            have hk'i_cast : (k'.1 i : ℝ) = (k.1 i : ℝ) - 1 := by rw [hk'i, hki_sub]
            have hdi_cast : ((delHist k i hi).1 i : ℝ) = (k.1 i : ℝ) - 1 := by rw [hdi, hki_sub]
            simp only [dite_eq_left_of_eq_true (eq_true h1),
              dite_eq_left_of_eq_true (eq_true hh2)]
            rw [delHist_stepHist_fst k hij hi h1 h2, hk'i_cast, hdi_cast]
            ring
          · have h1 : ¬ (0 < (k'.1 i : ℕ)) := by omega
            have h2 : ¬ (0 < ((delHist k i hi).1 i : ℕ)) := by omega
            have hk1 : (k.1 i : ℝ) - 1 = 0 := by
              have : (k.1 i : ℕ) = 1 := by omega
              simp [this]
            simp [h1, h2, hk1]
        have h_j_term :
            (k.1 j : ℝ) / (N + 1 : ℝ) * φ (delHist k i hi) -
              (if hr : 0 < (k.1 j : ℕ) then (k.1 j : ℝ) / (N + 1 : ℝ) * φ (delHist k j hr) else 0) =
            if hr : 0 < (k.1 j : ℕ) then
              (k.1 j : ℝ) / (N + 1 : ℝ) *
                (if h' : i ≠ j ∧ 0 < ((delHist k j hr).1 i : ℕ) then
                  φ (stepHist (delHist k j hr) i j h'.1 h'.2) - φ (delHist k j hr)
                else 0)
            else 0 := by
          by_cases hj : 0 < (k.1 j : ℕ)
          · have hi' : 0 < ((delHist k j hj).1 i : ℕ) := by
              rw [delHist_coord_ne _ hij]; exact hi
            have hh' : i ≠ j ∧ 0 < ((delHist k j hj).1 i : ℕ) := ⟨hij, hi'⟩
            simp only [dite_eq_left_of_eq_true (eq_true hj),
              dite_eq_left_of_eq_true (eq_true hh')]
            rw [stepHist_delHist_snd k hij hi hj hi']
            ring
          · have hkj0 : (k.1 j : ℕ) = 0 := by omega
            simp [hkj0]
        have h_j_rhs :
            (if hr : 0 < (k.1 j : ℕ) then
              (k.1 j : ℝ) / (N + 1 : ℝ) *
                (if h' : i ≠ j ∧ 0 < ((delHist k j hr).1 i : ℕ) then
                  ((delHist k j hr).1 i : ℝ) * kRate i j *
                    (φ (stepHist (delHist k j hr) i j h'.1 h'.2) - φ (delHist k j hr))
                else 0)
            else 0) =
            (k.1 i : ℝ) * kRate i j *
              (if hr : 0 < (k.1 j : ℕ) then
                (k.1 j : ℝ) / (N + 1 : ℝ) *
                  (if h' : i ≠ j ∧ 0 < ((delHist k j hr).1 i : ℕ) then
                    φ (stepHist (delHist k j hr) i j h'.1 h'.2) - φ (delHist k j hr)
                  else 0)
              else 0) := by
          by_cases hj : 0 < (k.1 j : ℕ)
          · have hi' : 0 < ((delHist k j hj).1 i : ℕ) := by
              rw [delHist_coord_ne _ hij]; exact hi
            have hh' : i ≠ j ∧ 0 < ((delHist k j hj).1 i : ℕ) := ⟨hij, hi'⟩
            have hdi_cast : ((delHist k j hj).1 i : ℝ) = (k.1 i : ℝ) := by
              exact_mod_cast delHist_coord_ne k hij hj
            simp only [dite_eq_left_of_eq_true (eq_true hj),
              dite_eq_left_of_eq_true (eq_true hh')]
            rw [hdi_cast]
            ring
          · simp [hj]
        have h_i_rhs :
            (k.1 i : ℝ) / (N + 1 : ℝ) *
              (if h' : i ≠ j ∧ 0 < ((delHist k i hi).1 i : ℕ) then
                ((delHist k i hi).1 i : ℝ) * kRate i j *
                  (φ (stepHist (delHist k i hi) i j h'.1 h'.2) - φ (delHist k i hi))
              else 0) =
            (k.1 i : ℝ) * kRate i j *
              (if h' : i ≠ j ∧ 0 < ((delHist k i hi).1 i : ℕ) then
                ((delHist k i hi).1 i : ℝ) / (N + 1 : ℝ) *
                  (φ (stepHist (delHist k i hi) i j h'.1 h'.2) - φ (delHist k i hi))
              else 0) := by
          by_cases h' : i ≠ j ∧ 0 < ((delHist k i hi).1 i : ℕ)
          · simp only [dite_eq_left_of_eq_true (eq_true h')]; ring
          · simp only [dite_eq_right_of_eq_false (eq_false h'), mul_zero]
        rw [h_i_rhs, h_j_rhs, ← mul_add, ← h_i_term, ← h_j_term]
        congr 1
        ring
      linear_combination hij_part + hrest
    · -- Case ¬ (i ≠ j ∧ 0 < k_i): both sides vanish
      simp only [h, ↓reduceDIte]
      symm
      unfold deletionKernel
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : 0 < (k.1 r : ℕ)
      · simp only [hr, ↓reduceDIte]
        have hnot : ¬ (i ≠ j ∧ 0 < ((delHist k r hr).1 i : ℕ)) := by
          intro ⟨hij, hi'⟩
          apply h
          refine ⟨hij, ?_⟩
          by_cases hri : r = i
          · subst hri; exact hr
          · rw [delHist_coord_ne _ (Ne.symm hri)] at hi'; exact hi'
        simp only [hnot, ↓reduceDIte, mul_zero]
      · simp only [hr, ↓reduceDIte]
  refine ⟨hP_freq, hInter, ?_⟩
  -- Part 3: finite-alphabet pushforward nesting
  intro U _ kRateU cU μ hμ0 hμ1 hbal
  let ν : HistGrid n N → U → ℝ := fun k' u =>
    ∑ k : HistGrid n (N + 1), μ k u * deletionKernel (fun x => if x = k' then 1 else 0) k
  have hpush : ∀ g : U → HistGrid n N → ℝ,
      ∑ k' : HistGrid n N, ∑ u : U, ν k' u * g u k' =
        ∑ k : HistGrid n (N + 1), ∑ u : U, μ k u * deletionKernel (g u) k := by
    intro g
    calc ∑ k' : HistGrid n N, ∑ u : U, ν k' u * g u k'
        = ∑ u : U, ∑ k' : HistGrid n N,
            (∑ k : HistGrid n (N + 1),
              μ k u * deletionKernel (fun x => if x = k' then 1 else 0) k) * g u k' := by
          rw [Finset.sum_comm]
      _ = ∑ u : U, ∑ k' : HistGrid n N, ∑ k : HistGrid n (N + 1),
            μ k u * (deletionKernel (fun x => if x = k' then 1 else 0) k * g u k') := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ u : U, ∑ k : HistGrid n (N + 1), ∑ k' : HistGrid n N,
            μ k u * (deletionKernel (fun x => if x = k' then 1 else 0) k * g u k') := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : U, ∑ k : HistGrid n (N + 1), μ k u * deletionKernel (g u) k := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, sum_deletionKernel_indicator (g u) k]
      _ = ∑ k : HistGrid n (N + 1), ∑ u : U, μ k u * deletionKernel (g u) k := Finset.sum_comm
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · intro k' u
    refine Finset.sum_nonneg fun k _ => mul_nonneg (hμ0 k u) ?_
    apply deletionKernel_nonneg
    intro x
    split_ifs <;> norm_num
  · have h1 := hpush (fun _ _ => (1 : ℝ))
    simp only [mul_one, deletionKernel_const] at h1
    rw [h1, hμ1]
  · intro φ
    rw [hpush (fun u k' => replicaGen (kRateU u) φ k')]
    have heq : ∀ k u, deletionKernel (replicaGen (kRateU u) φ) k =
        replicaGen (kRateU u) (deletionKernel φ) k := fun k u =>
      (hInter (kRateU u) φ k).symm
    simp_rw [heq]
    exact hbal (deletionKernel φ)
  · rw [hpush (fun u k' => ∑ i, cU u i * histFreq k' i)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [deletionKernel_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deletionKernel_const_mul, hP_freq k i]

/-! ### Theorem 4.2 (Part B): Dobrushin Contraction & Geometric Iteration -/

theorem contraction_block_iteration_and_hausdorff_rate_proof :
    (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (eps : ℝ) (v : Fin n → ℝ),
      (∀ j, ∑ i, P i j = 1) →
      (∀ i j, eps ≤ P i j) →
      0 ≤ eps → (n : ℝ) * eps ≤ 1 →
      (∑ j, v j = 0) →
      vecL1 (P.mulVec v) ≤ (1 - (n : ℝ) * eps) * vecL1 v) ∧
    (∀ (theta beta : ℝ) (e : ℕ → ℝ),
      0 ≤ theta → theta < 1 → 0 ≤ beta →
      e 0 ≤ 2 → (∀ k, e (k + 1) ≤ theta * e k + beta) →
      (∀ m : ℕ, e m ≤ 2 * theta ^ m + beta / (1 - theta)) ∧
      (∀ (M Cper d : ℝ), 0 < M → 0 ≤ Cper →
        (∀ k : ℕ, 1 ≤ k → d ≤ M * e k + Cper / (k : ℝ)) →
        d ≤ M * beta / (1 - theta))) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Dobrushin contraction 1 - n * eps
    intro n P eps v hcol hge _ _ hv0
    unfold vecL1
    have hshift : ∀ i : Fin n, (P.mulVec v) i = ∑ j : Fin n, (P i j - eps) * v j := by
      intro i
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hv0, mul_zero, sub_zero]
    calc ∑ i : Fin n, |(P.mulVec v) i|
        = ∑ i : Fin n, |∑ j : Fin n, (P i j - eps) * v j| := by
          refine Finset.sum_congr rfl fun i _ => by rw [hshift i]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(P i j - eps) * v j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, (P i j - eps) * |v j| := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hge i j))]
      _ = ∑ j : Fin n, ∑ i : Fin n, (P i j - eps) * |v j| :=
          Finset.sum_comm (f := fun i j => (P i j - eps) * |v j|)
      _ = ∑ j : Fin n, (1 - (n : ℝ) * eps) * |v j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcol j, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 - (n : ℝ) * eps) * ∑ j : Fin n, |v j| := (Finset.mul_sum _ _ _).symm
  · -- Part 2: geometric iteration & limit bound
    intro theta beta e hth0 hth1 hbeta he0 hstep
    have h1m : 0 < 1 - theta := by linarith
    have h1m_ne : 1 - theta ≠ 0 := ne_of_gt h1m
    have hiter : ∀ m : ℕ, e m ≤ 2 * theta ^ m + beta / (1 - theta) := by
      intro m
      induction m with
      | zero =>
          have hdiv0 : 0 ≤ beta / (1 - theta) := div_nonneg hbeta (le_of_lt h1m)
          simpa using add_le_add he0 hdiv0
      | succ m ih =>
          have h1 : e (m + 1) ≤ theta * (2 * theta ^ m + beta / (1 - theta)) + beta :=
            le_trans (hstep m) (add_le_add (mul_le_mul_of_nonneg_left ih hth0) (le_refl beta))
          have halg : theta * (2 * theta ^ m + beta / (1 - theta)) + beta =
              2 * theta ^ (m + 1) + beta / (1 - theta) := by
            rw [pow_succ']
            field_simp [h1m_ne]
            ring
          linarith
    refine ⟨hiter, ?_⟩
    intro M Cper d hM hCper hd
    let rhs : ℕ → ℝ := fun k => M * (2 * theta ^ k + beta / (1 - theta)) + Cper / (k : ℝ)
    have htend : Tendsto rhs atTop (nhds (M * beta / (1 - theta))) := by
      have h1 : Tendsto (fun k : ℕ => theta ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hth0 hth1
      have h2 : Tendsto (fun k : ℕ => Cper / (k : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat Cper
      have hcomb := ((h1.const_mul 2).add (tendsto_const_nhds (x := beta / (1 - theta)))).const_mul M |>.add h2
      have hlim : M * (2 * 0 + beta / (1 - theta)) + 0 = M * beta / (1 - theta) := by ring
      simpa only [rhs, hlim] using hcomb
    have hev : ∀ᶠ k : ℕ in atTop, d ≤ rhs k := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun k hk => ?_⟩
      exact le_trans (hd k hk)
        (add_le_add (mul_le_mul_of_nonneg_left (hiter k) (le_of_lt hM)) (le_refl _))
    exact ge_of_tendsto htend hev

/-! ### Theorem 4.3(1): Reversible Triangle `Ω(1/√N)` Lower Bound -/

private lemma tri_gen_comp_D {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (f : ℝ → ℝ) (k : HistGrid 3 N) :
    let D : HistGrid 3 N → ℝ := fun x => histFreq x 0 - histFreq x 1
    let x0 : ℝ := histFreq k 0
    let x1 : ℝ := histFreq k 1
    let x2 : ℝ := histFreq k 2
    let invN : ℝ := (N : ℝ)⁻¹
    replicaGen (triRateMat r) (fun x => f (D x)) k =
      (N : ℝ) * (x0 * r * (f (D k - 2 * invN) - f (D k)) +
                 x1 * r * (f (D k + 2 * invN) - f (D k)) +
                 x0 * (f (D k - invN) - f (D k)) +
                 x2 * (f (D k + invN) - f (D k)) +
                 x1 * (f (D k + invN) - f (D k)) +
                 x2 * (f (D k - invN) - f (D k))) := by
  dsimp only
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ (i j : Fin 3) (hij : i ≠ j) (δ : ℝ),
      (∀ (hi : 0 < (k.1 i : ℕ)),
        histFreq (stepHist k i j hij hi) 0 - histFreq (stepHist k i j hij hi) 1 =
          (histFreq k 0 - histFreq k 1) + δ) →
      (if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
        (k.1 i : ℝ) * triRateMat r i j *
          (f (histFreq (stepHist k i j h.1 h.2) 0 - histFreq (stepHist k i j h.1 h.2) 1) -
            f (histFreq k 0 - histFreq k 1))
      else 0) =
      (N : ℝ) * (histFreq k i * triRateMat r i j *
        (f ((histFreq k 0 - histFreq k 1) + δ) - f (histFreq k 0 - histFreq k 1))) := by
    intro i j hij δ hδ
    by_cases hi : 0 < (k.1 i : ℕ)
    · have hh : i ≠ j ∧ 0 < (k.1 i : ℕ) := ⟨hij, hi⟩
      rw [dite_eq_left_of_eq_true (eq_true hh), hδ hi]
      unfold histFreq
      field_simp [hN_ne]
    · have hk0 : (k.1 i : ℕ) = 0 := by omega
      have hnot : ¬ (i ≠ j ∧ 0 < (k.1 i : ℕ)) := fun h => hi h.2
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      simp [hk0, histFreq]
  unfold replicaGen
  simp only [Fin.sum_univ_three]
  -- Simplify diagonal terms to 0
  have hdiag : ∀ i : Fin 3,
      (if h : i ≠ i ∧ 0 < (k.1 i : ℕ) then
        (k.1 i : ℝ) * triRateMat r i i *
          (f (histFreq (stepHist k i i h.1 h.2) 0 - histFreq (stepHist k i i h.1 h.2) 1) -
            f (histFreq k 0 - histFreq k 1))
      else 0) = 0 := fun i => by simp
  rw [hdiag 0, hdiag 1, hdiag 2]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hd01 : ∀ hi : 0 < (k.1 0 : ℕ),
      histFreq (stepHist k 0 1 h01 hi) 0 - histFreq (stepHist k 0 1 h01 hi) 1 =
        (histFreq k 0 - histFreq k 1) + (-2 * (N : ℝ)⁻¹) := fun hi => by
    unfold histFreq
    rw [stepHist_coord_fst, stepHist_coord_snd, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  have hd10 : ∀ hi : 0 < (k.1 1 : ℕ),
      histFreq (stepHist k 1 0 h10 hi) 0 - histFreq (stepHist k 1 0 h10 hi) 1 =
        (histFreq k 0 - histFreq k 1) + (2 * (N : ℝ)⁻¹) := fun hi => by
    unfold histFreq
    rw [stepHist_coord_snd, stepHist_coord_fst, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  have hd02 : ∀ hi : 0 < (k.1 0 : ℕ),
      histFreq (stepHist k 0 2 h02 hi) 0 - histFreq (stepHist k 0 2 h02 hi) 1 =
        (histFreq k 0 - histFreq k 1) + (-(N : ℝ)⁻¹) := fun hi => by
    unfold histFreq
    rw [stepHist_coord_fst, stepHist_coord_other _ _ _ (by decide) (by decide),
      Nat.cast_sub hi, Nat.cast_one]
    field_simp [hN_ne]; ring
  have hd20 : ∀ hi : 0 < (k.1 2 : ℕ),
      histFreq (stepHist k 2 0 h20 hi) 0 - histFreq (stepHist k 2 0 h20 hi) 1 =
        (histFreq k 0 - histFreq k 1) + (N : ℝ)⁻¹ := fun hi => by
    unfold histFreq
    rw [stepHist_coord_snd, stepHist_coord_other _ _ _ (by decide) (by decide),
      Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  have hd12 : ∀ hi : 0 < (k.1 1 : ℕ),
      histFreq (stepHist k 1 2 h12 hi) 0 - histFreq (stepHist k 1 2 h12 hi) 1 =
        (histFreq k 0 - histFreq k 1) + (N : ℝ)⁻¹ := fun hi => by
    unfold histFreq
    rw [stepHist_coord_other _ _ _ (by decide) (by decide), stepHist_coord_fst,
      Nat.cast_sub hi, Nat.cast_one]
    field_simp [hN_ne]; ring
  have hd21 : ∀ hi : 0 < (k.1 2 : ℕ),
      histFreq (stepHist k 2 1 h21 hi) 0 - histFreq (stepHist k 2 1 h21 hi) 1 =
        (histFreq k 0 - histFreq k 1) + (-(N : ℝ)⁻¹) := fun hi => by
    unfold histFreq
    rw [stepHist_coord_other _ _ _ (by decide) (by decide), stepHist_coord_snd,
      Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  rw [hterm 0 1 h01 _ hd01, hterm 0 2 h02 _ hd02, hterm 1 0 h10 _ hd10,
      hterm 1 2 h12 _ hd12, hterm 2 0 h20 _ hd20, hterm 2 1 h21 _ hd21]
  have hr01 : triRateMat r 0 1 = r := rfl
  have hr10 : triRateMat r 1 0 = r := rfl
  have hr02 : triRateMat r 0 2 = 1 := rfl
  have hr20 : triRateMat r 2 0 = 1 := rfl
  have hr12 : triRateMat r 1 2 = 1 := rfl
  have hr21 : triRateMat r 2 1 = 1 := rfl
  rw [hr01, hr10, hr02, hr20, hr12, hr21]
  have hneg2 : -2 * (N : ℝ)⁻¹ = -(2 * (N : ℝ)⁻¹) := by ring
  simp only [hneg2, ← sub_eq_add_neg]
  ring

private lemma weighted_holder_2_1_4 {ι : Type*} [Fintype ι] (μ a : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, μ i * (a i) ^ 2) ^ 3 ≤
      (∑ i, μ i * a i) ^ 2 * (∑ i, μ i * (a i) ^ 4) := by
  set E1 : ℝ := ∑ i, μ i * a i
  set E2 : ℝ := ∑ i, μ i * (a i) ^ 2
  set E3 : ℝ := ∑ i, μ i * (a i) ^ 3
  set E4 : ℝ := ∑ i, μ i * (a i) ^ 4
  have hE1 : 0 ≤ E1 := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (ha i)
  have hE2 : 0 ≤ E2 := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)
  have hE4 : 0 ≤ E4 := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (pow_nonneg (ha i) 4)
  rcases eq_or_lt_of_le hE2 with hE2_zero | hE2_pos
  · rw [← hE2_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  -- Cauchy-Schwarz #1: E2^2 ≤ E1 * E3
  have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt (μ i * a i)) (fun i => Real.sqrt (μ i * a i) * a i)
    have hL : ∑ i, Real.sqrt (μ i * a i) * (Real.sqrt (μ i * a i) * a i) = E2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (μ i * a i) * Real.sqrt (μ i * a i) = μ i * a i :=
        Real.mul_self_sqrt (mul_nonneg (hμ i) (ha i))
      calc Real.sqrt (μ i * a i) * (Real.sqrt (μ i * a i) * a i)
          = (Real.sqrt (μ i * a i) * Real.sqrt (μ i * a i)) * a i := by ring
        _ = μ i * a i * a i := by rw [hsq]
        _ = μ i * (a i) ^ 2 := by ring
    have hR1 : ∑ i, (Real.sqrt (μ i * a i)) ^ 2 = E1 := by
      refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hμ i) (ha i))
    have hR2 : ∑ i, (Real.sqrt (μ i * a i) * a i) ^ 2 = E3 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ i) (ha i))]
      ring
    rw [hL, hR1, hR2] at hcs
    exact hcs
  -- Cauchy-Schwarz #2: E3^2 ≤ E2 * E4
  have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt (μ i) * a i) (fun i => Real.sqrt (μ i) * (a i) ^ 2)
    have hL : ∑ i, (Real.sqrt (μ i) * a i) * (Real.sqrt (μ i) * (a i) ^ 2) = E3 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ i)
      calc (Real.sqrt (μ i) * a i) * (Real.sqrt (μ i) * (a i) ^ 2)
          = (Real.sqrt (μ i) * Real.sqrt (μ i)) * (a i) ^ 3 := by ring
        _ = μ i * (a i) ^ 3 := by rw [hsq]
    have hR1 : ∑ i, (Real.sqrt (μ i) * a i) ^ 2 = E2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hμ i)]
    have hR2 : ∑ i, (Real.sqrt (μ i) * (a i) ^ 2) ^ 2 = E4 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hμ i)]
      ring
    rw [hL, hR1, hR2] at hcs
    exact hcs
  have hE3 : 0 ≤ E3 := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (pow_nonneg (ha i) 3)
  have hpow4 : E2 ^ 4 ≤ E1 ^ 2 * E2 * E4 := by
    calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
      _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = E1 ^ 2 * E3 ^ 2 := by ring
      _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = E1 ^ 2 * E2 * E4 := by ring
  nlinarith

private lemma tri_stationary_bounds {N : ℕ} (hN : 1 ≤ N)
    (hLD : ∀ k : HistGrid 3 N,
      replicaGen (triRateMat (triFeedbackRate (histFreq k 0 - histFreq k 1)))
        (fun x => histFreq x 0 - histFreq x 1) k =
      -(1 + 2 * triFeedbackRate (histFreq k 0 - histFreq k 1)) * (histFreq k 0 - histFreq k 1))
    (hLD2 : ∀ k : HistGrid 3 N,
      replicaGen (triRateMat (triFeedbackRate (histFreq k 0 - histFreq k 1)))
        (fun x => (histFreq x 0 - histFreq x 1) ^ 2) k =
      -2 * (1 + 2 * triFeedbackRate (histFreq k 0 - histFreq k 1)) * (histFreq k 0 - histFreq k 1) ^ 2 +
        ((4 * triFeedbackRate (histFreq k 0 - histFreq k 1) + 1) * (histFreq k 0 + histFreq k 1) +
          2 * histFreq k 2) / (N : ℝ))
    (hLD4 : ∀ k : HistGrid 3 N,
      replicaGen (triRateMat (triFeedbackRate (histFreq k 0 - histFreq k 1)))
        (fun x => (histFreq x 0 - histFreq x 1) ^ 4) k ≤
      -8 * (histFreq k 0 - histFreq k 1) ^ 4 +
        42 * (histFreq k 0 - histFreq k 1) ^ 2 / (N : ℝ) +
        56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 3)
    (μ : HistGrid 3 N → ℝ) (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : ∑ k, μ k = 1)
    (hstat : ∀ φ : HistGrid 3 N → ℝ,
      ∑ k, μ k * replicaGen (triRateMat (triFeedbackRate (histFreq k 0 - histFreq k 1))) φ k = 0) :
    let D : HistGrid 3 N → ℝ := fun k => histFreq k 0 - histFreq k 1
    let r : HistGrid 3 N → ℝ := fun k => triFeedbackRate (D k)
    1 / (4 * (N : ℝ)) ≤ ∑ k, μ k * (D k) ^ 2 ∧
    ∑ k, μ k * (D k) ^ 2 ≤ 7 / (4 * (N : ℝ)) ∧
    ∑ k, μ k * (D k) ^ 4 ≤ 20 / (N : ℝ) ^ 2 ∧
    ∑ k, μ k * (r k * D k) = ((1 : ℝ) / 6) * ∑ k, μ k * |D k| ∧
    1 / (48 * Real.sqrt (20 * (N : ℝ))) ≤ ∑ k, μ k * (r k * D k) := by
  dsimp only
  set D : HistGrid 3 N → ℝ := fun k => histFreq k 0 - histFreq k 1
  set r : HistGrid 3 N → ℝ := fun k => triFeedbackRate (D k)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hfreq_sum : ∀ k : HistGrid 3 N, histFreq k 0 + histFreq k 1 + histFreq k 2 = 1 := by
    intro k
    have hk := k.2
    simp only [Fin.sum_univ_three] at hk
    unfold histFreq
    have hk' : (k.1 0 : ℝ) + (k.1 1 : ℝ) + (k.1 2 : ℝ) = (N : ℝ) := by exact_mod_cast hk
    field_simp [hN_ne]
    exact hk'
  have hfreq_nn : ∀ (k : HistGrid 3 N) (i : Fin 3), 0 ≤ histFreq k i := fun k i =>
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
  have hr_bounds : ∀ k : HistGrid 3 N, (1 : ℝ) / 2 ≤ r k ∧ r k ≤ (3 : ℝ) / 2 := by
    intro k
    simp only [r, triFeedbackRate]
    split_ifs <;> constructor <;> norm_num
  set E1 : ℝ := ∑ k, μ k * |D k|
  set E2 : ℝ := ∑ k, μ k * (D k) ^ 2
  set E4 : ℝ := ∑ k, μ k * (D k) ^ 4
  have hB0_bounds : ∀ k : HistGrid 3 N,
      2 ≤ (4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2 ∧
      (4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2 ≤ 7 := by
    intro k
    have hsum := hfreq_sum k
    have hx0 := hfreq_nn k 0
    have hx1 := hfreq_nn k 1
    have hx2 := hfreq_nn k 2
    have hrlo := (hr_bounds k).1
    have hrhi := (hr_bounds k).2
    constructor <;> nlinarith
  have hE2_eq :
      ∑ k, μ k * (2 * (1 + 2 * r k) * (D k) ^ 2) =
        (∑ k, μ k * ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2)) / (N : ℝ) := by
    have h0 := hstat (fun x => (D x) ^ 2)
    have hcongr : ∑ k, μ k * replicaGen (triRateMat (r k)) (fun x => (D x) ^ 2) k =
        ∑ k, μ k * (-2 * (1 + 2 * r k) * (D k) ^ 2 +
          ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) / (N : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by rw [hLD2 k]
    rw [hcongr] at h0
    have hrew :
        ∑ k, μ k * (-2 * (1 + 2 * r k) * (D k) ^ 2 +
          ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) / (N : ℝ)) =
        -(∑ k, μ k * (2 * (1 + 2 * r k) * (D k) ^ 2)) +
          (∑ k, μ k * ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2)) / (N : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hE2_lo_sum : 4 * E2 ≤ ∑ k, μ k * (2 * (1 + 2 * r k) * (D k) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hrlo := (hr_bounds k).1
    have hnn : 0 ≤ μ k * (D k) ^ 2 := mul_nonneg (hμ0 k) (sq_nonneg _)
    nlinarith
  have hE2_hi_sum : ∑ k, μ k * (2 * (1 + 2 * r k) * (D k) ^ 2) ≤ 8 * E2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hrhi := (hr_bounds k).2
    have hnn : 0 ≤ μ k * (D k) ^ 2 := mul_nonneg (hμ0 k) (sq_nonneg _)
    nlinarith
  have hB0_lo_sum : 2 ≤ ∑ k, μ k * ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) := by
    calc (2 : ℝ) = ∑ k, μ k * 2 := by rw [← Finset.sum_mul, hμ1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB0_bounds k).1 (hμ0 k)
  have hB0_hi_sum : ∑ k, μ k * ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) ≤ 7 := by
    calc _ ≤ ∑ k, μ k * 7 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB0_bounds k).2 (hμ0 k)
      _ = 7 := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hE2_lo : 1 / (4 * (N : ℝ)) ≤ E2 := by
    have h1 : 2 / (N : ℝ) ≤ 8 * E2 := by
      have := div_le_div_of_nonneg_right hB0_lo_sum (le_of_lt hN_pos)
      linarith
    have h2 : 2 / (N : ℝ) = 8 * (1 / (4 * (N : ℝ))) := by field_simp [hN_ne]; ring
    linarith
  have hE2_hi : E2 ≤ 7 / (4 * (N : ℝ)) := by
    have h1 : 4 * E2 ≤ 7 / (N : ℝ) := by
      have := div_le_div_of_nonneg_right hB0_hi_sum (le_of_lt hN_pos)
      linarith
    have h2 : 7 / (N : ℝ) = 4 * (7 / (4 * (N : ℝ))) := by field_simp [hN_ne]
    linarith
  have hE4_hi : E4 ≤ 20 / (N : ℝ) ^ 2 := by
    have h0 := hstat (fun x => (D x) ^ 4)
    have hle_sum :
        0 ≤ ∑ k, μ k * (-8 * (D k) ^ 4 + 42 * (D k) ^ 2 / (N : ℝ) +
              56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 3) := by
      rw [← h0]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hLD4 k) (hμ0 k)
    have hexpand :
        ∑ k, μ k * (-8 * (D k) ^ 4 + 42 * (D k) ^ 2 / (N : ℝ) +
            56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 3) =
        -8 * E4 + 42 * E2 / (N : ℝ) + 56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 3 := by
      have hs1 : ∑ k, μ k * (-8 * (D k) ^ 4) = -8 * E4 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hs2 : ∑ k, μ k * (42 * (D k) ^ 2 / (N : ℝ)) = 42 * E2 / (N : ℝ) := by
        calc ∑ k, μ k * (42 * (D k) ^ 2 / (N : ℝ))
            = ∑ k, (42 / (N : ℝ)) * (μ k * (D k) ^ 2) :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = (42 / (N : ℝ)) * E2 := (Finset.mul_sum _ _ _).symm
          _ = 42 * E2 / (N : ℝ) := by ring
      have hs3 : ∑ k, μ k * (56 / (N : ℝ) ^ 2) = 56 / (N : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, hμ1, one_mul]
      have hs4 : ∑ k, μ k * (28 / (N : ℝ) ^ 3) = 28 / (N : ℝ) ^ 3 := by
        rw [← Finset.sum_mul, hμ1, one_mul]
      simp_rw [mul_add, Finset.sum_add_distrib, hs1, hs2, hs3, hs4]
    have hN3_le : 28 / (N : ℝ) ^ 3 ≤ 28 / (N : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have h42_le : 42 * E2 / (N : ℝ) ≤ (42 * 7 / 4) / (N : ℝ) ^ 2 := by
      have h1 : 42 * E2 ≤ 42 * (7 / (4 * (N : ℝ))) := by linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
      have h3 : 42 * (7 / (4 * (N : ℝ))) / (N : ℝ) = (42 * 7 / 4) / (N : ℝ) ^ 2 := by
        field_simp [hN_ne]
      linarith
    have h8E4 : 8 * E4 ≤ 160 / (N : ℝ) ^ 2 := by
      have hcomb : (42 * 7 / 4) / (N : ℝ) ^ 2 + 56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 2 ≤
          160 / (N : ℝ) ^ 2 := by
        have hpos2 : 0 < (N : ℝ) ^ 2 := by positivity
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpos2)
      linarith
    have h8eq : 160 / (N : ℝ) ^ 2 = 8 * (20 / (N : ℝ) ^ 2) := by ring
    linarith
  have hcur_eq : ∑ k, μ k * (r k * D k) = ((1 : ℝ) / 6) * E1 := by
    have h0 := hstat D
    have hcongr : ∑ k, μ k * replicaGen (triRateMat (r k)) D k =
        ∑ k, μ k * (-(1 + 2 * r k) * D k) := Finset.sum_congr rfl fun k _ => by rw [hLD k]
    rw [hcongr] at h0
    have hpt_a : ∀ k, (1 + 2 * r k) * D k = 3 * D k + |D k| := by
      intro k
      simp only [r, triFeedbackRate]
      split_ifs with hd
      · rw [abs_of_nonneg hd]; ring
      · rw [abs_of_neg (lt_of_not_ge hd)]; ring
    have hpt_r : ∀ k, r k * D k = D k + |D k| / 2 := by
      intro k
      simp only [r, triFeedbackRate]
      split_ifs with hd
      · rw [abs_of_nonneg hd]; ring
      · rw [abs_of_neg (lt_of_not_ge hd)]; ring
    have hsum_D : 3 * (∑ k, μ k * D k) + E1 = 0 := by
      have heq : ∑ k, μ k * (-(1 + 2 * r k) * D k) = -(3 * (∑ k, μ k * D k) + E1) := by
        calc ∑ k, μ k * (-(1 + 2 * r k) * D k)
            = ∑ k, -(μ k * ((1 + 2 * r k) * D k)) :=
              Finset.sum_congr rfl fun k _ => by ring
          _ = -∑ k, μ k * (3 * D k + |D k|) := by
              rw [Finset.sum_neg_distrib]
              congr 1
              exact Finset.sum_congr rfl fun k _ => by rw [hpt_a k]
          _ = -(3 * (∑ k, μ k * D k) + E1) := by
              congr 1
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    calc ∑ k, μ k * (r k * D k)
        = ∑ k, μ k * (D k + |D k| / 2) := Finset.sum_congr rfl fun k _ => by rw [hpt_r k]
      _ = (∑ k, μ k * D k) + E1 / 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ((1 : ℝ) / 6) * E1 := by linarith
  have hcur_lo : 1 / (48 * Real.sqrt (20 * (N : ℝ))) ≤ ∑ k, μ k * (r k * D k) := by
    rw [hcur_eq]
    have hhold : E2 ^ 3 ≤ E1 ^ 2 * E4 := by
      have h := weighted_holder_2_1_4 μ (fun k => |D k|) hμ0 (fun k => abs_nonneg _)
      have hE2_eq' : ∑ k, μ k * |D k| ^ 2 = E2 :=
        Finset.sum_congr rfl fun k _ => by rw [sq_abs]
      have hE4_eq' : ∑ k, μ k * |D k| ^ 4 = E4 :=
        Finset.sum_congr rfl fun k _ => by
          have : |D k| ^ 4 = (D k) ^ 4 := by
            calc |D k| ^ 4 = (|D k| ^ 2) ^ 2 := by ring
              _ = ((D k) ^ 2) ^ 2 := by rw [sq_abs]
              _ = (D k) ^ 4 := by ring
          rw [this]
      rw [hE2_eq', hE4_eq'] at h
      exact h
    have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun k _ => mul_nonneg (hμ0 k) (abs_nonneg _)
    have hE2_cube : (1 / (4 * (N : ℝ))) ^ 3 ≤ E2 ^ 3 :=
      pow_le_pow_left₀ (by positivity) hE2_lo 3
    have hE1_sq_ge : 1 / (64 * 20 * (N : ℝ)) ≤ E1 ^ 2 := by
      have h1 : (1 / (4 * (N : ℝ))) ^ 3 ≤ E1 ^ 2 * (20 / (N : ℝ) ^ 2) :=
        le_trans hE2_cube (le_trans hhold (mul_le_mul_of_nonneg_left hE4_hi (sq_nonneg _)))
      have hpos2 : 0 < 20 / (N : ℝ) ^ 2 := by positivity
      have h2 : (1 / (4 * (N : ℝ))) ^ 3 / (20 / (N : ℝ) ^ 2) ≤ E1 ^ 2 :=
        (div_le_iff₀ hpos2).mpr (by linarith)
      have halg : (1 / (4 * (N : ℝ))) ^ 3 / (20 / (N : ℝ) ^ 2) = 1 / (64 * 20 * (N : ℝ)) := by
        field_simp [hN_ne]
        ring
      linarith
    have hsq_rhs : (1 / (8 * Real.sqrt (20 * (N : ℝ)))) ^ 2 = 1 / (64 * 20 * (N : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hE1_lo : 1 / (8 * Real.sqrt (20 * (N : ℝ))) ≤ E1 := by
      have hnn_l : 0 ≤ 1 / (8 * Real.sqrt (20 * (N : ℝ))) := by positivity
      rw [← hsq_rhs] at hE1_sq_ge
      nlinarith
    have hdiv6 : 1 / (48 * Real.sqrt (20 * (N : ℝ))) =
        ((1 : ℝ) / 6) * (1 / (8 * Real.sqrt (20 * (N : ℝ)))) := by ring
    linarith
  exact ⟨hE2_lo, hE2_hi, hE4_hi, hcur_eq, hcur_lo⟩

theorem reversible_triangle_sqrtN_lower_bound_proof
    {N : ℕ} (hN : 1 ≤ N) :
    let D : HistGrid 3 N → ℝ := fun k => histFreq k 0 - histFreq k 1
    let r : HistGrid 3 N → ℝ := fun k => triFeedbackRate (D k)
    let L : (HistGrid 3 N → ℝ) → HistGrid 3 N → ℝ :=
      fun φ k => replicaGen (triRateMat (r k)) φ k
    (∀ k, L D k = -(1 + 2 * r k) * D k) ∧
    (∀ k, L (fun x => (D x) ^ 2) k =
      -2 * (1 + 2 * r k) * (D k) ^ 2 +
        ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) / (N : ℝ)) ∧
    (∀ k, L (fun x => (D x) ^ 4) k ≤
      -8 * (D k) ^ 4 + 42 * (D k) ^ 2 / (N : ℝ) + 56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 3) ∧
    (∀ μ : HistGrid 3 N → ℝ,
      (∀ k, 0 ≤ μ k) → (∑ k, μ k = 1) → (∀ φ, ∑ k, μ k * L φ k = 0) →
      1 / (4 * (N : ℝ)) ≤ ∑ k, μ k * (D k) ^ 2 ∧
      ∑ k, μ k * (D k) ^ 2 ≤ 7 / (4 * (N : ℝ)) ∧
      ∑ k, μ k * (D k) ^ 4 ≤ 20 / (N : ℝ) ^ 2 ∧
      ∑ k, μ k * (r k * D k) = ((1 : ℝ) / 6) * ∑ k, μ k * |D k| ∧
      1 / (48 * Real.sqrt (20 * (N : ℝ))) ≤ ∑ k, μ k * (r k * D k)) := by
  dsimp only
  set D : HistGrid 3 N → ℝ := fun k => histFreq k 0 - histFreq k 1
  set r : HistGrid 3 N → ℝ := fun k => triFeedbackRate (D k)
  set L : (HistGrid 3 N → ℝ) → HistGrid 3 N → ℝ := fun φ k => replicaGen (triRateMat (r k)) φ k
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hfreq_sum : ∀ k : HistGrid 3 N, histFreq k 0 + histFreq k 1 + histFreq k 2 = 1 := by
    intro k
    have hk := k.2
    simp only [Fin.sum_univ_three] at hk
    unfold histFreq
    have hk' : (k.1 0 : ℝ) + (k.1 1 : ℝ) + (k.1 2 : ℝ) = (N : ℝ) := by exact_mod_cast hk
    field_simp [hN_ne]
    exact hk'
  have hfreq_nn : ∀ (k : HistGrid 3 N) (i : Fin 3), 0 ≤ histFreq k i := fun k i =>
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
  have hr_bounds : ∀ k : HistGrid 3 N, (1 : ℝ) / 2 ≤ r k ∧ r k ≤ (3 : ℝ) / 2 := by
    intro k
    simp only [r, triFeedbackRate]
    split_ifs <;> constructor <;> norm_num
  have hLD : ∀ k, L D k = -(1 + 2 * r k) * D k := by
    intro k
    have h := tri_gen_comp_D hN (r k) id k
    change L D k = _ at h
    rw [h]
    simp only [id_eq, D]
    field_simp [hN_ne]
    ring
  have hLD2 : ∀ k, L (fun x => (D x) ^ 2) k =
      -2 * (1 + 2 * r k) * (D k) ^ 2 +
        ((4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) / (N : ℝ) := by
    intro k
    have h := tri_gen_comp_D hN (r k) (fun t => t ^ 2) k
    change L (fun x => (D x) ^ 2) k = _ at h
    rw [h]
    simp only [D]
    field_simp [hN_ne]
    ring
  have hLD4 : ∀ k, L (fun x => (D x) ^ 4) k ≤
      -8 * (D k) ^ 4 + 42 * (D k) ^ 2 / (N : ℝ) + 56 / (N : ℝ) ^ 2 + 28 / (N : ℝ) ^ 3 := by
    intro k
    have h := tri_gen_comp_D hN (r k) (fun t => t ^ 4) k
    change L (fun x => (D x) ^ 4) k = _ at h
    rw [h]
    have hsum := hfreq_sum k
    have hx0 := hfreq_nn k 0
    have hx1 := hfreq_nn k 1
    have hx2 := hfreq_nn k 2
    have hrlo := (hr_bounds k).1
    have hrhi := (hr_bounds k).2
    have hexact :
        (N : ℝ) * (histFreq k 0 * r k * ((D k - 2 * (N : ℝ)⁻¹) ^ 4 - (D k) ^ 4) +
                   histFreq k 1 * r k * ((D k + 2 * (N : ℝ)⁻¹) ^ 4 - (D k) ^ 4) +
                   histFreq k 0 * ((D k - (N : ℝ)⁻¹) ^ 4 - (D k) ^ 4) +
                   histFreq k 2 * ((D k + (N : ℝ)⁻¹) ^ 4 - (D k) ^ 4) +
                   histFreq k 1 * ((D k + (N : ℝ)⁻¹) ^ 4 - (D k) ^ 4) +
                   histFreq k 2 * ((D k - (N : ℝ)⁻¹) ^ 4 - (D k) ^ 4)) =
        -4 * (1 + 2 * r k) * (D k) ^ 4 +
          (6 * (4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 12 * histFreq k 2) *
            (D k) ^ 2 / (N : ℝ) -
          4 * (8 * r k + 1) * (D k) ^ 2 / (N : ℝ) ^ 2 +
          ((16 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) / (N : ℝ) ^ 3 := by
      simp only [D]
      field_simp [hN_ne]
      ring
    rw [hexact]
    have h1 : -4 * (1 + 2 * r k) * (D k) ^ 4 ≤ -8 * (D k) ^ 4 := by
      have : 0 ≤ (D k) ^ 4 := by positivity
      nlinarith
    have h2 : (6 * (4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 12 * histFreq k 2) *
        (D k) ^ 2 / (N : ℝ) ≤ 42 * (D k) ^ 2 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
      have hcoef : 6 * (4 * r k + 1) * (histFreq k 0 + histFreq k 1) + 12 * histFreq k 2 ≤ 42 := by
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have h3 : -(4 * (8 * r k + 1) * (D k) ^ 2 / (N : ℝ) ^ 2) ≤ 56 / (N : ℝ) ^ 2 := by
      have : 0 ≤ 4 * (8 * r k + 1) * (D k) ^ 2 / (N : ℝ) ^ 2 := by positivity
      have : 0 ≤ 56 / (N : ℝ) ^ 2 := by positivity
      linarith
    have h4 : ((16 * r k + 1) * (histFreq k 0 + histFreq k 1) + 2 * histFreq k 2) / (N : ℝ) ^ 3 ≤
        28 / (N : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  exact ⟨hLD, hLD2, hLD4, fun μ hμ0 hμ1 hstat =>
    tri_stationary_bounds hN hLD hLD2 hLD4 μ hμ0 hμ1 hstat⟩

/-! ### Theorem 4.3(2): Parallel Two-Channel Exact Binomial Sharpness -/

private lemma binomial_telescoping_step (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ((2 * (k : ℝ)) - (N : ℝ)) * (Nat.choose N k : ℝ) =
      (N : ℝ) * ((Nat.choose (N - 1) (k - 1) : ℝ) - (Nat.choose (N - 1) k : ℝ)) := by
  have h1 : (k : ℝ) * (Nat.choose N k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
    have hnat : k * Nat.choose N k = N * Nat.choose (N - 1) (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have hN1 : N - 1 + 1 = N := by omega
      have hk1' : k - 1 + 1 = k := by omega
      rw [hN1, hk1'] at h
      linarith
    exact_mod_cast hnat
  have h2 : ((N : ℝ) - (k : ℝ)) * (Nat.choose N k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) k : ℝ) := by
    have hnat : (N - k) * Nat.choose N k = N * Nat.choose (N - 1) k := by
      cases N with
      | zero => omega
      | succ M =>
          simp only [Nat.add_sub_cancel]
          have h1' := Nat.add_one_mul_choose_eq M k
          have h2' := Nat.choose_succ_right_eq (M + 1) k
          linarith
    have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
    rw [← hsub]
    exact_mod_cast hnat
  linarith

private lemma sum_binomial_lower_half (N : ℕ) (_hN : 1 ≤ N) :
    ∀ r : ℕ, r ≤ N →
      ∑ k ∈ Finset.range (r + 1), ((N : ℝ) - 2 * (k : ℝ)) * (Nat.choose N k : ℝ) =
        (N : ℝ) * (Nat.choose (N - 1) r : ℝ) := by
  intro r
  induction r with
  | zero =>
      intro _
      simp
  | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      have hstep := binomial_telescoping_step N (r + 1) (by omega) hr
      simp only [Nat.add_sub_cancel] at hstep
      linarith

theorem parallel_two_channel_binomial_sharpness_proof :
    (∀ m : ℕ, 1 ≤ m →
      let N := 2 * m
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        ((2 * (k : ℝ)) - (N : ℝ)) * (Nat.choose N k : ℝ) =
          (N : ℝ) * ((Nat.choose (N - 1) (k - 1) : ℝ) - (Nat.choose (N - 1) k : ℝ))) ∧
      ((1 : ℝ) / (4 * (2 : ℝ) ^ N)) *
        ∑ k ∈ Finset.range (N + 1),
          (Nat.choose N k : ℝ) * (|(2 * (k : ℝ) - (N : ℝ))| / (N : ℝ)) =
        (Nat.choose N m : ℝ) / (4 * (2 : ℝ) ^ N)) ∧
    (∀ p1 s k12 k21 : ℝ,
      (1 : ℝ) / 4 ≤ p1 → p1 ≤ (1 : ℝ) / 2 →
      (s = (1 : ℝ) / 4 ∨ (s = (3 : ℝ) / 4 ∧ k12 = 1 ∧ k21 = 1)) →
      (s - (1 : ℝ) / 4) * (k12 * p1 - k21 * (1 - p1)) ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    dsimp only
    set N : ℕ := 2 * m
    have hN_ge1 : 1 ≤ N := by omega
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun k hk1 hkN => binomial_telescoping_step N k hk1 hkN, ?_⟩
    have hsum_abs :
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
          (N : ℝ) * (Nat.choose N m : ℝ) := by
      have hsplit :
          ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
          (∑ k ∈ Finset.range (m + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)|) +
          (∑ k ∈ Finset.Ico (m + 1) (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)|) := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ N + 1)]
      rw [hsplit]
      have hleft :
          ∑ k ∈ Finset.range (m + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
            (N : ℝ) * (Nat.choose (N - 1) m : ℝ) := by
        have hcongr :
            ∑ k ∈ Finset.range (m + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
              ∑ k ∈ Finset.range (m + 1), ((N : ℝ) - 2 * (k : ℝ)) * (Nat.choose N k : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hle : 2 * (k : ℝ) - (N : ℝ) ≤ 0 := by
            have : (2 * k : ℕ) ≤ N := by omega
            have h' : ((2 * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
            push_cast at h'
            linarith
          rw [abs_of_nonpos hle]
          ring
        rw [hcongr]
        exact sum_binomial_lower_half N hN_ge1 m (by omega)
      have hright :
          ∑ k ∈ Finset.Ico (m + 1) (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
            (N : ℝ) * (Nat.choose (N - 1) (m - 1) : ℝ) := by
        have hbij :
            ∑ k ∈ Finset.Ico (m + 1) (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
              ∑ j ∈ Finset.range m, ((N : ℝ) - 2 * (j : ℝ)) * (Nat.choose N j : ℝ) := by
          refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ heq
            rcases Finset.mem_Ico.mp hk₁ with ⟨_, h1⟩
            rcases Finset.mem_Ico.mp hk₂ with ⟨_, h2⟩
            omega
          · intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            refine ⟨N - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            have hsym : Nat.choose N k = Nat.choose N (N - k) :=
              (Nat.choose_symm (by omega : k ≤ N)).symm
            have hge : 0 ≤ 2 * (k : ℝ) - (N : ℝ) := by
              have : N ≤ 2 * k := by omega
              have h' : (N : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at h'
              linarith
            have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
            rw [hsym, abs_of_nonneg hge, hcast]
            ring
        rw [hbij]
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq]
        exact sum_binomial_lower_half N hN_ge1 (m - 1) (by omega)
      rw [hleft, hright, ← mul_add]
      congr 1
      have hpascal : Nat.choose (N - 1) (m - 1) + Nat.choose (N - 1) m = Nat.choose N m := by
        have h := Nat.choose_succ_succ (N - 1) (m - 1)
        simp only [Nat.succ_eq_add_one] at h
        have hN1 : N - 1 + 1 = N := by omega
        have hm1 : m - 1 + 1 = m := by omega
        rw [hN1, hm1] at h
        omega
      have hcast : (Nat.choose (N - 1) (m - 1) : ℝ) + (Nat.choose (N - 1) m : ℝ) =
          (Nat.choose N m : ℝ) := by exact_mod_cast hpascal
      linarith
    have hdiv :
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * (|2 * (k : ℝ) - (N : ℝ)| / (N : ℝ)) =
          (Nat.choose N m : ℝ) := by
      have h1 :
          ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * (|2 * (k : ℝ) - (N : ℝ)| / (N : ℝ)) =
          (∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)|) / (N : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hsum_abs]
      field_simp [hN_ne]
    rw [hdiv]
    ring
  · intro p1 s k12 k21 _ hp2 hcase
    rcases hcase with rfl | ⟨rfl, rfl, rfl⟩
    · norm_num
    · nlinarith

end

end DynamicCatalysis
