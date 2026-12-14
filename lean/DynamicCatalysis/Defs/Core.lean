/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Dynamic Catalysis and Converse No-Pumping

Pure Mathlib definitions shared across the converse no-pumping, complete-graph
palindromic synthesis, replica-LP hierarchy, and all-waveform dynamic catalysis
modules.
-/

@[expose] public section

namespace DynamicCatalysis

noncomputable section

/-! ### 1. Vectors, Norms, and Circulation Matrices -/

/-- Constant all-ones vector in `ℝ^n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Standard Euclidean inner product on `ℝ^k`. -/
def vecDot {k : ℕ} (u v : Fin k → ℝ) : ℝ := ∑ i, u i * v i

/-- Mass-zero hyperplane `{v ∈ ℝ^n | ∑ i, v i = 0}`. -/
def massZeroSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by
    change ∑ _ : Fin n, (0 : ℝ) = 0
    simp
  smul_mem' c {a} ha := by
    change ∑ i, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Entrywise `ℓ¹` norm of a vector in `ℝ^n`. -/
def vecL1 {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, |v i|

/-- Column `ℓ¹` sum of a square matrix. -/
def colL1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ := ∑ i, |A i j|

/-- Entrywise `ℓ¹` norm `|A|_e = ∑_{i,j} |A_{i,j}|`. -/
def matEntryL1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |A i j|

/-- Squared Frobenius norm of a square matrix. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

/-- Frobenius norm of a square matrix. -/
def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := Real.sqrt (frobNormSq A)

/-- Minimal-support (elementary) nonzero vector in a subspace `K ⊆ ℝ^E`. -/
def IsMinSupport {E : ℕ} (K : Submodule ℝ (Fin E → ℝ)) (z : Fin E → ℝ) : Prop :=
  z ∈ K ∧ z ≠ 0 ∧
    ∀ w ∈ K, (∀ e, w e ≠ 0 → z e ≠ 0) → w = 0 ∨ ∀ e, z e ≠ 0 → w e ≠ 0

/-- Antisymmetric outer product `(v ∧ w)_{ij} = v_i w_j - v_j w_i`. -/
def wedgeMat {n : ℕ} (v w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v i * w j - v j * w i

/-- Predicate for skew-symmetric divergence-free circulation matrices. -/
def IsCircMat {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, J j i = -J i j) ∧ (∀ i, ∑ j, J i j = 0)

/-- Subspace of skew-symmetric divergence-free circulation matrices on `n` vertices. -/
def circSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {J | IsCircMat J}
  add_mem' {A B} hA hB := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp [hA.1 i j, hB.1 i j, add_comm]
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, hA.2 i, hB.2 i, add_zero]
  zero_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
  smul_mem' c {A} hA := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp [hA.1 i j]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.2 i, mul_zero]

/-! ### 2. Complete-Graph Scalar Destination-Rate Families and Four-Hold Block -/

/-- Unnormalized log-linear destination rate vector `q_j(u) = exp(j u)`. -/
def logLinQ (n : ℕ) (u : ℝ) : Fin n → ℝ := fun j => Real.exp ((j : ℕ) * u)

/-- Normalized stationary vector `π(u) = q(u) / ∑ q_r(u)` of the log-linear family. -/
def logLinPi (n : ℕ) (u : ℝ) : Fin n → ℝ :=
  fun j => logLinQ n u j / (∑ r, logLinQ n u r)

/-- Unnormalized Gaussian-profile destination weight `exp(κ (2 (j+1) u - (j+1)^2))`. -/
def normDestWeight (n : ℕ) (κ u : ℝ) (j : Fin n) : ℝ :=
  Real.exp (κ * (2 * ((j : ℕ) + 1 : ℝ) * u - ((j : ℕ) + 1 : ℝ) ^ 2))

/-- Normalized stationary vector of the unit-rate destination family. -/
def normDestPi (n : ℕ) (κ u : ℝ) : Fin n → ℝ :=
  fun j => normDestWeight n κ u j / (∑ r, normDestWeight n κ u r)

/-- Column-stochastic destination matrix `Π_{j,i} = π_j(i + 1)`. -/
def normDestMat (n : ℕ) (κ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => normDestPi n κ ((i : ℕ) + 1 : ℝ) j

/-- Normalization factor `H_λ = 1 + λ + λ⁻¹` for the four-hold perturbation block. -/
def fourHoldHScale (lam : ℝ) : ℝ := 1 + lam + lam⁻¹

/-- Four-hold perturbation weights `(-1/H_λ, 1, -1, 1/H_λ)`. -/
def fourHoldH (lam : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => -(fourHoldHScale lam)⁻¹
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => (fourHoldHScale lam)⁻¹

/-- Baseline four-hold coefficient vector `(1/2, 0, 0, 0)`. -/
def fourHoldF : Fin 4 → ℝ
  | ⟨0, _⟩ => (1 : ℝ) / 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- Exact four-hold block gain constant `c(λ) = (1 - λ)^2 / (1 + λ + λ^2)`. -/
def fourHoldC (lam : ℝ) : ℝ := (1 - lam) ^ 2 / (1 + lam + lam ^ 2)

/-- Discrete state update over a four-hold block with contraction `lam`. -/
def fourHoldStates {n : ℕ} (lam : ℝ) (z0 : Fin n → ℝ) (w : Fin 4 → Fin n → ℝ) :
    Fin 5 → Fin n → ℝ
  | ⟨0, _⟩ => z0
  | ⟨k + 1, hk⟩ =>
    fun i => lam * fourHoldStates lam z0 w ⟨k, Nat.lt_of_succ_lt hk⟩ i +
      (1 - lam) * w ⟨k, Nat.lt_of_succ_lt_succ hk⟩ i

/-- Total integrated current over a four-hold block: `∑_{j=0}^3 (1 - λ) (z_j ∧ w_j)`. -/
def fourHoldCurrent {n : ℕ} (lam : ℝ) (z0 : Fin n → ℝ) (w : Fin 4 → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin 4, (1 - lam) • wedgeMat (fourHoldStates lam z0 w j.castSucc) (w j)

/-! ### 3. N-Replica Empirical-Histogram Grid and Bernstein Operator -/

/-- Normalized `N`-particle histogram grid on `n` states. -/
abbrev HistGrid (n N : ℕ) := {k : Fin n → Fin (N + 1) // ∑ i, (k i : ℕ) = N}

/-- Empirical frequency `x_i = k_i / N` of state `i` in histogram `k`. -/
def histFreq {n N : ℕ} (k : HistGrid n N) (i : Fin n) : ℝ :=
  (k.1 i : ℝ) / (N : ℝ)

lemma hist_other_lt {n N : ℕ} (k : HistGrid n N) {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) : (k.1 j : ℕ) + 1 < N + 1 := by
  have hsum : (k.1 i : ℕ) + (k.1 j : ℕ) ≤ ∑ r, (k.1 r : ℕ) := by
    have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun r => (k.1 r : ℕ)) hpair
    rw [Finset.sum_pair hij] at hle
    exact hle
  omega

/-- Move one particle from state `i` to state `j` (`i ≠ j`, `k_i > 0`). -/
def stepHist {n N : ℕ} (k : HistGrid n N) (i j : Fin n)
    (hij : i ≠ j) (hi : 0 < (k.1 i : ℕ)) : HistGrid n N :=
  let f : Fin n → Fin (N + 1) := fun r =>
    if r = i then ⟨(k.1 i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k.1 i).2⟩
    else if r = j then ⟨(k.1 j : ℕ) + 1, hist_other_lt k hij hi⟩
    else k.1 r
  ⟨f, by
    have hsplit : ∀ g : Fin n → ℕ,
        ∑ r, g r = g i + g j + ∑ r ∈ (Finset.univ.erase i).erase j, g r := by
      intro g
      have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
    rw [hsplit (fun r => (f r : ℕ))]
    have hrest :
        ∑ r ∈ (Finset.univ.erase i).erase j, (f r : ℕ) =
          ∑ r ∈ (Finset.univ.erase i).erase j, (k.1 r : ℕ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [f, hri, hrj]
    have hfi : (f i : ℕ) = (k.1 i : ℕ) - 1 := by simp [f]
    have hfj : (f j : ℕ) = (k.1 j : ℕ) + 1 := by simp [f, hij.symm]
    rw [hfi, hfj, hrest]
    have hk := k.2
    rw [hsplit (fun r => (k.1 r : ℕ))] at hk
    omega⟩

lemma del_coord_lt {n N : ℕ} (k : HistGrid n (N + 1)) {r s : Fin n}
    (hrs : s ≠ r) (hr : 0 < (k.1 r : ℕ)) : (k.1 s : ℕ) < N + 1 := by
  have hsum : (k.1 r : ℕ) + (k.1 s : ℕ) ≤ ∑ t, (k.1 t : ℕ) := by
    have hle := Finset.sum_le_sum_of_subset (f := fun t => (k.1 t : ℕ))
      (Finset.subset_univ ({r, s} : Finset (Fin n)))
    rw [Finset.sum_pair hrs.symm] at hle
    exact hle
  omega

/-- Delete one particle of type `r` (`k_r > 0`) from an `(N+1)`-particle histogram. -/
def delHist {n N : ℕ} (k : HistGrid n (N + 1)) (r : Fin n)
    (hr : 0 < (k.1 r : ℕ)) : HistGrid n N :=
  let f : Fin n → Fin (N + 1) := fun s =>
    if hs : s = r then ⟨(k.1 r : ℕ) - 1, by have := (k.1 r).2; omega⟩
    else ⟨(k.1 s : ℕ), del_coord_lt k hs hr⟩
  ⟨f, by
    have hr_mem : r ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ r
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hrest :
        ∑ s ∈ Finset.univ.erase r, (f s : ℕ) =
          ∑ s ∈ Finset.univ.erase r, (k.1 s : ℕ) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
      simp [f, hsr]
    have hfr : (f r : ℕ) = (k.1 r : ℕ) - 1 := by simp [f]
    rw [hfr, hrest]
    have hk := k.2
    rw [← Finset.add_sum_erase _ _ hr_mem] at hk
    omega⟩

/-- Shared-action `N`-replica Markov generator `L_u^(N) φ(k)` on `HistGrid n N`. -/
def replicaGen {n N : ℕ} (kRate : Fin n → Fin n → ℝ) (φ : HistGrid n N → ℝ)
    (k : HistGrid n N) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if h : i ≠ j ∧ 0 < (k.1 i : ℕ) then
      (k.1 i : ℝ) * kRate i j * (φ (stepHist k i j h.1 h.2) - φ k)
    else 0

/-- Uniform one-particle deletion kernel `P : (HistGrid n N → ℝ) → (HistGrid n (N+1) → ℝ)`. -/
def deletionKernel {n N : ℕ} (φ : HistGrid n N → ℝ) (k : HistGrid n (N + 1)) : ℝ :=
  ∑ r : Fin n,
    if hr : 0 < (k.1 r : ℕ) then
      ((k.1 r : ℝ) / (N + 1 : ℝ)) * φ (delHist k r hr)
    else 0

/-- Multinomial probability weight `(N! / ∏ k_i!) ∏ p_i^{k_i}` on `HistGrid n N`. -/
def multWeight {n : ℕ} (N : ℕ) (p : Fin n → ℝ) (k : HistGrid n N) : ℝ :=
  ((Nat.factorial N : ℝ) / (∏ i : Fin n, (Nat.factorial (k.1 i : ℕ) : ℝ))) *
    (∏ i : Fin n, (p i) ^ (k.1 i : ℕ))

/-- Degree-`N` homogeneous Bernstein polynomial `H(p) = ∑_k multWeight N p k * φ k`. -/
def bernsteinPoly {n : ℕ} (N : ℕ) (φ : HistGrid n N → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ k : HistGrid n N, multWeight N p k * φ k

/-- Generator column-action vector `(Q p)_j = ∑_{i ≠ j} k_{ij} p_i - (∑_{r ≠ j} k_{jr}) p_j`. -/
def genAction {n : ℕ} (kRate : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ i : Fin n, if i ≠ j then kRate i j * p i else 0) -
    (∑ r : Fin n, if j ≠ r then kRate j r else 0) * p j

/-- Feedback rate `r(D) = 3/2` if `D ≥ 0` else `1/2` on the reversible triangle. -/
def triFeedbackRate (d : ℝ) : ℝ := if 0 ≤ d then (3 : ℝ) / 2 else (1 : ℝ) / 2

/-- Symmetric three-state triangle rate matrix with edge-(0,1) rate `r`. -/
def triRateMat (r : ℝ) : Fin 3 → Fin 3 → ℝ
  | ⟨0, _⟩, ⟨1, _⟩ => r
  | ⟨1, _⟩, ⟨0, _⟩ => r
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

/-! ### 4. Dynamic Catalysis, Bellman Envelope, and Benchmarks -/

/-- Strong-stroke `A*`-conversion kernel `Q(t) = 1 - e^{-t}`. -/
def catQ (t : ℝ) : ℝ := 1 - Real.exp (-t)

/-- Strong-stroke gas-penalty kernel `c(t) = (b / (1 + b)) (1 - e^{-(1+b)t})`. -/
def catC (b t : ℝ) : ℝ := (b / (1 + b)) * (1 - Real.exp (-(1 + b) * t))

/-- Strong-stroke net-yield kernel `L(t) = ∫_0^t e^{-(1+b)s} Q(t - s) ds`. -/
def catL (b t : ℝ) : ℝ :=
  if b = 0 then 1 - (1 + t) * Real.exp (-t)
  else (1 - Real.exp (-(1 + b) * t)) / (1 + b) -
    (Real.exp (-t) - Real.exp (-(1 + b) * t)) / b

/-- Strong-stroke `B*`-accumulation kernel `P(t) = c(t) + L(t)`. -/
def catP (b t : ℝ) : ℝ := catC b t + catL b t

/-- Weak-stroke relaxation drift `D(y) = (1 + b) y - b`. -/
def catD (b y : ℝ) : ℝ := (1 + b) * y - b

/-- Derivative `h'(y)` of the ideal weak-stroke Bellman value function. -/
def catHPrime (b rho y : ℝ) : ℝ :=
  if catD b y ≤ rho then 0 else 1 - rho / catD b y

/-- Sharp fast-switching turnover ceiling `1 / (2 + bK + 2 √((1 + b) K))`. -/
def catFastCap (b K : ℝ) : ℝ :=
  1 / (2 + b * K + 2 * Real.sqrt ((1 + b) * K))

/-- Exact stationary turnover of the reversible three-state catalytic cycle. -/
def catStatFlux (a b d e f g : ℝ) : ℝ :=
  (a * f * e - b * d * g) /
    (d * e + d * g + f * e + a * (g + e + f) + b * (d + f + g))

/-- BEP/LSR rate law `d = K / q^2`. -/
def bepD (K q : ℝ) : ℝ := K / q ^ 2

/-- BEP/LSR rate law `e = q^{-4}`. -/
def bepE (q : ℝ) : ℝ := 1 / q ^ 4

/-- BEP/LSR rate law `f = q / R`. -/
def bepF (R q : ℝ) : ℝ := q / R

/-- BEP/LSR rate law `g = 1 / (K R q)`. -/
def bepG (K R q : ℝ) : ℝ := 1 / (K * R * q)

/-- One-line Lyapunov upper-bound functional `a f / (a + d + f)`. -/
def foleyCapU (a d f : ℝ) : ℝ := a * f / (a + d + f)

/-- Interior static-flux rational expression for the bimolecular CO-oxidation model. -/
def coStaticFlux (y : ℝ) : ℝ :=
  y * (1 - y) / (y + (1 : ℝ) / 5) - y ^ 2 / (2 * (y + (1 : ℝ) / 5) ^ 3)

end

end DynamicCatalysis
