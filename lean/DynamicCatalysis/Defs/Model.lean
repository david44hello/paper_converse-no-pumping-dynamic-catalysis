-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The model: driven chains, periodic words, replica chains and the catalytic cycle

The definitions that the numbered results of the paper need, in the order of its sections.
-/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set

noncomputable section

/-! ## Section 2: driven Markov chains and periodic words -/

/-- Column vectors indexed by the `n` states. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The norm `‖v‖₁ = ∑ |vᵢ|`. -/
def l1 {n : ℕ} (v : Vec n) : ℝ := ∑ i, |v i|

/-- Probability vectors: the simplex `Δ_{n-1}`. -/
def IsProb {n : ℕ} (p : Vec n) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Conservative generators in the column convention of the paper, `p' = A p`: the entry `A j i` is the
rate `kᵢⱼ` of the jump `i → j`, and every column sums to `0`. -/
structure IsGenerator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  rate_nonneg : ∀ i j, i ≠ j → 0 ≤ A j i
  column_sum : ∀ i, ∑ j, A j i = 0

/-- Irreducible: from every state a chain of jumps with positive rates leads to every other one. -/
def IsIrreducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A b a) i j

/-- The state `exp(t A) p` after a hold of duration `t`. -/
def flow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (p : Vec n) : Vec n :=
  NormedSpace.exp (t • A) *ᵥ p

/-- Finite words: a list of holds, each with a setting and a positive duration. The first entry of the
list is the first hold. -/
abbrev Word (U : Type*) := List (U × Ioi (0 : ℝ))

section Words

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The period: the sum of the durations. -/
def duration (w : Word U) : ℝ := (w.map fun a => (a.2 : ℝ)).sum

/-- The state at the end of a word that starts in `p`. -/
def finalState (Q : U → Matrix (Fin n) (Fin n) ℝ) : Word U → Vec n → Vec n
  | [], p => p
  | a :: w, p => finalState Q w (flow (Q a.1) a.2 p)

/-- The integral of the output `C_{u(t)} p(t)` over a word that starts in `p`, for complete `F`. -/
def totalOutput (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) : Word U → Vec n → F
  | [], _ => 0
  | a :: w, p => (∫ s in (0 : ℝ)..a.2, C a.1 (flow (Q a.1) s p)) +
      totalOutput Q C w (flow (Q a.1) a.2 p)

/-- The time-averaged outputs of all periodic trajectories of nonempty words of the class `allowed`. -/
def outputs (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (allowed : Word U → Prop) :
    Set F :=
  {y | ∃ (w : Word U) (p : Vec n), w ≠ [] ∧ allowed w ∧ IsProb p ∧ finalState Q w p = p ∧
    y = (duration w)⁻¹ • totalOutput Q C w p}

/-- The set `𝒜` of the time-averaged outputs of all finite periodic words, with free period. -/
def attainable (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) : Set F :=
  outputs Q C fun _ => True

/-- The closed attainable region `𝒦`, the closure of `𝒜`. -/
def region (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) : Set F :=
  closure (attainable Q C)

/-- The Poisson equation (2.1): `H Q₀ = C₀ - c₀ 1ᵀ` with `c₀ = C₀ π₀`, and `H π₀ = 0`. -/
def IsPoisson (A : Matrix (Fin n) (Fin n) ℝ) (C₀ : Vec n →ₗ[ℝ] F) (π₀ : Vec n) (H : Vec n →ₗ[ℝ] F) :
    Prop :=
  (∀ v, H (A *ᵥ v) = C₀ v - (∑ i, v i) • C₀ π₀) ∧ H π₀ = 0

/-- The reachable subspace `V`: the smallest subspace that contains `π₀` and is invariant under every
`Q_u`. -/
def reachable (Q : U → Matrix (Fin n) (Fin n) ℝ) (π₀ : Vec n) : Submodule ℝ (Vec n) :=
  sInf {V | π₀ ∈ V ∧ ∀ u, ∀ v ∈ V, Q u *ᵥ v ∈ V}

/-- The subspace `𝒲` of (2.2): the span of `R_u v = C_u v - (1ᵀ v) c₀ - H Q_u v` for all settings `u`
and all `v` in `V`. -/
def residualSpan (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (c₀ : F)
    (H : Vec n →ₗ[ℝ] F) (V : Submodule ℝ (Vec n)) : Submodule ℝ F :=
  Submodule.span ℝ {y | ∃ u, ∃ v ∈ V, y = C u v - (∑ i, v i) • c₀ - H (Q u *ᵥ v)}

end Words

/-! ### Edge currents and networks with detailed balance -/

/-- The net edge currents: the entry `(i, j)` is `pᵢ kᵢⱼ - pⱼ kⱼᵢ`, the net current from `i` to `j`. -/
def edgeCurrent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun p i j := p i * A j i - p j * A i j
  map_add' p q := by ext i j; simp only [Pi.add_apply]; ring
  map_smul' c p := by ext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The cycle space of the graph `G` (`ker B` in the paper): skew-symmetric edge functions that vanish
off the edges and are free of divergence at every vertex. -/
def circulations {n : ℕ} (G : SimpleGraph (Fin n)) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {J | (∀ i j, J j i = -J i j) ∧ (∀ i j, ¬ G.Adj i j → J i j = 0) ∧ ∀ i, ∑ j, J i j = 0}
  add_mem' {J K} hJ hK := by
    refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, hJ.1 i j, hK.1 i j]; ring
    · simp only [Pi.add_apply, hJ.2.1 i j h, hK.2.1 i j h, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hJ.2.2 i, hK.2.2 i, add_zero]
  zero_mem' := by
    refine ⟨fun i j => ?_, fun i j _ => rfl, fun i => Finset.sum_const_zero⟩
    simp only [Pi.zero_apply, neg_zero]
  smul_mem' c J hJ := by
    refine ⟨fun i j => ?_, fun i j h => ?_, fun i => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hJ.1 i j]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hJ.2.1 i j h, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, hJ.2.2 i, mul_zero]

/-- A generator with detailed balance on the graph `G`: rates in both directions of every edge are
positive, there are no other jumps, and the probability vector `π` balances every edge. -/
structure IsReversibleOn {n : ℕ} (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) (π : Vec n) :
    Prop where
  generator : IsGenerator A
  rate_pos : ∀ i j, G.Adj i j → 0 < A j i
  rate_zero : ∀ i j, i ≠ j → ¬ G.Adj i j → A j i = 0
  prob : IsProb π
  balance : ∀ i j, π i * A j i = π j * A i j

/-- A 2-connected subgraph: at least three vertices, connected, and still connected after the removal
of any one of its vertices. -/
def IsTwoConnected {n : ℕ} {G : SimpleGraph (Fin n)} (B : G.Subgraph) : Prop :=
  3 ≤ B.verts.ncard ∧ B.Connected ∧ ∀ v ∈ B.verts, (B.deleteVerts {v}).Connected

/-! ## Section 3: one scalar control on the complete graph -/

/-- The destination-rate generator with weights `q ≥ 0`: every jump into `j` has the rate `qⱼ`. -/
def destGen {n : ℕ} (q : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i => q j - if i = j then ∑ r, q r else 0

/-- The equilibrium `q / Z` with `Z = ∑ qᵣ`, for positive weights. -/
def equilibrium {n : ℕ} (q : Vec n) : Vec n := fun j => q j / ∑ r, q r

/-- The log-linear family (3.1). State `j` of the paper is `j - 1` here, so `qⱼ(u) = exp(j u)` with
`j = 0, …, n - 1`. -/
def logLinear (n : ℕ) (u : ℝ) : Vec n := fun j => Real.exp ((j : ℝ) * u)

/-- The normalized family (3.4) with `κ = ln(16 n)`: `exp(κ (2 j u - j²))` over its sum, `j = 1, …, n`
in the counting of the paper. -/
def gaussian (n : ℕ) (u : ℝ) : Vec n := fun j =>
  Real.exp (Real.log (16 * n) * (2 * ((j : ℝ) + 1) * u - ((j : ℝ) + 1) ^ 2)) /
    ∑ r : Fin n, Real.exp (Real.log (16 * n) * (2 * ((r : ℝ) + 1) * u - ((r : ℝ) + 1) ^ 2))

/-- `(v ∧ w)ᵢⱼ = vᵢ wⱼ - vⱼ wᵢ`. -/
def wedge {n : ℕ} (v w : Vec n) : Fin n → Fin n → ℝ := fun i j => v i * w j - v j * w i

/-- The mean edge currents of the periodic words over the settings `u ∈ U` with destination weights
`q u`, for the words of the class `allowed`. -/
def currents {n : ℕ} {U : Type*} (q : U → Vec n) (allowed : Word U → Prop) :
    Set (Fin n → Fin n → ℝ) :=
  outputs (fun u => destGen (q u)) (fun u => edgeCurrent (destGen (q u))) allowed

/-- The Frobenius norm. -/
def frobenius {n : ℕ} (J : Fin n → Fin n → ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, J i j ^ 2)

/-- The entrywise norm `|J|ₑ = ∑ |Jᵢⱼ|`. -/
def entryNorm {n : ℕ} (J : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, |J i j|

/-- `c = (1 - λ)² / (1 + λ + λ²)` with `λ = exp(-T / (16 n))`, as in Theorem 3.2, for `n ≥ 1` and `T > 0`. -/
def blockGain (n : ℕ) (T : ℝ) : ℝ :=
  (1 - Real.exp (-(T / (16 * n)))) ^ 2 /
    (1 + Real.exp (-(T / (16 * n))) + Real.exp (-(T / (16 * n))) ^ 2)

/-- The radius `rₙ(T)` for a family `q` of levels: the supremum of all `ρ ≥ 0` such that every
circulation `J` of the complete graph with `‖J‖_F < ρ` is the mean current of a word of period `T`. For
`n ≥ 3`, `T > 0` and bounded weights these `ρ` are bounded, so it is a real supremum. -/
def synthesisRadius {n : ℕ} {U : Type*} (q : U → Vec n) (T : ℝ) : ℝ :=
  sSup {ρ | 0 ≤ ρ ∧ ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ρ →
    J ∈ currents q fun w => duration w = T}

/-- The `n` integer levels `u = 1, …, n` of the normalized family. -/
def integerLevels (n : ℕ) : Fin n → Vec n := fun k => gaussian n ((k : ℝ) + 1)

/-- A periodic solution of `p' = A(t) p` on `[0, T]` for a time-dependent generator, in integral form,
with values in the simplex. The name is right for bounded measurable generators, as in the theorems. -/
structure IsPeriodicSolution {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (p : ℝ → Vec n) :
    Prop where
  prob : ∀ t ∈ Icc 0 T, IsProb (p t)
  continuous : ContinuousOn p (Icc 0 T)
  equation : ∀ t ∈ Icc 0 T, p t = p 0 + ∫ s in (0 : ℝ)..t, A s *ᵥ p s
  periodic : p T = p 0

/-! ## Section 4: the replica hierarchy -/

/-- The histograms of `N` particles on `n` states, as counts. The point `x` of the grid `X_N` is
`k / N`. -/
def grid (n N : ℕ) : Finset (Fin n → ℕ) := Finset.piAntidiag Finset.univ N

/-- The normalized histogram `x = k / N`, for `N ≥ 1`. -/
def frequency {n : ℕ} (N : ℕ) (k : Fin n → ℕ) : Vec n := fun i => (k i : ℝ) / N

/-- The replica generator (4.1) on functions of the counts: a jump `i → j` of one of the `kᵢ` particles
in state `i`, each with the rate `kᵢⱼ(u)`. Terms with `kᵢ = 0` are zero. -/
def replicaGen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : (Fin n → ℕ) → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    (k i : ℝ) * A j i * (φ (k - Pi.single i 1 + Pi.single j 1) - φ k)

section Replica

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace U]

/-- The outer region `𝒦_N`: all `∫ C_u x dμ(x, u)` for probability measures `μ` on `X_N × U` that
satisfy the balance equations (4.2) for every `φ`. For compact or finite `U` and continuous rates and
outputs, the only case in which it is used, all these integrals exist. -/
def outerRegion (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F) (N : ℕ) : Set F :=
  {y | ∃ μ : Measure ((Fin n → ℕ) × U), IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z.1 ∈ grid n N) ∧
    (∀ φ : (Fin n → ℕ) → ℝ, ∫ z, replicaGen (Q z.2) φ z.1 ∂μ = 0) ∧
    y = ∫ z, C z.2 (frequency N z.1) ∂μ}

end Replica

/-- The multinomial weight `N! / ∏ kᵢ! ∏ pᵢ^kᵢ`, a Bernstein basis polynomial. -/
def bernsteinWeight {n : ℕ} (p : Vec n) (k : Fin n → ℕ) : ℝ :=
  (Nat.multinomial Finset.univ k : ℝ) * ∏ i, p i ^ k i

/-- A homogeneous polynomial of degree `N` in `p`. For `p` in the simplex it is `H(p) = 𝔼 φ(X)` with
`X ∼ Mult(N, p)`. -/
def bernstein {n : ℕ} (N : ℕ) (φ : (Fin n → ℕ) → ℝ) (p : Vec n) : ℝ :=
  ∑ k ∈ grid n N, bernsteinWeight p k * φ k

/-- The triangle of Theorem 4.3 (1): rate `r` on the edge `1 – 2`, rate `1` on the other two edges. -/
def triangleGen (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(r + 1), r, 1; r, -(r + 1), 1; 1, 1, -2]

/-- The two settings `r = 1/2` and `r = 3/2`. -/
def triangleRate : Fin 2 → ℝ := ![1 / 2, 3 / 2]

/-- The network of Theorem 4.3 (2): total rates `k₁₂` and `k₂₁` of the three settings, summed over the
two channels. -/
def channelGen : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![-1, 1; 1, -1], !![-1, 1; 1, -1], !![-(3 / 2), 1 / 2; 3 / 2, -(1 / 2)]]

/-- The fraction of the rates that belongs to the measured channel. -/
def channelFraction : Fin 3 → ℝ := ![1 / 4, 3 / 4, 1 / 4]

/-- The net current from `i` to `j`, times a factor `s`, as a scalar output. -/
def scalarCurrent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (i j : Fin n) : Vec n →ₗ[ℝ] ℝ :=
  s • (LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ edgeCurrent A)

/-! ## Section 5: the catalytic cycle -/

/-- The four controlled rates `(d, e, f, g)` of the cycle at one instant. -/
abbrev Rates := Fin 4 → ℝ

/-- Desorption of `A*`. -/
def Rates.d (r : Rates) : ℝ := r 0
/-- Desorption of `B*`. -/
def Rates.e (r : Rates) : ℝ := r 1
/-- The step `A* → B*`. -/
def Rates.f (r : Rates) : ℝ := r 2
/-- The step `B* → A*`. -/
def Rates.g (r : Rates) : ℝ := r 3

/-- The structural constraint: nonnegative rates with `f, e ≤ 1` and `d ≥ K e`. -/
def allowedRates (K : ℝ) : Set Rates :=
  {r | 0 ≤ r.d ∧ 0 ≤ r.e ∧ r.e ≤ 1 ∧ 0 ≤ r.f ∧ r.f ≤ 1 ∧ 0 ≤ r.g ∧ K * r.e ≤ r.d}

/-- The velocity `x' = a v - (d + f) x + g y`, `v = 1 - x - y`. Section 5 has `a = 1`. -/
def velocityX (a : ℝ) (r : Rates) (x y : ℝ) : ℝ := a * (1 - x - y) - (r.d + r.f) * x + r.g * y

/-- The velocity `y' = b v + f x - (e + g) y`. -/
def velocityY (b : ℝ) (r : Rates) (x y : ℝ) : ℝ := b * (1 - x - y) + r.f * x - (r.e + r.g) * y

/-- The net output `e y - b v` of the product. -/
def turnover (b : ℝ) (r : Rates) (x y : ℝ) : ℝ := r.e * y - b * (1 - x - y)

/-- Coverages in the simplex: `x, y ≥ 0` and `x + y ≤ 1`. -/
def IsCoverage (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1

/-- A stationary state for constant rates. -/
def IsStationary (a b : ℝ) (r : Rates) (x y : ℝ) : Prop :=
  IsCoverage x y ∧ velocityX a r x y = 0 ∧ velocityY b r x y = 0

/-- The stationary turnovers of all rate vectors of a set. -/
def stationaryTurnovers (a b : ℝ) (S : Set Rates) : Set ℝ :=
  {J | ∃ r ∈ S, ∃ x y, IsStationary a b r x y ∧ J = turnover b r x y}

/-- Bounded measurable rates. -/
def IsProtocol (r : ℝ → Rates) : Prop := Measurable r ∧ ∃ B, ∀ t i, |r t i| ≤ B

/-- A solution of (5.1) on `[0, T]` in the sense of Carathéodory, with coverages in the simplex. The name is
right for bounded measurable rates, as in the theorems. -/
structure IsSolution (a b : ℝ) (r : ℝ → Rates) (T : ℝ) (x y : ℝ → ℝ) : Prop where
  coverage : ∀ t ∈ Icc 0 T, IsCoverage (x t) (y t)
  continuous_x : ContinuousOn x (Icc 0 T)
  continuous_y : ContinuousOn y (Icc 0 T)
  equation_x : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, velocityX a (r s) (x s) (y s)
  equation_y : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, velocityY b (r s) (x s) (y s)

/-- A solution of period `T`. -/
def IsPeriodic (a b : ℝ) (r : ℝ → Rates) (T : ℝ) (x y : ℝ → ℝ) : Prop :=
  IsSolution a b r T x y ∧ x T = x 0 ∧ y T = y 0

/-- The time average of the turnover over `[0, T]`, for `T > 0` and bounded measurable rates. -/
def meanTurnover (b : ℝ) (r : ℝ → Rates) (T : ℝ) (x y : ℝ → ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, turnover b (r t) (x t) (y t)

/-- The fast-switching cap (5.3): `1 / (2 + b K + 2 √((1 + b) K))`. -/
def fastCap (b K : ℝ) : ℝ := 1 / (2 + b * K + 2 * Real.sqrt ((1 + b) * K))

/-- `Q(t) = 1 - e^{-t}`. -/
def strokeQ (t : ℝ) : ℝ := 1 - Real.exp (-t)

/-- `c(t) = (b / (1 + b)) (1 - e^{-(1 + b) t})`. -/
def strokeC (b t : ℝ) : ℝ := b / (1 + b) * (1 - Real.exp (-((1 + b) * t)))

/-- `L(t) = ∫₀ᵗ e^{-(1 + b) s} Q(t - s) ds`. -/
def strokeL (b t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, Real.exp (-((1 + b) * s)) * strokeQ (t - s)

/-- `P(t) = c(t) + L(t)`. -/
def strokeP (b t : ℝ) : ℝ := strokeC b t + strokeL b t

/-- The function of `(t, s)` that is maximized in (5.2), for `b ≥ 0` and `t, s > 0`. -/
def cycleRate (b t s : ℝ) : ℝ :=
  strokeL b t * (1 - Real.exp (-((1 + b) * s))) /
    ((1 + b) * (1 - (1 - strokeP b t) * Real.exp (-((1 + b) * s))) * (t + s))

/-- `ρ(b)`, the supremum of `cycleRate b t s` over `t, s > 0`. For `b ≥ 0` it is attained (`rho_attained`). -/
def rho (b : ℝ) : ℝ := sSup {J | ∃ t s, 0 < t ∧ 0 < s ∧ J = cycleRate b t s}

/-- The bound (5.4) for `b ≥ 0` and `K > 0`, with `1/b = ∞` at `b = 0`:
`ρ + (1 + b + max(1, b) (1 + min(2/ρ, 1/b))) / K`. -/
def bellmanCap (b K : ℝ) : ℝ :=
  rho b + (1 + b + max 1 b * (1 + if b = 0 then 2 / rho b else min (2 / rho b) (1 / b))) / K

/-- The rates (5.12) for the control `q ∈ [1, R]`: `d = K/q²`, `e = q⁻⁴`, `f = q/R`, `g = 1/(K R q)`. -/
def bepRates (K R q : ℝ) : Rates := ![K / q ^ 2, (q ^ 4)⁻¹, q / R, 1 / (K * R * q)]

/-- The mixture of Theorem 5.2 (2) for `K ≥ 1 + b`: `q = 1` with the weight `√((1 + b)/K)`, else `q = K`. -/
def bepMixture (b K : ℝ) : Rates :=
  Real.sqrt ((1 + b) / K) • bepRates K K 1 + (1 - Real.sqrt ((1 + b) / K)) • bepRates K K K

/-- The two-stroke square wave of Theorem 5.2 with `R = K`: `q = K` before the time `t`, then
`q = 1`. -/
def twoStroke (K t : ℝ) : ℝ → Rates := fun τ => bepRates K K (if τ < t then K else 1)

/-! ## Section 6: the kinetics of Foley and Razdan -/

/-- `R_gas T` in `J/mol` at `373.15 K`. -/
def thermalEnergy : ℝ := 8.314459848 * 373.15

/-- The rates (6.1) at the binding energy `E` (in eV), with `h = (E - 1.4) F`, `F = 96485` and
`β = 102000`. -/
def foleyRates (α E : ℝ) : Rates :=
  ![10 ^ 13 * Real.exp (-((2 * E - 1.4) * 96485) / thermalEnergy),
    10 ^ 13 * Real.exp (-(E * 96485) / thermalEnergy),
    10 ^ 13 * Real.exp (-(102000 + α * ((E - 1.4) * 96485)) / thermalEnergy),
    10 ^ 13 * Real.exp (-(102000 + (α - 1) * ((E - 1.4) * 96485)) / thermalEnergy)]

/-- The same rates with `d` clipped at `10²⁵`. -/
def clippedRates (α E : ℝ) : Rates :=
  ![min (foleyRates α E).d (10 ^ 25), (foleyRates α E).e, (foleyRates α E).f, (foleyRates α E).g]

/-- The stationary flux for positive rates and `a, b ≥ 0`,
`(a f e - b d g) / (d e + d g + f e + a (g + e + f) + b (d + f + g))`. -/
def staticFlux (a b : ℝ) (r : Rates) : ℝ :=
  (a * r.f * r.e - b * r.d * r.g) /
    (r.d * r.e + r.d * r.g + r.f * r.e + a * (r.g + r.e + r.f) + b * (r.d + r.f + r.g))

/-- The function `a f / (a + d + f)` whose maximum is `U`. -/
def capFunction (a : ℝ) (r : Rates) : ℝ := a * r.f / (a + r.d + r.f)

/-- The cycle of Section 5 with `a = 1` as a matrix, a generator for nonnegative `b` and rates. The states
`0, 1, 2` are vacant, `A*` and `B*`. -/
def cycleGen (b : ℝ) (r : Rates) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 + b), r.d, r.e; 1, -(r.d + r.f), r.g; b, r.f, -(r.e + r.g)]

/-- The free energies `G = (0, ln d, ln e)` of the three states, in units of `k_B T`, for `d, e > 0`. -/
def freeEnergy (r : Rates) : Vec 3 := ![0, Real.log r.d, Real.log r.e]

/-- The pair `(J, W)` of linear outputs of Section 6.2: `J = e y - b v` and `W = -G · Q p`. -/
def workOutput (b : ℝ) (r : Rates) : Vec 3 →ₗ[ℝ] ℝ × ℝ where
  toFun p := (r.e * p 2 - b * p 0, -(freeEnergy r ⬝ᵥ (cycleGen b r *ᵥ p)))
  map_add' p q := by
    ext <;> simp only [Pi.add_apply, mulVec_add, dotProduct_add, Prod.mk_add_mk] <;> ring
  map_smul' c p := by
    ext <;> simp only [Pi.smul_apply, mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
      Prod.smul_mk] <;> ring

/-- The jump sum `∑ p · ΔG` of a word: at the start of every hold the energies change at the state `p` from
those of the hold before to the new ones. The setting `u` before the first hold is an argument. -/
def jumpSum {n : ℕ} {U : Type*} (Q : U → Matrix (Fin n) (Fin n) ℝ) (G : U → Vec n) :
    U → Word U → Vec n → ℝ
  | _, [], _ => 0
  | u, a :: w, p => p ⬝ᵥ (G a.1 - G u) + jumpSum Q G a.1 w (flow (Q a.1) a.2 p)

end

end NoPumping
