/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# The converse no-pumping theorem, replica programs and all-waveform limits for dynamic catalysis

The theorems speak about finite-state Markov chains whose generators are switched along finite periodic
words, about solutions with measurable controls for the catalytic cycle, and about measures on the
histograms of `N` replicas. All of these are the objects of the paper. No result of others is a hypothesis.

Definitions: `DynamicCatalysis/Defs/Model.lean`, word for word. Theorems: `DynamicCatalysis/Paper/Theorems.lean` with open
proofs. `RegistrySolution.lean` imports the library, which proves them under the same names.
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

open Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## Section 2: the converse of the no-pumping theorem -/
/-- **Setup of Section 2.** For irreducible generators on `n ≥ 1` states every nonempty word has
exactly one periodic probability state, and all its entries are positive. -/
theorem periodic_state (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (w : Word U) (hw : w ≠ []) :
    (∃! p, IsProb p ∧ finalState Q w p = p) ∧
      ∀ p, IsProb p → finalState Q w p = p → ∀ i, 0 < p i := by
  sorry

/-- **Setup of Section 2.** An irreducible generator on `n ≥ 1` states has exactly one stationary
probability vector, it is positive, and for every linear output with values in a
finite-dimensional space the Poisson equation (2.1) has exactly one solution `H`. -/
theorem reference_state (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsGenerator A)
    (hirr : IsIrreducible A) (C₀ : Vec n →ₗ[ℝ] F) :
    ∃ π₀, IsProb π₀ ∧ A *ᵥ π₀ = 0 ∧ (∀ i, 0 < π₀ i) ∧ (∀ p, IsProb p → A *ᵥ p = 0 → p = π₀) ∧
      ∃! H : Vec n →ₗ[ℝ] F, IsPoisson A C₀ π₀ H := by
  sorry

/-- **Theorem 2.1.** Any family of irreducible generators, indexed by any set, with any linear outputs in
a finite-dimensional space, and a reference setting `o` with its stationary state `π₀` and its Poisson
solution `H`. The affine hull of the periodic mean outputs is `c₀ + 𝒲` with `c₀ = C₀ π₀`. The same holds
for the words of any one period `T > 0`, and for the words of free period with at most `r + 1` holds,
where `r = dim V ≤ n`. -/
theorem theorem_2_1 (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (o : U) (π₀ : Vec n)
    (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) (H : Vec n →ₗ[ℝ] F) (hH : IsPoisson (Q o) (C o) π₀ H) :
    let V := reachable Q π₀
    let hull : Set F := {y | y - C o π₀ ∈ residualSpan Q C (C o π₀) H V}
    (affineSpan ℝ (attainable Q C) : Set F) = hull ∧
      (∀ T, 0 < T → (affineSpan ℝ (outputs Q C fun w => duration w = T) : Set F) = hull) ∧
      (affineSpan ℝ (outputs Q C fun w => w.length ≤ Module.finrank ℝ V + 1) : Set F) = hull ∧
      Module.finrank ℝ V ≤ n := by
  sorry

/-- **Theorem 2.1, last sentence.** A scalar linear output averages to the constant `c` over every
periodic word if and only if there is one potential `h` with `C_u v = c 1ᵀ v + hᵀ Q_u v` for all settings
`u` and all `v` in `V`. The hypotheses are those of `theorem_2_1`. -/
theorem theorem_2_1_scalar (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (o : U) (π₀ : Vec n)
    (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) (c : ℝ) :
    (∀ y ∈ attainable Q C, y = c) ↔
      ∃ h : Vec n, ∀ u, ∀ v ∈ reachable Q π₀, C u v = c * ∑ i, v i + h ⬝ᵥ (Q u *ᵥ v) := by
  sorry

/-- **Theorem 2.2, equation (2.4).** Generators with detailed balance on one connected finite simple
graph `G`, with positive rates in both directions of every edge, and the net edge currents as output.
Let `H` solve the Poisson equation (2.1) at the reference setting. Then `c₀ = 0`, and `𝒲` is the
intersection of the cycle space with the sum of the spaces `C_u V`. -/
theorem theorem_2_2 (G : SimpleGraph (Fin n)) (hG : G.Connected) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (π : U → Vec n) (hQ : ∀ u, IsReversibleOn G (Q u) (π u)) (o : U)
    (H : Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ))
    (hH : IsPoisson (Q o) (edgeCurrent (Q o)) (π o) H) :
    edgeCurrent (Q o) (π o) = 0 ∧
      residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) =
        circulations G ⊓ ⨆ u, (reachable Q (π o)).map (edgeCurrent (Q u)) := by
  sorry

/-- **Theorem 2.2, the graph criterion.** In the situation of `theorem_2_2` let `V` be all of `ℝⁿ`. Then
`𝒲 = 0` if and only if for every setting `u` the ratio of the edge conductances
`g_u(i, j) = π_u(i) kᵢⱼ(u)` to those of the reference setting is constant around every simple cycle of
`G`, and equivalently on every 2-connected block of `G`, that is, on every maximal 2-connected
subgraph. -/
theorem theorem_2_2_cycles (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (Q : U → Matrix (Fin n) (Fin n) ℝ) (π : U → Vec n) (hQ : ∀ u, IsReversibleOn G (Q u) (π u)) (o : U)
    (H : Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ)) (hH : IsPoisson (Q o) (edgeCurrent (Q o)) (π o) H)
    (hV : reachable Q (π o) = ⊤) :
    (residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) = ⊥ ↔
      ∀ (u : U) (v : Fin n) (z : G.Walk v v), z.IsCycle →
        ∃ r : ℝ, ∀ i j, s(i, j) ∈ z.edges → π u i * Q u j i = r * (π o i * Q o j i)) ∧
    (residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) = ⊥ ↔
      ∀ (u : U) (B : G.Subgraph), Maximal IsTwoConnected B →
        ∃ r : ℝ, ∀ i j, B.Adj i j → π u i * Q u j i = r * (π o i * Q o j i)) := by
  sorry

/-- **Theorem 2.3.** Irreducible generators and linear outputs in a finite-dimensional space with a common
bound `‖C_u v‖ ≤ M ‖v‖₁`, at least one setting. The region `𝒦` is compact and convex, and every point of its
relative interior is the mean output of one finite periodic word, at every sufficiently large
period. -/
theorem theorem_2_3 (hn : 1 ≤ n) [Nonempty U] (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (M : ℝ)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) :
    IsCompact (region Q C) ∧ Convex ℝ (region Q C) ∧ (region Q C).Nonempty ∧
      ∀ a ∈ intrinsicInterior ℝ (region Q C), ∃ T₀, 0 < T₀ ∧
        ∀ T, T₀ ≤ T → a ∈ outputs Q C fun w => duration w = T := by
  sorry

/-! ## Section 3: one scalar control on the complete graph -/
/-- **Theorem 3.1 (1), static settings and fast mixtures,** for both scalar families, the log-linear one
(3.1) and the normalized one (3.4). Every generator in the closed convex hull of the settings has only
stationary states without current. -/
theorem theorem_3_1_fast (hn : 1 ≤ n) (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ closure (convexHull ℝ (range fun u => destGen (q u)))) (p : Vec n) (hp : IsProb p)
    (hstat : A *ᵥ p = 0) : edgeCurrent A p = 0 := by
  sorry

/-- **Theorem 3.1 (1), two levels,** for both scalar families. A measurable control `u(t)` with only two
values, any period `T > 0` and any periodic solution: every edge current averages to zero. -/
theorem theorem_3_1_two_levels (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n) (u₁ u₂ : ℝ)
    (u : ℝ → ℝ) (hu : Measurable u) (hval : ∀ t, u t = u₁ ∨ u t = u₂) (T : ℝ) (hT : 0 < T)
    (p : ℝ → Vec n) (hp : IsPeriodicSolution (fun t => destGen (q (u t))) T p) (i j : Fin n) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, edgeCurrent (destGen (q (u t))) (p t) i j = 0 := by
  sorry

/-- **Theorem 3.1 (2), the area law (3.3),** for both scalar families. A word of three holds at the levels
`u₁, u₂, u₃` with equilibria `A, B, C`, durations `t₁, t₂, t₃ > 0` and contraction factors
`a = exp(-Z_A t₁)`, `b = exp(-Z_B t₂)`, `c = exp(-Z_C t₃)`. The current of its periodic trajectory over
one period is `(1 - a)(1 - b)(1 - c) / (1 - a b c) (A - C) ∧ (B - C)`. The reversed order of the holds
gives the negative of it. -/
theorem theorem_3_1_area_law (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (u₁ u₂ u₃ : ℝ) (t₁ t₂ t₃ : Ioi (0 : ℝ)) (p p' : Vec n) (hp : IsProb p) (hp' : IsProb p')
    (hper : finalState (fun u => destGen (q u)) [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = p)
    (hper' : finalState (fun u => destGen (q u)) [(u₃, t₃), (u₂, t₂), (u₁, t₁)] p' = p') :
    let a := Real.exp (-((∑ r, q u₁ r) * t₁))
    let b := Real.exp (-((∑ r, q u₂ r) * t₂))
    let c := Real.exp (-((∑ r, q u₃ r) * t₃))
    let J := ((1 - a) * (1 - b) * (1 - c) / (1 - a * b * c)) •
      wedge (equilibrium (q u₁) - equilibrium (q u₃)) (equilibrium (q u₂) - equilibrium (q u₃))
    totalOutput (fun u => destGen (q u)) (fun u => edgeCurrent (destGen (q u)))
        [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = J ∧
      totalOutput (fun u => destGen (q u)) (fun u => edgeCurrent (destGen (q u)))
        [(u₃, t₃), (u₂, t₂), (u₁, t₁)] p' = -J := by
  sorry

/-- **Theorem 3.1 (3),** for both scalar families, `n ≥ 3` and any `n` distinct real levels. The mean
currents of the words of three holds at these levels span the cycle space of the complete graph, of
dimension `(n - 1)(n - 2)/2`, and with every current its negative occurs. Every sufficiently small
circulation is the mean current of a finite periodic word that uses only these levels. -/
theorem theorem_3_1_span (hn : 3 ≤ n) (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (level : Fin n → ℝ) (hlevel : Function.Injective level) :
    Submodule.span ℝ (currents (fun k => q (level k)) fun w => w.length = 3) =
        circulations (⊤ : SimpleGraph (Fin n)) ∧
      Module.finrank ℝ (circulations (⊤ : SimpleGraph (Fin n))) = (n - 1).choose 2 ∧
      (∀ J ∈ currents (fun k => q (level k)) fun w => w.length = 3,
        -J ∈ currents (fun k => q (level k)) fun w => w.length = 3) ∧
      ∃ ε, 0 < ε ∧ ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ε →
        J ∈ currents (fun k => q (level k)) fun _ => True := by
  sorry

/-- **Theorem 3.2, the synthesis,** for any `n ≥ 3` normalized destination columns `Πᵢ`
(probability vectors) with `‖Π - I‖₁ ≤ 1/8`, and any period `T > 0`. Every circulation `J` with
`|J|ₑ < 49 c n / (128 T)`, and so every one with `‖J‖_F < 49 c / (128 T)`, is the mean current of a word
of period `T` with at most `16 n (2 n - 1)` holds at these `n` settings. -/
theorem theorem_3_2_construction (hn : 3 ≤ n) (col : Fin n → Vec n) (hcol : ∀ i, IsProb (col i))
    (hnear : ∀ i, ∑ j, |col i j - if i = j then 1 else 0| ≤ 1 / 8) (T : ℝ) (hT : 0 < T)
    (J : Fin n → Fin n → ℝ) (hJ : J ∈ circulations (⊤ : SimpleGraph (Fin n)))
    (hsmall : entryNorm J < 49 * blockGain n T * n / (128 * T) ∨
      frobenius J < 49 * blockGain n T / (128 * T)) :
    J ∈ currents col fun w => duration w = T ∧ w.length ≤ 16 * n * (2 * n - 1) := by
  sorry

/-- **Theorem 3.2 (1), equation (3.5),** for `n ≥ 3` and every `T > 0`. The `n` integer levels of the
normalized family satisfy the condition of `theorem_3_2_construction`, every circulation below the radius
`rₙ(T)` is realized at the period `T`, and `49 c / (128 T) ≤ rₙ(T) ≤ √6 / (3 ⌊n/3⌋)`. The upper bound
also holds if all real levels are allowed. -/
theorem theorem_3_2_radius (hn : 3 ≤ n) (T : ℝ) (hT : 0 < T) :
    (∀ i, IsProb (integerLevels n i) ∧
      ∑ j, |integerLevels n i j - if i = j then 1 else 0| ≤ 1 / 8) ∧
    (∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < synthesisRadius (integerLevels n) T →
      J ∈ currents (integerLevels n) fun w => duration w = T) ∧
    49 * blockGain n T / (128 * T) ≤ synthesisRadius (integerLevels n) T ∧
    synthesisRadius (integerLevels n) T ≤ synthesisRadius (gaussian n) T ∧
    synthesisRadius (gaussian n) T ≤ Real.sqrt 6 / (3 * (n / 3 : ℕ)) := by
  sorry

/-- **Theorem 3.2 (1), the order `1/n`.** For every `β ≥ 1` there are constants `c₁, c₂, m > 0` that do not
depend on `n` or `T`: for all `n ≥ 3` and `T ≥ n` we have `c₁/n ≤ rₙ(T) ≤ c₂/n`, every circulation with
`‖J‖_F < c₁/n` is realized with at most `m n T` holds, and for `T ≤ β n` with at most `16 n (2 n - 1)`.
(The period `T = 2 π (n - 2)` of the paper has `n ≤ T ≤ 2 π n` for `n ≥ 3`.) The supremum of `rₙ(T)` over
all `T > 0` obeys the same bounds. -/
theorem theorem_3_2_order (β : ℝ) (hβ : 1 ≤ β) :
    ∃ c₁ c₂ m : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < m ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ T : ℝ, n ≤ T → c₁ / n ≤ synthesisRadius (integerLevels n) T ∧
        synthesisRadius (integerLevels n) T ≤ c₂ / n ∧
        ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < c₁ / n →
          J ∈ currents (integerLevels n) fun w => duration w = T ∧ (w.length : ℝ) ≤ m * n * T ∧
            (T ≤ β * n → w.length ≤ 16 * n * (2 * n - 1))) ∧
      c₁ / n ≤ sSup {r | ∃ T, 0 < T ∧ r = synthesisRadius (integerLevels n) T} ∧
      sSup {r | ∃ T, 0 < T ∧ r = synthesisRadius (integerLevels n) T} ≤ c₂ / n := by
  sorry

/-- **Theorem 3.2 (2), the number of holds.** Let `n ≥ 3`, `T > 0`, `ε > 0`, let `J₀` be any circulation,
and let every circulation `J` with `‖J - J₀‖_F < ε` be the mean current of a word of period `T` with at
most `m` holds. If the levels are the `n` integer levels, then `m ≥ D + 1` with `D = (n - 1)(n - 2)/2`. If
all real levels are allowed, then `m ≥ ⌈(D + 1)/2⌉`. -/
theorem theorem_3_2_holds (hn : 3 ≤ n) (T : ℝ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε)
    (J₀ : Fin n → Fin n → ℝ) (hJ₀ : J₀ ∈ circulations (⊤ : SimpleGraph (Fin n))) (m : ℕ) :
    ((∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius (J - J₀) < ε →
        J ∈ currents (integerLevels n) fun w => duration w = T ∧ w.length ≤ m) →
      (n - 1).choose 2 + 1 ≤ m) ∧
    ((∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius (J - J₀) < ε →
        J ∈ currents (gaussian n) fun w => duration w = T ∧ w.length ≤ m) →
      ⌈(((n - 1).choose 2 + 1 : ℕ) : ℝ) / 2⌉₊ ≤ m) := by
  sorry

/-! ## Section 4: the replica hierarchy -/
/-- **Proposition 4.1, equation (4.4),** for every matrix `A` whose columns sum to `0`, every `N ≥ 1` and
every `φ`. Let `H` be the Bernstein polynomial of `φ`. At every `p` in `ℝⁿ` its derivative in the direction
`A p` is the Bernstein polynomial of `L φ`. On the simplex the weights are those of `X ∼ Mult(N, p)`,
nonnegative with sum `1`, so the two polynomials are the expectations of `φ(X)` and `L φ(X)`, and a linear
output of `p` with values in a finite-dimensional space is the expectation of the output of `X / N`. There the residual `lam - ℓ p - ∇H(p) · A p` of
a scalar output `ℓ` and a level `lam` has the Bernstein coefficients `lam - ℓ(k/N) - L φ(k)`, and
Bernstein coefficients are unique. -/
theorem proposition_4_1 (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, ∑ j, A j i = 0) (N : ℕ) (hN : 1 ≤ N)
    (φ : (Fin n → ℕ) → ℝ) (C : Vec n →ₗ[ℝ] F) :
    (∀ p, HasFDerivAt (bernstein N φ) (fderiv ℝ (bernstein N φ) p) p ∧
      fderiv ℝ (bernstein N φ) p (A *ᵥ p) =
        ∑ k ∈ grid n N, bernsteinWeight p k * replicaGen A φ k) ∧
    (∀ p, IsProb p → (∀ k, 0 ≤ bernsteinWeight p k) ∧ ∑ k ∈ grid n N, bernsteinWeight p k = 1 ∧
      C p = ∑ k ∈ grid n N, bernsteinWeight p k • C (frequency N k)) ∧
    (∀ (ℓ : Vec n →ₗ[ℝ] ℝ) (lam : ℝ) (p : Vec n), IsProb p →
      lam - ℓ p - fderiv ℝ (bernstein N φ) p (A *ᵥ p) =
        ∑ k ∈ grid n N, bernsteinWeight p k * (lam - ℓ (frequency N k) - replicaGen A φ k)) ∧
    ∀ c : (Fin n → ℕ) → ℝ, (∀ p, IsProb p → ∑ k ∈ grid n N, bernsteinWeight p k * c k = 0) →
      ∀ k ∈ grid n N, c k = 0 := by
  sorry

/-- **Proposition 4.1, the two programs agree.** Generators, a scalar linear output and `N ≥ 1`. The
levels `lam` that some `φ` certifies in the replica dual (4.3) are the levels that some storage polynomial
`S` of degree at most `N` certifies in the Bernstein program: for every setting the residual
`lam - C_u p - ∇S(p) · Q_u p` is on the simplex a combination of the Bernstein polynomials of degree `N`
with nonnegative coefficients. -/
theorem proposition_4_1_programs (Q : U → Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ u, IsGenerator (Q u))
    (C : U → Vec n →ₗ[ℝ] ℝ) (N : ℕ) (hN : 1 ≤ N) :
    {lam : ℝ | ∃ φ : (Fin n → ℕ) → ℝ, ∀ u, ∀ k ∈ grid n N,
        C u (frequency N k) + replicaGen (Q u) φ k ≤ lam} =
      {lam : ℝ | ∃ S : MvPolynomial (Fin n) ℝ, S.totalDegree ≤ N ∧ ∀ u, ∃ c : (Fin n → ℕ) → ℝ,
        (∀ k ∈ grid n N, 0 ≤ c k) ∧ ∀ p, IsProb p →
          lam - C u p - ∑ i, MvPolynomial.eval p (MvPolynomial.pderiv i S) * (Q u *ᵥ p) i =
            ∑ k ∈ grid n N, c k * bernsteinWeight p k} := by
  sorry

section Compact

variable [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

/-- **Equation (4.3), the dual of the replica program,** for a nonempty compact metric space `U` of settings,
continuous irreducible generators on `n ≥ 1` states, continuous linear outputs in a finite-dimensional space and
`N ≥ 1`. For every linear functional `ℓ` the maximum of `ℓ` over `𝒦_N` is attained, and it is the minimum over `φ` of the
maximum over `x` and `u` of `ℓ(C_u x) + L_u φ(x)`, which is attained, too. -/
theorem replica_duality (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q)
    (hCc : ∀ v, Continuous fun u => C u v) (N : ℕ) (hN : 1 ≤ N) (ℓ : F →ₗ[ℝ] ℝ) :
    ∃ m, IsGreatest (ℓ '' outerRegion Q C N) m ∧
      IsLeast {lam : ℝ | ∃ φ : (Fin n → ℕ) → ℝ, ∀ u, ∀ k ∈ grid n N,
        ℓ (C u (frequency N k)) + replicaGen (Q u) φ k ≤ lam} m := by
  sorry

/-- **Section 4.2, the uniform contraction.** Continuous irreducible generators on `n ≥ 2` states over a
nonempty compact metric space of settings. There is a positive lower bound `η` for the total rate out of every
nonempty proper set of states. For every such `η`, every upper bound `R` for the exit rates and every
`τ > 0`, put `ε = e^{-Rτ} min(1, η τ / ((n - 1) n))^{n-1}`. Then every transition probability over a word
of duration `τ` is at least `ε`, and the word contracts the vectors of sum zero in `‖·‖₁` by the factor
`1 - n ε`, which lies in `[0, 1)`. -/
theorem uniform_contraction (hn : 2 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q) :
    (∃ η, 0 < η ∧ ∀ u, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i) ∧
    ∀ η R τ : ℝ, 0 < η → 0 < τ → (∀ u i, -Q u i i ≤ R) →
      (∀ u, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → η ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Q u j i) →
      let ε := Real.exp (-(R * τ)) * min 1 (η * (τ / (n - 1)) / n) ^ (n - 1)
      0 < ε ∧ 0 ≤ 1 - n * ε ∧ ∀ w : Word U, duration w = τ →
        (∀ i j, ε ≤ finalState Q w (Pi.single i 1) j) ∧
        ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ (1 - n * ε) * l1 v := by
  sorry

/-- **Theorem 4.2.** A nonempty compact metric space `U` of settings, continuous irreducible generators on `n ≥ 1`
states, continuous linear outputs with values in a finite-dimensional normed space, `‖C_u v‖ ≤ M ‖v‖₁`,
exit rates at most `R`, and `θ ∈ [0, 1)` such that every word of duration `τ > 0` contracts the vectors
of sum zero in `‖·‖₁` by the factor `θ` (see `uniform_contraction`). For every `N ≥ 1` the regions are
nested, `𝒦 ⊆ 𝒦_{N+1} ⊆ 𝒦_N`, all are compact, convex and nonempty, and their Hausdorff distance obeys
(4.5). -/
theorem theorem_4_2 (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] F)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (hQc : Continuous Q)
    (hCc : ∀ v, Continuous fun u => C u v) (M R τ θ : ℝ) (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v)
    (hR : ∀ u i, -Q u i i ≤ R) (hτ : 0 < τ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hθ : ∀ w : Word U, duration w = τ → ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ θ * l1 v)
    (N : ℕ) (hN : 1 ≤ N) :
    region Q C ⊆ outerRegion Q C (N + 1) ∧ outerRegion Q C (N + 1) ⊆ outerRegion Q C N ∧
      (IsCompact (region Q C) ∧ Convex ℝ (region Q C) ∧ (region Q C).Nonempty) ∧
      (IsCompact (outerRegion Q C N) ∧ Convex ℝ (outerRegion Q C N)) ∧
      Metric.hausdorffDist (outerRegion Q C N) (region Q C) ≤
        M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N) := by
  sorry

/-- **Theorem 4.2, last sentence.** For a nonempty compact metric space of settings and under the
continuity and irreducibility hypotheses of `theorem_4_2` the region `𝒦` is the intersection of all `𝒦_N`, `N ≥ 1`. -/
theorem theorem_4_2_intersection (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) :
    region Q C = ⋂ N ∈ Ici 1, outerRegion Q C N := by
  sorry

end Compact

/-- **Theorem 4.3 (1).** The reversible triangle with rate `1/2` or `3/2` on the edge `1 – 2`. For the net
current between any two states as output the region is `{0}`, but for every `N ≥ 1` the replica region
for the edge `1 – 2` contains a current of at least `1 / (48 √(20 N))`. -/
theorem theorem_4_3_triangle :
    (∀ i j, region (fun u => triangleGen (triangleRate u))
        (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 i j) = {0}) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ J ∈ outerRegion (fun u => triangleGen (triangleRate u))
        (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 0 1) N,
        1 / (48 * Real.sqrt (20 * N)) ≤ J := by
  sorry

/-- **Theorem 4.3 (2).** Two states, two parallel channels and three settings, with the net current
through the measured channel as output. The affine hull of the region is `ℝ` and its maximum is `0`. For
every even `N ≥ 2` the replica region contains a current of at least `C(N, N/2) / (4 · 2^N)`, which is
asymptotic to `1 / (2 √(2 π N))`. -/
theorem theorem_4_3_channels :
    let C := fun u => scalarCurrent (channelGen u) (channelFraction u) 0 1
    affineSpan ℝ (region channelGen C) = ⊤ ∧ IsGreatest (region channelGen C) 0 ∧
      (∀ N : ℕ, 2 ≤ N → Even N → ∃ J ∈ outerRegion channelGen C N,
        (N.choose (N / 2) : ℝ) / (4 * 2 ^ N) ≤ J) ∧
      Tendsto (fun m : ℕ => ((2 * m).choose m : ℝ) / (4 * 2 ^ (2 * m)) /
        (1 / (2 * Real.sqrt (2 * Real.pi * (2 * m : ℕ))))) atTop (𝓝 1) := by
  sorry

/-! ## Section 5: the catalytic cycle -/
/-- **Equation (5.2)** for `b ≥ 0`. The explicit form of `P`, and the maximum `ρ(b)`: it is
attained at some `t, s > 0` and lies strictly between `0` and `1 / (1 + b)`. -/
theorem rho_attained (b : ℝ) (hb : 0 ≤ b) :
    (∀ t, strokeP b t = if b = 0 then 1 - (1 + t) * Real.exp (-t) else
      1 - Real.exp (-((1 + b) * t)) - (Real.exp (-t) - Real.exp (-((1 + b) * t))) / b) ∧
    (∃ t s, 0 < t ∧ 0 < s ∧ cycleRate b t s = rho b ∧
      ∀ t' s', 0 < t' → 0 < s' → cycleRate b t' s' ≤ cycleRate b t s) ∧
    0 < rho b ∧ rho b < 1 / (1 + b) := by
  sorry

/-- **Equation (5.1), the three forms of the turnover.** For bounded measurable rates, a period `T > 0`
and a periodic solution the averages of `e y - b v`, `f x - g y` and `a v - d x` agree. -/
theorem turnover_averages (a b : ℝ) (r : ℝ → Rates) (hr : IsProtocol r) (T : ℝ) (hT : 0 < T)
    (x y : ℝ → ℝ) (hsol : IsPeriodic a b r T x y) :
    meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, ((r t).f * x t - (r t).g * y t) ∧
      meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, (a * (1 - x t - y t) - (r t).d * x t) := by
  sorry

/-- **Theorem 5.1 (1), equation (5.3).** Let `b ≥ 0` and `K > 0`. Every stationary state of every rate
vector in the closed convex hull of the allowed ones has a turnover of at most
`1 / (2 + b K + 2 √((1 + b) K))`. This cap is attained if `K ≥ 1 + b`. If `K ≤ 1 + b`, the greatest
turnover is `1 / (3 + b + (1 + b) K)`. -/
theorem theorem_5_1_fast (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) :
    (∀ J ∈ stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))), J ≤ fastCap b K) ∧
    (1 + b ≤ K → IsGreatest (stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))))
      (fastCap b K)) ∧
    (K ≤ 1 + b → IsGreatest (stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))))
      (1 / (3 + b + (1 + b) * K))) := by
  sorry

/-- **Theorem 5.1 (1), the limit of short periods.** Let `b ≥ 0` and `K > 0`, and let `B` bound all rates.
For every `ε > 0` there is a `δ > 0` such that every periodic solution with allowed measurable rates of
at most `B` and a period `T < δ` has a mean turnover of at most the cap (5.3) plus `ε`. -/
theorem theorem_5_1_short_periods (b K B : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r : ℝ → Rates) (T : ℝ) (x y : ℝ → ℝ), Measurable r →
      (∀ t, r t ∈ allowedRates K ∧ ∀ i, r t i ≤ B) → 0 < T → T < δ → IsPeriodic 1 b r T x y →
      meanTurnover b r T x y ≤ fastCap b K + ε := by
  sorry

/-- **Theorem 5.1 (2), equation (5.4).** Let `b ≥ 0` and `K > 0`. For all bounded measurable rates with
`f, e ≤ 1` and `d ≥ K e`, every period `T > 0` and every periodic solution with coverages in the simplex,
the mean turnover is at most `ρ(b) + (1 + b + max(1, b) (1 + min(2/ρ(b), 1/b))) / K`, with `1/b = ∞` at
`b = 0`. -/
theorem theorem_5_1_all_waveforms (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (r : ℝ → Rates)
    (hr : IsProtocol r) (hallowed : ∀ t, r t ∈ allowedRates K) (T : ℝ) (hT : 0 < T) (x y : ℝ → ℝ)
    (hsol : IsPeriodic 1 b r T x y) : meanTurnover b r T x y ≤ bellmanCap b K := by
  sorry

/-- **Theorem 5.1, long-run averages.** Under the hypotheses of `theorem_5_1_all_waveforms`, but without
a period: for a solution on `[0, ∞)` the limit superior of the average turnover over `[0, T]` is at most
the same bound. The averages are bounded, so the limit superior is a real one. -/
theorem theorem_5_1_long_run (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (r : ℝ → Rates) (hr : IsProtocol r)
    (hallowed : ∀ t, r t ∈ allowedRates K) (x y : ℝ → ℝ)
    (hsol : ∀ T, 0 < T → IsSolution 1 b r T x y) :
    (∃ B, ∀ T, 0 < T → |meanTurnover b r T x y| ≤ B) ∧
      limsup (fun T => meanTurnover b r T x y) atTop ≤ bellmanCap b K := by
  sorry

/-- **Theorem 5.2, the rates (5.12).** For `K ≥ 1` and `q ∈ [1, K]` the rates with `R = K` are positive
and allowed in Theorem 5.1, and `f e = d g`. -/
theorem theorem_5_2_rates (K : ℝ) (hK : 1 ≤ K) (q : ℝ) (hq : q ∈ Icc 1 K) :
    bepRates K K q ∈ allowedRates K ∧ (∀ i, 0 < bepRates K K q i) ∧
      (bepRates K K q).f * (bepRates K K q).e = (bepRates K K q).d * (bepRates K K q).g := by
  sorry

/-- **Theorem 5.2 (1).** Let `b ≥ 0` and let `t, s > 0` attain `ρ(b)`. For all large `K` the two-stroke
square wave with `q = K` for the time `t` and `q = 1` for the time `s` has exactly one periodic solution
on `[0, t + s]`, and its mean turnover is `ρ(b) + O(1/K)`. So it is optimal up to `O(1/K)` among all
periodic solutions of all periods with bounded measurable allowed rates. -/
theorem theorem_5_2_two_stroke (b : ℝ) (hb : 0 ≤ b) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hmax : cycleRate b t s = rho b) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ x y, IsPeriodic 1 b (twoStroke K t) (t + s) x y ∧
        (∀ x' y', IsPeriodic 1 b (twoStroke K t) (t + s) x' y' →
          EqOn x' x (Icc 0 (t + s)) ∧ EqOn y' y (Icc 0 (t + s))) ∧
        |meanTurnover b (twoStroke K t) (t + s) x y - rho b| ≤ C / K ∧
        ∀ (r : ℝ → Rates) (T : ℝ) (x' y' : ℝ → ℝ), IsProtocol r → (∀ τ, r τ ∈ allowedRates K) →
          0 < T → IsPeriodic 1 b r T x' y' →
          meanTurnover b r T x' y' ≤ meanTurnover b (twoStroke K t) (t + s) x y + C / K := by
  sorry

/-- **Theorem 5.2 (2)** for `b ≥ 0`. For every `K > 1 + b` the mixture has exactly one stationary state,
with the turnover `staticFlux 1 b`, and the quotient of this turnover and the cap (5.3) tends to `1` as
`K → ∞`. -/
theorem theorem_5_2_mixture (b : ℝ) (hb : 0 ≤ b) :
    (∀ K, 1 + b < K → ∃ x y, IsStationary 1 b (bepMixture b K) x y ∧
      turnover b (bepMixture b K) x y = staticFlux 1 b (bepMixture b K) ∧
      ∀ x' y', IsStationary 1 b (bepMixture b K) x' y' → x' = x ∧ y' = y) ∧
    Tendsto (fun K => staticFlux 1 b (bepMixture b K) / fastCap b K) atTop (𝓝 1) := by
  sorry

/-- **Theorem 5.2 (3)** for `b ≥ 0`. Let `t, s > 0` attain `ρ(b)`, let `J(K)` be the mean turnover of the
periodic solution of the two-stroke wave of `theorem_5_2_two_stroke` for large `K`, and let `S(K)` be the
supremum of the stationary turnovers of all fast mixtures of the family (5.12) with `q ∈ [1, K]`. Then
`J(K) / S(K)` is asymptotic to `2 ρ(0) √K` for `b = 0` and to `b ρ(b) K` for `b > 0`. -/
theorem theorem_5_2_separation (b : ℝ) (hb : 0 ≤ b) (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hmax : cycleRate b t s = rho b) (x y : ℝ → ℝ → ℝ)
    (hsol : ∀ᶠ K in atTop, IsPeriodic 1 b (twoStroke K t) (t + s) (x K) (y K)) :
    let S := fun K => sSup (stationaryTurnovers 1 b
      (closure (convexHull ℝ ((fun q => bepRates K K q) '' Icc 1 K))))
    let J := fun K => meanTurnover b (twoStroke K t) (t + s) (x K) (y K)
    (∀ᶠ K in atTop, 0 < S K ∧ S K ≤ fastCap b K) ∧
      (b = 0 → Tendsto (fun K => J K / S K / Real.sqrt K) atTop (𝓝 (2 * rho 0))) ∧
      (0 < b → Tendsto (fun K => J K / S K / K) atTop (𝓝 (b * rho b))) := by
  sorry

/-! ## Section 6: the kinetics of Foley and Razdan -/
/-- **Theorem 6.1 (1), the rates (6.1)** for every exponent `α`. With `e = e(E)` they have the form
`d = D e²`, `f = F₀ e^α`, `g = G₀ e^(α - 1)` with positive constants, `d g = f e`, and `ln e` is an affine
function of `E`. -/
theorem theorem_6_1_rates (α : ℝ) :
    ∃ D F₀ G₀ : ℝ, 0 < D ∧ 0 < F₀ ∧ 0 < G₀ ∧ ∀ E, 0 < (foleyRates α E).e ∧
      (foleyRates α E).d = D * (foleyRates α E).e ^ 2 ∧
      (foleyRates α E).f = F₀ * (foleyRates α E).e ^ α ∧
      (foleyRates α E).g = G₀ * (foleyRates α E).e ^ (α - 1) ∧
      (foleyRates α E).d * (foleyRates α E).g = (foleyRates α E).f * (foleyRates α E).e ∧
      Real.log (foleyRates α E).e = Real.log (10 ^ 13) - 96485 / thermalEnergy * E := by
  sorry

/-- **Theorem 6.1 (1), fast equals static.** Let `a > b > 0`, `α ∈ (0, 1)`, and let `E` vary over a closed
interval. For every vector of four positive rates the stationary turnover is `staticFlux`. The greatest
turnover of all fast mixtures, that is, of all stationary states for rates in the closed convex hull, is
the greatest static turnover, and it is attained at some `E` of the interval. -/
theorem theorem_6_1_fast_static (a b α : ℝ) (hb : 0 < b) (hab : b < a) (hα : α ∈ Ioo 0 1)
    (E₀ E₁ : ℝ) (hE : E₀ ≤ E₁) :
    (∀ r : Rates, (∀ i, 0 < r i) → ∀ x y, IsStationary a b r x y →
      turnover b r x y = staticFlux a b r) ∧
    ∃ E ∈ Icc E₀ E₁, 0 < staticFlux a b (foleyRates α E) ∧
      (∀ E' ∈ Icc E₀ E₁, staticFlux a b (foleyRates α E') ≤ staticFlux a b (foleyRates α E)) ∧
      IsGreatest (stationaryTurnovers a b
        (closure (convexHull ℝ (foleyRates α '' Icc E₀ E₁)))) (staticFlux a b (foleyRates α E)) := by
  sorry

/-- **Theorem 6.1 (1), strict convexity.** Let `a > b > 0` and `α ∈ (0, 1)`. The reciprocal static flux is
strictly convex in `E`, and so in `ln e`, an affine function of `E`. For `P_A = 98` bar, `P_B = 2` bar and
`α = 0.6` the static flux has exactly one maximum over all real `E`, and it lies within `0.00001` of
`E = 1.04419` eV. -/
theorem theorem_6_1_convex :
    (∀ a b α : ℝ, 0 < b → b < a → α ∈ Ioo 0 1 →
      StrictConvexOn ℝ univ fun E => 1 / staticFlux a b (foleyRates α E)) ∧
    ∃ E, |E - 1.04419| < 0.00001 ∧ ∀ E', E' ≠ E →
      staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E') <
        staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E) := by
  sorry

/-- **Theorem 6.1 (2).** The benchmark `P_A = 98` bar, `P_B = 2` bar, `α = 0.6`, `E ∈ [0.1, 1.03]` eV with
`d` clipped at `10²⁵`. The greatest turnover of all fast mixtures is the static flux at the endpoint
`E = 1.03`. This flux is larger than `8.911 · 10⁻⁵`, and every fast mixture with mean `e ≥ 10⁶` has a
turnover below this number. -/
theorem theorem_6_1_clipped :
    IsGreatest (stationaryTurnovers (98 * 10 ^ 6) (2 * 10 ^ 6)
        (closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03))))
      (staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 1.03)) ∧
    8.911 * (10 : ℝ)⁻¹ ^ 5 < staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 1.03) ∧
    ∀ r ∈ closure (convexHull ℝ (clippedRates 0.6 '' Icc 0.1 1.03)), 10 ^ 6 ≤ r.e →
      ∀ x y, IsStationary (98 * 10 ^ 6) (2 * 10 ^ 6) r x y →
        turnover (2 * 10 ^ 6) r x y < 8.911 * (10 : ℝ)⁻¹ ^ 5 := by
  sorry

/-- **Theorem 6.1 (3), the cap for all waveforms.** Let `a > 0` and `b ≥ 0`. Take a measurable control
`E(t)` in a nonempty closed interval, the rates (6.1) with or without the clip, any period `T > 0` and any periodic
solution with coverages in the simplex. The function `a f / (a + d + f)` has a maximum `U` on the
interval, and the mean turnover is at most `U`. -/
theorem theorem_6_1_cap (a b α : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (E₀ E₁ : ℝ) (hE : E₀ ≤ E₁)
    (rates : ℝ → Rates) (hrates : rates = foleyRates α ∨ rates = clippedRates α) :
    ∃ U, IsGreatest ((fun E => capFunction a (rates E)) '' Icc E₀ E₁) U ∧
      ∀ (E : ℝ → ℝ) (T : ℝ) (x y : ℝ → ℝ), Measurable E → (∀ t, E t ∈ Icc E₀ E₁) → 0 < T →
        IsPeriodic a b (fun t => rates (E t)) T x y →
        meanTurnover b (fun t => rates (E t)) T x y ≤ U := by
  sorry

/-- **Theorem 6.1 (3), the place of the maximum.** Let `a > 0` and `α ∈ (0, 1)`, without the clip. Over
all real `E` the function `a f / (a + d + f)` has its maximum exactly where `d = a α / (2 - α)`. On a
nonempty closed bounded interval its maximum lies where `d` is this value clamped to the range of `d`. -/
theorem theorem_6_1_maximizer (a α : ℝ) (ha : 0 < a) (hα : α ∈ Ioo 0 1) :
    (∃ E, (foleyRates α E).d = a * α / (2 - α) ∧ ∀ E', E' ≠ E →
      capFunction a (foleyRates α E') < capFunction a (foleyRates α E)) ∧
    ∀ E₀ E₁, E₀ ≤ E₁ → ∃ E ∈ Icc E₀ E₁,
      (foleyRates α E).d =
        max (foleyRates α E₁).d (min (a * α / (2 - α)) (foleyRates α E₀).d) ∧
      ∀ E' ∈ Icc E₀ E₁, capFunction a (foleyRates α E') ≤ capFunction a (foleyRates α E) := by
  sorry

/-- **Theorem 6.1 (3), the numbers of the benchmark:** `P_A = 98` bar, `α = 0.6`, `E ∈ [0.1, 1.03]` eV.
Where `d ≥ 10²⁵`, the clipped function `a f / (a + d + f)` is at most `10⁻⁶`, and its maximum `U` over the
interval satisfies `423.254 < U < 423.255`. -/
theorem theorem_6_1_benchmark :
    (∀ E ∈ Icc (0.1 : ℝ) 1.03, 10 ^ 25 ≤ (foleyRates 0.6 E).d →
      capFunction (98 * 10 ^ 6) (clippedRates 0.6 E) ≤ (10 : ℝ)⁻¹ ^ 6) ∧
    ∃ U, IsGreatest ((fun E => capFunction (98 * 10 ^ 6) (clippedRates 0.6 E)) '' Icc 0.1 1.03) U ∧
      423.254 < U ∧ U < 423.255 := by
  sorry

section Work

variable [MetricSpace U] [CompactSpace U] [Nonempty U]

/-- **Section 6.2, the work identity (6.2) and the second law.** Let `b > 0`, and let the four rates be
positive and continuous on a nonempty compact metric space of settings, with `f e = d g`. For every nonempty
word and periodic probability vector the mean of `W = -G · Q p` is the jump sum `∑ p · ΔG` over the
period, divided by the period. The closing jump from the last to the first hold is included. Every pair
`(J, W)` in the closed region satisfies `W - J ln b ≥ 0`. -/
theorem work_identity (b : ℝ) (hb : 0 < b) (r : U → Rates) (hr : Continuous r) (hpos : ∀ u i, 0 < r u i)
    (hcycle : ∀ u, (r u).f * (r u).e = (r u).d * (r u).g) :
    let Q := fun u => cycleGen b (r u)
    let C := fun u => workOutput b (r u)
    (∀ (w : Word U) (hw : w ≠ []) (p : Vec 3), IsProb p → finalState Q w p = p →
      ((duration w)⁻¹ • totalOutput Q C w p).2 =
        (duration w)⁻¹ * jumpSum Q (fun u => freeEnergy (r u)) (w.getLast hw).1 w p) ∧
    ∀ y ∈ region Q C, 0 ≤ y.2 - y.1 * Real.log b := by
  sorry

/-- **Section 6.2, equation (6.3), the work–turnover frontier.** In the setting of `work_identity`,
where `f e = d g` is not needed, the region of the pairs `(J, W)` is compact and convex. For every work
budget `w` that some pair meets, the greatest turnover with `W ≤ w` is attained, and it is the infimum
over the prices `lam ≥ 0` of `lam w + max (J - lam W)`. -/
theorem work_frontier (b : ℝ) (hb : 0 < b) (r : U → Rates) (hr : Continuous r) (hpos : ∀ u i, 0 < r u i)
    (w : ℝ) :
    let K := region (fun u => cycleGen b (r u)) (fun u => workOutput b (r u))
    IsCompact K ∧ Convex ℝ K ∧ ((∃ y ∈ K, y.2 ≤ w) →
      ∃ m, IsGreatest {J | ∃ W ≤ w, (J, W) ∈ K} m ∧
        IsGLB {v | ∃ lam s, 0 ≤ lam ∧ IsGreatest ((fun y => y.1 - lam * y.2) '' K) s ∧ v = lam * w + s} m) := by
  sorry

end Work

end NoPumping
