-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import DynamicCatalysis.Proofs.Sec6.Work
public import DynamicCatalysis.Proofs.Sec4.Hausdorff
public import DynamicCatalysis.Proofs.Sec4.Duality
public import DynamicCatalysis.Proofs.Sec5.ShortPeriods
public import DynamicCatalysis.Proofs.Sec3.Radius
public import DynamicCatalysis.Proofs.Sec3.Palindrome
public import DynamicCatalysis.Proofs.Sec3.Holds
public import DynamicCatalysis.Proofs.Sec5.Separation
public import DynamicCatalysis.Proofs.Sec4.Channels
public import DynamicCatalysis.Proofs.Sec5.Rho
public import DynamicCatalysis.Proofs.Sec5.AllWaveforms
public import DynamicCatalysis.Proofs.Sec4.Triangle
public import DynamicCatalysis.Proofs.Sec4.Programs
public import DynamicCatalysis.Proofs.Sec4.Contraction
public import DynamicCatalysis.Proofs.Sec6.Rates
public import DynamicCatalysis.Proofs.Sec6.Numbers
public import DynamicCatalysis.Proofs.Sec6.Cap
public import DynamicCatalysis.Proofs.Sec5.Averages
public import DynamicCatalysis.Proofs.Sec5.Static
public import DynamicCatalysis.Proofs.Sec3.Span
public import DynamicCatalysis.Proofs.Sec3.Basic
public import DynamicCatalysis.Proofs.Sec2.Synthesis
public import DynamicCatalysis.Proofs.Sec2.DetailedBalance
public import DynamicCatalysis.Proofs.Sec2.Converse
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The numbered results of the paper

The outputs are averages over actual periodic trajectories of finite words, and in Sections 3, 5 and 6
also over solutions with measurable controls. Fast mixtures are stationary states for averaged rates.
No result of others is a hypothesis.
-/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ} {U F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## Section 2: the converse of the no-pumping theorem -/

/-- **Setup of Section 2.** For irreducible generators on `n ≥ 1` states every nonempty word has
exactly one periodic probability state, and all its entries are positive. -/
theorem periodic_state (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (w : Word U) (hw : w ≠ []) :
    (∃! p, IsProb p ∧ finalState Q w p = p) ∧
      ∀ p, IsProb p → finalState Q w p = p → ∀ i, 0 < p i :=
  periodic_state_proof hn Q hQ hirr w hw

/-- **Setup of Section 2.** An irreducible generator on `n ≥ 1` states has exactly one stationary
probability vector, it is positive, and for every linear output with values in a
finite-dimensional space the Poisson equation (2.1) has exactly one solution `H`. -/
theorem reference_state (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsGenerator A)
    (hirr : IsIrreducible A) (C₀ : Vec n →ₗ[ℝ] F) :
    ∃ π₀, IsProb π₀ ∧ A *ᵥ π₀ = 0 ∧ (∀ i, 0 < π₀ i) ∧ (∀ p, IsProb p → A *ᵥ p = 0 → p = π₀) ∧
      ∃! H : Vec n →ₗ[ℝ] F, IsPoisson A C₀ π₀ H :=
  reference_state_proof hn A hA hirr C₀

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
      Module.finrank ℝ V ≤ n :=
  theorem_2_1_proof hn Q C hQ hirr o π₀ hπ hstat H hH

/-- **Theorem 2.1, last sentence.** A scalar linear output averages to the constant `c` over every
periodic word if and only if there is one potential `h` with `C_u v = c 1ᵀ v + hᵀ Q_u v` for all settings
`u` and all `v` in `V`. The hypotheses are those of `theorem_2_1`. -/
theorem theorem_2_1_scalar (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ) (C : U → Vec n →ₗ[ℝ] ℝ)
    (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (o : U) (π₀ : Vec n)
    (hπ : IsProb π₀) (hstat : Q o *ᵥ π₀ = 0) (c : ℝ) :
    (∀ y ∈ attainable Q C, y = c) ↔
      ∃ h : Vec n, ∀ u, ∀ v ∈ reachable Q π₀, C u v = c * ∑ i, v i + h ⬝ᵥ (Q u *ᵥ v) :=
  theorem_2_1_scalar_proof hn Q C hQ hirr o π₀ hπ hstat c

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
        circulations G ⊓ ⨆ u, (reachable Q (π o)).map (edgeCurrent (Q u)) :=
  theorem_2_2_proof G hG Q π hQ o H hH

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
        ∃ r : ℝ, ∀ i j, B.Adj i j → π u i * Q u j i = r * (π o i * Q o j i)) :=
  theorem_2_2_cycles_proof G hG Q π hQ o H hH hV

/-- **Theorem 2.3.** Irreducible generators and linear outputs in a finite-dimensional space with a common
bound `‖C_u v‖ ≤ M ‖v‖₁`, at least one setting. The region `𝒦` is compact and convex, and every point of its
relative interior is the mean output of one finite periodic word, at every sufficiently large
period. -/
theorem theorem_2_3 (hn : 1 ≤ n) [Nonempty U] (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u)) (M : ℝ)
    (hM : ∀ u v, ‖C u v‖ ≤ M * l1 v) :
    IsCompact (region Q C) ∧ Convex ℝ (region Q C) ∧ (region Q C).Nonempty ∧
      ∀ a ∈ intrinsicInterior ℝ (region Q C), ∃ T₀, 0 < T₀ ∧
        ∀ T, T₀ ≤ T → a ∈ outputs Q C fun w => duration w = T :=
  theorem_2_3_proof hn Q C hQ hirr M hM

/-! ## Section 3: one scalar control on the complete graph -/

/-- **Theorem 3.1 (1), static settings and fast mixtures,** for both scalar families, the log-linear one
(3.1) and the normalized one (3.4). Every generator in the closed convex hull of the settings has only
stationary states without current. -/
theorem theorem_3_1_fast (hn : 1 ≤ n) (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ closure (convexHull ℝ (range fun u => destGen (q u)))) (p : Vec n) (hp : IsProb p)
    (hstat : A *ᵥ p = 0) : edgeCurrent A p = 0 :=
  theorem_3_1_fast_proof q A hA p hp hstat

/-- **Theorem 3.1 (1), two levels,** for both scalar families. A measurable control `u(t)` with only two
values, any period `T > 0` and any periodic solution: every edge current averages to zero. -/
theorem theorem_3_1_two_levels (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n) (u₁ u₂ : ℝ)
    (u : ℝ → ℝ) (hu : Measurable u) (hval : ∀ t, u t = u₁ ∨ u t = u₂) (T : ℝ) (hT : 0 < T)
    (p : ℝ → Vec n) (hp : IsPeriodicSolution (fun t => destGen (q (u t))) T p) (i j : Fin n) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, edgeCurrent (destGen (q (u t))) (p t) i j = 0 :=
  theorem_3_1_two_levels_proof q hq u₁ u₂ u hu hval T hT p hp i j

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
        [(u₃, t₃), (u₂, t₂), (u₁, t₁)] p' = -J :=
  theorem_3_1_area_law_proof q hq u₁ u₂ u₃ t₁ t₂ t₃ p p' hp hp' hper hper'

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
        J ∈ currents (fun k => q (level k)) fun _ => True :=
  theorem_3_1_span_proof hn q hq level hlevel

/-- **Theorem 3.2, the synthesis,** for any `n ≥ 3` normalized destination columns `Πᵢ`
(probability vectors) with `‖Π - I‖₁ ≤ 1/8`, and any period `T > 0`. Every circulation `J` with
`|J|ₑ < 49 c n / (128 T)`, and so every one with `‖J‖_F < 49 c / (128 T)`, is the mean current of a word
of period `T` with at most `16 n (2 n - 1)` holds at these `n` settings. -/
theorem theorem_3_2_construction (hn : 3 ≤ n) (col : Fin n → Vec n) (hcol : ∀ i, IsProb (col i))
    (hnear : ∀ i, ∑ j, |col i j - if i = j then 1 else 0| ≤ 1 / 8) (T : ℝ) (hT : 0 < T)
    (J : Fin n → Fin n → ℝ) (hJ : J ∈ circulations (⊤ : SimpleGraph (Fin n)))
    (hsmall : entryNorm J < 49 * blockGain n T * n / (128 * T) ∨
      frobenius J < 49 * blockGain n T / (128 * T)) :
    J ∈ currents col fun w => duration w = T ∧ w.length ≤ 16 * n * (2 * n - 1) :=
  theorem_3_2_construction_proof hn col hcol hnear T hT J hJ hsmall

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
    synthesisRadius (gaussian n) T ≤ Real.sqrt 6 / (3 * (n / 3 : ℕ)) :=
  theorem_3_2_radius_proof hn T hT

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
      sSup {r | ∃ T, 0 < T ∧ r = synthesisRadius (integerLevels n) T} ≤ c₂ / n :=
  theorem_3_2_order_proof β hβ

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
      ⌈(((n - 1).choose 2 + 1 : ℕ) : ℝ) / 2⌉₊ ≤ m) :=
  theorem_3_2_holds_proof hn T hT ε hε J₀ hJ₀ m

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
      ∀ k ∈ grid n N, c k = 0 :=
  proposition_4_1_proof A hA N hN φ C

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
            ∑ k ∈ grid n N, c k * bernsteinWeight p k} :=
  proposition_4_1_programs_proof Q hQ C N hN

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
        ℓ (C u (frequency N k)) + replicaGen (Q u) φ k ≤ lam} m :=
  replica_duality_proof hn Q C hQ hirr hQc hCc N hN ℓ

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
        ∀ v, ∑ i, v i = 0 → l1 (finalState Q w v) ≤ (1 - n * ε) * l1 v :=
  uniform_contraction_proof hn Q hQ hirr hQc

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
        M * (1 + 2 * R * τ) * Real.sqrt (2 * n * R * τ) / ((1 - θ) * Real.sqrt N) :=
  theorem_4_2_proof hn Q C hQ hirr hQc hCc M R τ θ hM hR hτ hθ₀ hθ₁ hθ N hN

/-- **Theorem 4.2, last sentence.** For a nonempty compact metric space of settings and under the
continuity and irreducibility hypotheses of `theorem_4_2` the region `𝒦` is the intersection of all `𝒦_N`, `N ≥ 1`. -/
theorem theorem_4_2_intersection (hn : 1 ≤ n) (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Vec n →ₗ[ℝ] F) (hQ : ∀ u, IsGenerator (Q u)) (hirr : ∀ u, IsIrreducible (Q u))
    (hQc : Continuous Q) (hCc : ∀ v, Continuous fun u => C u v) :
    region Q C = ⋂ N ∈ Ici 1, outerRegion Q C N :=
  theorem_4_2_intersection_proof hn Q C hQ hirr hQc hCc

end Compact

/-- **Theorem 4.3 (1).** The reversible triangle with rate `1/2` or `3/2` on the edge `1 – 2`. For the net
current between any two states as output the region is `{0}`, but for every `N ≥ 1` the replica region
for the edge `1 – 2` contains a current of at least `1 / (48 √(20 N))`. -/
theorem theorem_4_3_triangle :
    (∀ i j, region (fun u => triangleGen (triangleRate u))
        (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 i j) = {0}) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ J ∈ outerRegion (fun u => triangleGen (triangleRate u))
        (fun u => scalarCurrent (triangleGen (triangleRate u)) 1 0 1) N,
        1 / (48 * Real.sqrt (20 * N)) ≤ J :=
  theorem_4_3_triangle_proof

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
        (1 / (2 * Real.sqrt (2 * Real.pi * (2 * m : ℕ))))) atTop (𝓝 1) :=
  theorem_4_3_channels_proof

/-! ## Section 5: the catalytic cycle -/

/-- **Equation (5.2)** for `b ≥ 0`. The explicit form of `P`, and the maximum `ρ(b)`: it is
attained at some `t, s > 0` and lies strictly between `0` and `1 / (1 + b)`. -/
theorem rho_attained (b : ℝ) (hb : 0 ≤ b) :
    (∀ t, strokeP b t = if b = 0 then 1 - (1 + t) * Real.exp (-t) else
      1 - Real.exp (-((1 + b) * t)) - (Real.exp (-t) - Real.exp (-((1 + b) * t))) / b) ∧
    (∃ t s, 0 < t ∧ 0 < s ∧ cycleRate b t s = rho b ∧
      ∀ t' s', 0 < t' → 0 < s' → cycleRate b t' s' ≤ cycleRate b t s) ∧
    0 < rho b ∧ rho b < 1 / (1 + b) :=
  rho_attained_proof b hb

/-- **Equation (5.1), the three forms of the turnover.** For bounded measurable rates, a period `T > 0`
and a periodic solution the averages of `e y - b v`, `f x - g y` and `a v - d x` agree. -/
theorem turnover_averages (a b : ℝ) (r : ℝ → Rates) (hr : IsProtocol r) (T : ℝ) (hT : 0 < T)
    (x y : ℝ → ℝ) (hsol : IsPeriodic a b r T x y) :
    meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, ((r t).f * x t - (r t).g * y t) ∧
      meanTurnover b r T x y = T⁻¹ * ∫ t in (0 : ℝ)..T, (a * (1 - x t - y t) - (r t).d * x t) :=
  turnover_averages_proof a b r hr T hT x y hsol

/-- **Theorem 5.1 (1), equation (5.3).** Let `b ≥ 0` and `K > 0`. Every stationary state of every rate
vector in the closed convex hull of the allowed ones has a turnover of at most
`1 / (2 + b K + 2 √((1 + b) K))`. This cap is attained if `K ≥ 1 + b`. If `K ≤ 1 + b`, the greatest
turnover is `1 / (3 + b + (1 + b) K)`. -/
theorem theorem_5_1_fast (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) :
    (∀ J ∈ stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))), J ≤ fastCap b K) ∧
    (1 + b ≤ K → IsGreatest (stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))))
      (fastCap b K)) ∧
    (K ≤ 1 + b → IsGreatest (stationaryTurnovers 1 b (closure (convexHull ℝ (allowedRates K))))
      (1 / (3 + b + (1 + b) * K))) :=
  theorem_5_1_fast_proof b K hb hK

/-- **Theorem 5.1 (1), the limit of short periods.** Let `b ≥ 0` and `K > 0`, and let `B` bound all rates.
For every `ε > 0` there is a `δ > 0` such that every periodic solution with allowed measurable rates of
at most `B` and a period `T < δ` has a mean turnover of at most the cap (5.3) plus `ε`. -/
theorem theorem_5_1_short_periods (b K B : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r : ℝ → Rates) (T : ℝ) (x y : ℝ → ℝ), Measurable r →
      (∀ t, r t ∈ allowedRates K ∧ ∀ i, r t i ≤ B) → 0 < T → T < δ → IsPeriodic 1 b r T x y →
      meanTurnover b r T x y ≤ fastCap b K + ε :=
  theorem_5_1_short_periods_proof b K B hb hK ε hε

/-- **Theorem 5.1 (2), equation (5.4).** Let `b ≥ 0` and `K > 0`. For all bounded measurable rates with
`f, e ≤ 1` and `d ≥ K e`, every period `T > 0` and every periodic solution with coverages in the simplex,
the mean turnover is at most `ρ(b) + (1 + b + max(1, b) (1 + min(2/ρ(b), 1/b))) / K`, with `1/b = ∞` at
`b = 0`. -/
theorem theorem_5_1_all_waveforms (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (r : ℝ → Rates)
    (hr : IsProtocol r) (hallowed : ∀ t, r t ∈ allowedRates K) (T : ℝ) (hT : 0 < T) (x y : ℝ → ℝ)
    (hsol : IsPeriodic 1 b r T x y) : meanTurnover b r T x y ≤ bellmanCap b K :=
  theorem_5_1_all_waveforms_proof b K hb hK r hr hallowed T hT x y hsol

/-- **Theorem 5.1, long-run averages.** Under the hypotheses of `theorem_5_1_all_waveforms`, but without
a period: for a solution on `[0, ∞)` the limit superior of the average turnover over `[0, T]` is at most
the same bound. The averages are bounded, so the limit superior is a real one. -/
theorem theorem_5_1_long_run (b K : ℝ) (hb : 0 ≤ b) (hK : 0 < K) (r : ℝ → Rates) (hr : IsProtocol r)
    (hallowed : ∀ t, r t ∈ allowedRates K) (x y : ℝ → ℝ)
    (hsol : ∀ T, 0 < T → IsSolution 1 b r T x y) :
    (∃ B, ∀ T, 0 < T → |meanTurnover b r T x y| ≤ B) ∧
      limsup (fun T => meanTurnover b r T x y) atTop ≤ bellmanCap b K :=
  theorem_5_1_long_run_proof b K hb hK r hr hallowed x y hsol

/-- **Theorem 5.2, the rates (5.12).** For `K ≥ 1` and `q ∈ [1, K]` the rates with `R = K` are positive
and allowed in Theorem 5.1, and `f e = d g`. -/
theorem theorem_5_2_rates (K : ℝ) (hK : 1 ≤ K) (q : ℝ) (hq : q ∈ Icc 1 K) :
    bepRates K K q ∈ allowedRates K ∧ (∀ i, 0 < bepRates K K q i) ∧
      (bepRates K K q).f * (bepRates K K q).e = (bepRates K K q).d * (bepRates K K q).g :=
  theorem_5_2_rates_proof K hK q hq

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
          meanTurnover b r T x' y' ≤ meanTurnover b (twoStroke K t) (t + s) x y + C / K :=
  theorem_5_2_two_stroke_proof b hb t s ht hs hmax

/-- **Theorem 5.2 (2)** for `b ≥ 0`. For every `K > 1 + b` the mixture has exactly one stationary state,
with the turnover `staticFlux 1 b`, and the quotient of this turnover and the cap (5.3) tends to `1` as
`K → ∞`. -/
theorem theorem_5_2_mixture (b : ℝ) (hb : 0 ≤ b) :
    (∀ K, 1 + b < K → ∃ x y, IsStationary 1 b (bepMixture b K) x y ∧
      turnover b (bepMixture b K) x y = staticFlux 1 b (bepMixture b K) ∧
      ∀ x' y', IsStationary 1 b (bepMixture b K) x' y' → x' = x ∧ y' = y) ∧
    Tendsto (fun K => staticFlux 1 b (bepMixture b K) / fastCap b K) atTop (𝓝 1) :=
  theorem_5_2_mixture_proof b hb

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
      (0 < b → Tendsto (fun K => J K / S K / K) atTop (𝓝 (b * rho b))) :=
  theorem_5_2_separation_proof b hb t s ht hs hmax x y hsol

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
      Real.log (foleyRates α E).e = Real.log (10 ^ 13) - 96485 / thermalEnergy * E :=
  theorem_6_1_rates_proof α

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
        (closure (convexHull ℝ (foleyRates α '' Icc E₀ E₁)))) (staticFlux a b (foleyRates α E)) :=
  theorem_6_1_fast_static_proof a b α hb hab hα E₀ E₁ hE

/-- **Theorem 6.1 (1), strict convexity.** Let `a > b > 0` and `α ∈ (0, 1)`. The reciprocal static flux is
strictly convex in `E`, and so in `ln e`, an affine function of `E`. For `P_A = 98` bar, `P_B = 2` bar and
`α = 0.6` the static flux has exactly one maximum over all real `E`, and it lies within `0.00001` of
`E = 1.04419` eV. -/
theorem theorem_6_1_convex :
    (∀ a b α : ℝ, 0 < b → b < a → α ∈ Ioo 0 1 →
      StrictConvexOn ℝ univ fun E => 1 / staticFlux a b (foleyRates α E)) ∧
    ∃ E, |E - 1.04419| < 0.00001 ∧ ∀ E', E' ≠ E →
      staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E') <
        staticFlux (98 * 10 ^ 6) (2 * 10 ^ 6) (foleyRates 0.6 E) :=
  theorem_6_1_convex_proof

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
        turnover (2 * 10 ^ 6) r x y < 8.911 * (10 : ℝ)⁻¹ ^ 5 :=
  theorem_6_1_clipped_proof

/-- **Theorem 6.1 (3), the cap for all waveforms.** Let `a > 0` and `b ≥ 0`. Take a measurable control
`E(t)` in a nonempty closed interval, the rates (6.1) with or without the clip, any period `T > 0` and any periodic
solution with coverages in the simplex. The function `a f / (a + d + f)` has a maximum `U` on the
interval, and the mean turnover is at most `U`. -/
theorem theorem_6_1_cap (a b α : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (E₀ E₁ : ℝ) (hE : E₀ ≤ E₁)
    (rates : ℝ → Rates) (hrates : rates = foleyRates α ∨ rates = clippedRates α) :
    ∃ U, IsGreatest ((fun E => capFunction a (rates E)) '' Icc E₀ E₁) U ∧
      ∀ (E : ℝ → ℝ) (T : ℝ) (x y : ℝ → ℝ), Measurable E → (∀ t, E t ∈ Icc E₀ E₁) → 0 < T →
        IsPeriodic a b (fun t => rates (E t)) T x y →
        meanTurnover b (fun t => rates (E t)) T x y ≤ U :=
  theorem_6_1_cap_proof a b α ha E₀ E₁ hE rates hrates

/-- **Theorem 6.1 (3), the place of the maximum.** Let `a > 0` and `α ∈ (0, 1)`, without the clip. Over
all real `E` the function `a f / (a + d + f)` has its maximum exactly where `d = a α / (2 - α)`. On a
nonempty closed bounded interval its maximum lies where `d` is this value clamped to the range of `d`. -/
theorem theorem_6_1_maximizer (a α : ℝ) (ha : 0 < a) (hα : α ∈ Ioo 0 1) :
    (∃ E, (foleyRates α E).d = a * α / (2 - α) ∧ ∀ E', E' ≠ E →
      capFunction a (foleyRates α E') < capFunction a (foleyRates α E)) ∧
    ∀ E₀ E₁, E₀ ≤ E₁ → ∃ E ∈ Icc E₀ E₁,
      (foleyRates α E).d =
        max (foleyRates α E₁).d (min (a * α / (2 - α)) (foleyRates α E₀).d) ∧
      ∀ E' ∈ Icc E₀ E₁, capFunction a (foleyRates α E') ≤ capFunction a (foleyRates α E) :=
  theorem_6_1_maximizer_proof a α ha hα

/-- **Theorem 6.1 (3), the numbers of the benchmark:** `P_A = 98` bar, `α = 0.6`, `E ∈ [0.1, 1.03]` eV.
Where `d ≥ 10²⁵`, the clipped function `a f / (a + d + f)` is at most `10⁻⁶`, and its maximum `U` over the
interval satisfies `423.254 < U < 423.255`. -/
theorem theorem_6_1_benchmark :
    (∀ E ∈ Icc (0.1 : ℝ) 1.03, 10 ^ 25 ≤ (foleyRates 0.6 E).d →
      capFunction (98 * 10 ^ 6) (clippedRates 0.6 E) ≤ (10 : ℝ)⁻¹ ^ 6) ∧
    ∃ U, IsGreatest ((fun E => capFunction (98 * 10 ^ 6) (clippedRates 0.6 E)) '' Icc 0.1 1.03) U ∧
      423.254 < U ∧ U < 423.255 :=
  theorem_6_1_benchmark_proof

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
    ∀ y ∈ region Q C, 0 ≤ y.2 - y.1 * Real.log b :=
  work_identity_proof b hb r hr hpos hcycle

/-- **Section 6.2, equation (6.3), the work–turnover frontier.** In the setting of `work_identity`,
where `f e = d g` is not needed, the region of the pairs `(J, W)` is compact and convex. For every work
budget `w` that some pair meets, the greatest turnover with `W ≤ w` is attained, and it is the infimum
over the prices `lam ≥ 0` of `lam w + max (J - lam W)`. -/
theorem work_frontier (b : ℝ) (hb : 0 < b) (r : U → Rates) (hr : Continuous r) (hpos : ∀ u i, 0 < r u i)
    (w : ℝ) :
    let K := region (fun u => cycleGen b (r u)) (fun u => workOutput b (r u))
    IsCompact K ∧ Convex ℝ K ∧ ((∃ y ∈ K, y.2 ≤ w) →
      ∃ m, IsGreatest {J | ∃ W ≤ w, (J, W) ∈ K} m ∧
        IsGLB {v | ∃ lam s, 0 ≤ lam ∧ IsGreatest ((fun y => y.1 - lam * y.2) '' K) s ∧ v = lam * w + s} m) :=
  work_frontier_proof b hb r hr hpos w

end Work

end NoPumping
