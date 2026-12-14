/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Core
public import DynamicCatalysis.Defs.Inputs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import DynamicCatalysis.Proofs.Section2ConverseDB
import DynamicCatalysis.Proofs.Section3PalindromicKn
import DynamicCatalysis.Proofs.Section4ReplicaLP
import DynamicCatalysis.Proofs.Section5and6Catalysis
import DynamicCatalysis.Proofs.Headlines

/-!
# Public Statements for Converse No-Pumping, Replica-LP Boundaries, and Dynamic Catalysis

These 26 supporting declarations include four deductions from explicit input structures.
-/

@[expose] public section

namespace DynamicCatalysis

/-- Poisson residual identity, scalar no-pumping criterion on `V`, and finite-step
Krylov rank stabilization. -/
theorem poisson_residual_no_pumping_equivalence
    {n m : ℕ} {U : Type}
    (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (C : U → Matrix (Fin m) (Fin n) ℝ)
    (u0 : U) (pi0 : Fin n → ℝ) (c0 : Fin m → ℝ)
    (H : Matrix (Fin m) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hPoisson : H * Q u0 = C u0 - Matrix.of (fun i _ => c0 i))
    (K : ℕ → Submodule ℝ (Fin n → ℝ))
    (hK0 : K 0 = Submodule.span ℝ {pi0})
    (hKstep : ∀ k, K (k + 1) = K k ⊔ ⨆ u : U, Submodule.map (Matrix.mulVecLin (Q u)) (K k)) :
    (C u0 - Matrix.of (fun i _ => c0 i) - H * Q u0 = 0) ∧
    (∀ ℓ : Fin m → ℝ,
      (∀ u, ∀ v ∈ V,
        vecDot ℓ ((C u - Matrix.of (fun i _ => c0 i) - H * Q u).mulVec v) = 0) ↔
      (∀ u, ∀ v ∈ V,
        vecDot ℓ ((C u).mulVec v) =
          vecDot ℓ c0 * (∑ i, v i) + vecDot (H.transpose.mulVec ℓ) ((Q u).mulVec v))) ∧
    (∃ r ≤ n, K (r + 1) = K r ∧ pi0 ∈ K r ∧ ∀ u, ∀ v ∈ K r, (Q u).mulVec v ∈ K r) :=
  poisson_residual_no_pumping_equivalence_proof Q C u0 pi0 c0 H V hPoisson K hK0 hKstep

/-- Exact detailed-balance cycle-constancy criterion for reversible network families. -/
theorem detailed_balance_cycle_constancy_criterion
    {n E : ℕ} {U : Type} (u0 : U)
    (B : Matrix (Fin n) (Fin E) ℝ)
    (hB_cons : ∀ e, ∑ i, B i e = 0)
    (pi : U → Fin n → ℝ)
    (hpi_pos : ∀ u i, 0 < pi u i)
    (hpi0_sum : ∑ i, pi u0 i = 1)
    (g : U → Fin E → ℝ)
    (hg_pos : ∀ u e, 0 < g u e)
    (C : U → Matrix (Fin E) (Fin n) ℝ)
    (hC : ∀ u, C u = -Matrix.diagonal (g u) * B.transpose * Matrix.diagonal (fun i => (pi u i)⁻¹))
    (Q : U → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u, Q u = B * C u)
    (H : Matrix (Fin E) (Fin n) ℝ)
    (hPoisson : H * Q u0 = C u0)
    (V : Submodule ℝ (Fin n → ℝ))
    (hpi0_V : pi u0 ∈ V)
    (hV_inv : ∀ u, ∀ v ∈ V, (Q u).mulVec v ∈ V)
    (hkerQ0 : LinearMap.ker (Matrix.mulVecLin (Q u0)) = Submodule.span ℝ {pi u0}) :
    let W : Submodule ℝ (Fin E → ℝ) :=
      Submodule.span ℝ {z | ∃ u, ∃ v ∈ V, z = (C u - H * Q u).mulVec v}
    let sumCV : Submodule ℝ (Fin E → ℝ) :=
      ⨆ u : U, Submodule.map (Matrix.mulVecLin (C u)) V
    (W = LinearMap.ker (Matrix.mulVecLin B) ⊓ sumCV) ∧
    (V = ⊤ →
      (W = ⊥ ↔
        ∀ u : U, ∀ z : Fin E → ℝ, IsMinSupport (LinearMap.ker (Matrix.mulVecLin B)) z →
          ∀ e₁ e₂, z e₁ ≠ 0 → z e₂ ≠ 0 → g u e₁ / g u0 e₁ = g u e₂ / g u0 e₂)) :=
  detailed_balance_cycle_constancy_criterion_proof
    u0 B hB_cons pi hpi_pos hpi0_sum g hg_pos C hC Q hQ H hPoisson V hpi0_V hV_inv hkerQ0

/-- Convexity of the closure from uniform `O(1/T)` convex-combination approximants
and Brouwer ball self-mapping identity. -/
theorem convex_closure_from_block_approximation
    {m : ℕ} (A : Set (Fin m → ℝ))
    (hApprox : ∀ a b : Fin m → ℝ, a ∈ A → b ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ T : ℝ, 0 < T →
        ∃ x ∈ A, ∀ i, |x i - ((1 - t) * a i + t * b i)| ≤ C0 / T) :
    Convex ℝ (closure A) ∧
    (∀ (a : Fin m → ℝ) (ε : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ)),
      0 < ε →
      (∀ z, (∀ i, |z i - a i| ≤ ε) → ∀ i, |F z i - z i| ≤ ε) →
      (∀ z, (∀ i, |z i - a i| ≤ ε) → ∀ i, |(z i + a i - F z i) - a i| ≤ ε) ∧
      (∀ z, (fun i => z i + a i - F z i) = z ↔ F z = a)) :=
  convex_closure_from_block_approximation_proof A hApprox

/-- Two-level segment derivative & fast-mixture nullity, exact three-hold finite-frequency
area law with reversal negation, and Vandermonde full span of the circulation space. -/
theorem kn_two_level_nullity_and_three_hold_area_law
    {n : ℕ} (k0 : Fin n) :
    (∀ (A B : Fin n → ℝ) (lam lam' : ℝ),
      wedgeMat (fun i => A i + lam * (B i - A i)) (fun i => lam' * (B i - A i)) =
        lam' • wedgeMat A B) ∧
    (∀ (k : ℕ) (w : Fin k → ℝ) (q : Fin k → Fin n → ℝ),
      (∀ r, 0 ≤ w r) → (∑ r, w r = 1) → (∀ r j, 0 < q r j) →
      let qbar : Fin n → ℝ := fun j => ∑ r, w r * q r j
      let pibar : Fin n → ℝ := fun j => qbar j / ∑ s, qbar s
      ∀ i j, pibar i * qbar j - pibar j * qbar i = 0) ∧
    (∀ (A B C : Fin n → ℝ) (a b c : ℝ), 1 - a * b * c ≠ 0 →
      let p0 : Fin n → ℝ := fun i =>
        (b * c * (1 - a) * A i + c * (1 - b) * B i + (1 - c) * C i) / (1 - a * b * c)
      let p1 : Fin n → ℝ := fun i => a * p0 i + (1 - a) * A i
      let p2 : Fin n → ℝ := fun i => b * p1 i + (1 - b) * B i
      (∀ i, c * p2 i + (1 - c) * C i = p0 i) ∧
      wedgeMat (fun i => p1 i - p0 i) (fun i => p2 i - p0 i) =
        ((1 - a) * (1 - b) * (1 - c) / (1 - a * b * c)) •
          wedgeMat (fun i => A i - C i) (fun i => B i - C i) ∧
      ((1 - b) * (1 - a) * (1 - c) / (1 - b * a * c)) •
          wedgeMat (fun i => B i - C i) (fun i => A i - C i) =
        -(((1 - a) * (1 - b) * (1 - c) / (1 - a * b * c)) •
          wedgeMat (fun i => A i - C i) (fun i => B i - C i))) ∧
    (∀ (u : Fin n → ℝ), Function.Injective u →
      Submodule.span ℝ
        {J : Matrix (Fin n) (Fin n) ℝ |
          ∃ a b : Fin n,
            J = wedgeMat (fun i => logLinPi n (u a) i - logLinPi n (u k0) i)
              (fun i => logLinPi n (u b) i - logLinPi n (u k0) i)} =
      circSubspace n) :=
  kn_two_level_nullity_and_three_hold_area_law_proof k0

/-- Normalized destination-rate matrix invertibility, `‖Π - I‖₁ < 1/8`, `‖Π⁻¹‖₁ ≤ 8/7`,
and entrywise-to-Frobenius change-of-coordinates bound for `Jtilde`. -/
theorem norm_dest_matrix_and_jtilde_bound
    {n : ℕ} (hn : 3 ≤ n) :
    let κ : ℝ := Real.log (16 * (n : ℝ))
    let PiMat : Matrix (Fin n) (Fin n) ℝ := normDestMat n κ
    (∀ i j, 0 < PiMat i j) ∧
    (∀ j, ∑ i, PiMat i j = 1) ∧
    (∀ j, colL1 (PiMat - 1) j ≤ 2 * ((n : ℝ) - 1) / (16 * (n : ℝ)) ∧ colL1 (PiMat - 1) j < (1 : ℝ) / 8) ∧
    IsUnit PiMat.det ∧
    (∀ (PiInv : Matrix (Fin n) (Fin n) ℝ),
      PiInv * PiMat = 1 → PiMat * PiInv = 1 →
      (∀ j, colL1 PiInv j ≤ (8 : ℝ) / 7) ∧
      (∀ (J : Matrix (Fin n) (Fin n) ℝ), IsCircMat J →
        let Jtilde := PiInv * J * PiInv.transpose
        IsCircMat Jtilde ∧
        matEntryL1 Jtilde ≤ ((8 : ℝ) / 7) ^ 2 * matEntryL1 J ∧
        matEntryL1 J ≤ (n : ℝ) * frobNorm J ∧
        (∀ c T : ℝ, 0 < c → 0 < T →
          frobNorm J < 49 * c / (128 * T) →
          matEntryL1 Jtilde < c * (n : ℝ) / (2 * T)))) :=
  norm_dest_matrix_and_jtilde_bound_proof hn

/-- Exact four-hold block perturbation moment identities, exit-state invariance,
and isolated `(c(λ)/2) (v ∧ Y)` integrated current increment. -/
theorem four_hold_block_exact_increment
    {n : ℕ} (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (z0 d v Y : Fin n → ℝ) :
    (∑ j : Fin 4, fourHoldH lam j = 0) ∧
    (∑ j : Fin 4, lam ^ (j : ℕ) * fourHoldH lam j = 0) ∧
    (∑ j : Fin 4, lam ^ (3 - (j : ℕ)) * fourHoldH lam j = 0) ∧
    (∀ j : Fin 4, |fourHoldH lam j| ≤ 1) ∧
    (let w0 : Fin 4 → Fin n → ℝ := fun j i => d i + fourHoldF j * v i
     let w : Fin 4 → Fin n → ℝ := fun j i => w0 j i + fourHoldH lam j * Y i
     fourHoldStates lam z0 w (Fin.last 4) = fourHoldStates lam z0 w0 (Fin.last 4) ∧
     fourHoldCurrent lam z0 w - fourHoldCurrent lam z0 w0 =
       (fourHoldC lam / 2) • wedgeMat v Y) :=
  four_hold_block_exact_increment_proof lam hlam_pos hlam_lt z0 d v Y

/-- Block allocation budget `< 2n`, strict positivity of perturbed relaxed holds,
exact target reconstruction, and palindromic purification kernel & reflection cancellation. -/
theorem palindromic_allocation_and_purification_moments
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ (c T lam : ℝ) (Jtilde : Matrix (Fin n) (Fin n) ℝ),
      0 < c → 0 < T → 0 < lam → lam < 1 →
      IsCircMat Jtilde → matEntryL1 Jtilde < c * (n : ℝ) / (2 * T) →
      let N : Fin n → ℕ := fun i => 1 + Nat.floor (2 * T * vecL1 (Jtilde i) / c)
      let Y : Fin n → Fin n → ℝ := fun i k => (T / (c * (N i : ℝ))) * Jtilde i k
      let o : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
      (∑ i : Fin n, N i) < 2 * n ∧
      (∀ i, vecL1 (Y i) < (1 : ℝ) / 2) ∧
      (∀ (i : Fin n) (j : Fin 4),
        let d : Fin n → ℝ := fun k => |Y i k| + (1 - vecL1 (Y i)) * o k
        let w : Fin n → ℝ := fun k =>
          d k + fourHoldF j * ((if k = i then (1 : ℝ) else 0) - o k) + fourHoldH lam j * Y i k
        (∑ k, w k = 1) ∧ (∀ k, 0 < w k)) ∧
      (c / (2 * T)) •
        (∑ i : Fin n, (N i : ℝ) •
          wedgeMat (fun k => (if k = i then (1 : ℝ) else 0) - o k) (Y i)) = Jtilde) ∧
    (∀ (a : ℝ) (w : Fin n → ℝ), 0 < a → (∀ i, 0 < w i) → (∑ i, w i = 1) →
      let g : ℝ → ℝ := fun t => (1 - Real.exp (-t)) + Real.exp (-a) * (Real.exp t - 1)
      g 0 = 0 ∧ g (a / 2) = 1 - Real.exp (-a) ∧ StrictMonoOn g (Set.Icc 0 (a / 2)) ∧
      ∃ t : Fin (n + 1) → ℝ,
        t 0 = 0 ∧ t (Fin.last n) = a / 2 ∧ StrictMono t ∧
        ∀ i : Fin n, g (t i.succ) - g (t i.castSucc) = (1 - Real.exp (-a)) * w i) ∧
    (∀ (a : ℝ) (u : ℝ → Fin n → ℝ), (∀ s, u (a - s) = u s) →
      ∀ s r : ℝ,
        Real.exp ((a - r) - (a - s)) • wedgeMat (u (a - r)) (u (a - s)) =
          -(Real.exp (s - r) • wedgeMat (u s) (u r))) :=
  palindromic_allocation_and_purification_moments_proof hn

/-- Explicit three-block `A → B → C → A` circulation matrix and sharp `√6 / (3 ⌊n/3⌋)`
upper bound on the realizable Frobenius radius. -/
theorem three_block_circulation_upper_bound
    {n : ℕ} (hn : 3 ≤ n) :
    let k : ℕ := n / 3
    (∃ J : Matrix (Fin n) (Fin n) ℝ,
      IsCircMat J ∧
      (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) = 3 * (k : ℝ) ^ 2 ∧
      frobNorm J = Real.sqrt 6 * (k : ℝ)) ∧
    (∀ r_n : ℝ,
      (∀ J : Matrix (Fin n) (Fin n) ℝ, IsCircMat J → frobNorm J < r_n →
        (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) ≤ 1) →
      r_n ≤ Real.sqrt 6 / (3 * (k : ℝ))) :=
  three_block_circulation_upper_bound_proof hn

/-- Exact degree-`N` Bernstein–Handelman generator identity, linear-output expectation
identity, and weak replica-LP duality. -/
theorem bernstein_storage_generator_equivalence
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
      ∑ k : HistGrid n N, ∑ u : U, μ k u * (∑ i, cU u i * histFreq k i) ≤ lam) :=
  bernstein_storage_generator_equivalence_proof hN

/-- Exact one-particle deletion kernel mean preservation, generator intertwining
`L^(N+1) (P φ) = P (L^N φ)`, and finite-alphabet outer-region nesting. -/
theorem deletion_kernel_intertwining_and_nesting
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
          ∑ k : HistGrid n (N + 1), ∑ u : U, μ k u * (∑ i, cU u i * histFreq k i))) :=
  deletion_kernel_intertwining_and_nesting_proof hN

/-- Uniform entrywise positivity implies `ℓ¹` contraction `1 - n ε` on mass-zero vectors,
with geometric block iteration and asymptotic Hausdorff constant. -/
theorem contraction_block_iteration_and_hausdorff_rate :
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
        d ≤ M * beta / (1 - theta))) :=
  contraction_block_iteration_and_hausdorff_rate_proof

/-- Reversible simple triangle `N`-replica generator evaluations for `D`, `D^2`, `D^4`
and exact `1 / (48 √(20 N))` stationary current lower bound. -/
theorem reversible_triangle_sqrtN_lower_bound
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
      1 / (48 * Real.sqrt (20 * (N : ℝ))) ≤ ∑ k, μ k * (r k * D k)) :=
  reversible_triangle_sqrtN_lower_bound_proof hN

/-- Parallel two-channel binomial telescoping identity, exact `C(N, N/2) / (4 · 2^N)`
mean current formula for even `N = 2m`, and open-loop nonpositivity on `[1/4, 1/2]`. -/
theorem parallel_two_channel_binomial_sharpness :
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
      (s - (1 : ℝ) / 4) * (k12 * p1 - k21 * (1 - p1)) ≤ 0) :=
  parallel_two_channel_binomial_sharpness_proof

/-- Exact AM–GM fast-switching turnover cap `1 / (2 + bK + 2 √((1 + b) K))`. -/
theorem fast_switching_amgm_cap
    {b K x y v d e f g J : ℝ}
    (hb : 0 ≤ b) (hK : 0 < K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hsum : x + y + v = 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hd : K * e ≤ d) (hg : 0 ≤ g) (hJ_pos : 0 < J)
    (hJ1 : J = e * y - b * v) (hJ2 : J = f * x - g * y) (hJ3 : J = v - d * x) :
    J ≤ catFastCap b K :=
  fast_switching_amgm_cap_proof hb hK hx hy hv hsum hf0 hf1 he0 he1 hd hg hJ_pos hJ1 hJ2 hJ3

/-- Strong-stroke kernel identities, `h'` and partial-derivative bounds,
weak inequality given active-time conditions, and pointwise combination given `S ≤ Λ`. -/
theorem bellman_envelope_strong_weak_combination :
    (∀ b t δ : ℝ, 0 ≤ b → 0 ≤ t → 0 ≤ δ →
      0 ≤ catQ t ∧ catQ t ≤ 1 ∧ 0 ≤ catC b t ∧ 0 ≤ catL b t ∧
      catL b t ≤ min t 1 ∧ (1 + b) * catL b t ≤ catQ t ∧
      t * Real.exp (-t) ≤ catQ t - catL b t ∧
      catC b (δ + t) = catC b δ + Real.exp (-(1 + b) * δ) * catC b t) ∧
    (∀ b rho y : ℝ, 0 ≤ b → 0 < rho → rho < 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ catHPrime b rho y ∧ catHPrime b rho y < 1 ∧
      catD b y * (1 - catHPrime b rho y) ≤ rho) ∧
    (∀ b t hz : ℝ, 0 ≤ b → 0 ≤ t → 0 ≤ hz → hz ≤ 1 →
      let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
      let Y := hz * (1 - catP b t) + catC b t
      0 ≤ X ∧ Y - X = hz * Real.exp (-t) ∧ 0 ≤ Y - X ∧ Y - X ≤ 1 ∧
      Y ≤ 1 - catL b t ∧ Y ≤ 1) ∧
    (∀ b K rho t x y v hz : ℝ,
      0 ≤ b → 0 < K → 0 < rho → rho < 1 → 0 ≤ t →
      0 ≤ x → 0 ≤ y → 0 ≤ v → x + y + v = 1 →
      0 ≤ hz → hz ≤ 1 →
      let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
      let Y := hz * (1 - catP b t) + catC b t
      let Cb := 1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)
      let Lam := rho + max 1 b * Cb / K
      (t = 0 ∨ (Lam ≤ (1 + t) * Real.exp (-t) ∧ Cb ≤ K * x)) →
      (0 < catD b y → catHPrime b rho y - Y ≤ hz * catL b t) →
      let S := v * (X - b * (1 - Y)) + x * (Y - X)
      let Wwk := v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X
      Wwk ≤ rho + b * x ∧
      (∀ d e f g : ℝ,
        0 ≤ f → f ≤ 1 → 0 ≤ e → e ≤ 1 → K * e ≤ d → 0 ≤ g → S ≤ Lam →
        e * y - b * v + X * (v - (d + f) * x + g * y) +
          Y * (b * v + f * x - (e + g) * y) ≤ Lam + (1 + b) * e * x)) :=
  bellman_envelope_strong_weak_combination_proof

/-- BEP/LSR local detailed-balance identity `f e = d g`, asymptotic sharpness of the
fast-switching cap at mixture weight `√((1 + b) / K)`, and unbounded `Θ(K)` / `Θ(√K)` separation. -/
theorem bep_sharpness_and_unbounded_separation :
    (∀ K R q : ℝ, 0 < K → 0 < R → 0 < q →
      bepF R q * bepE q = bepD K q * bepG K R q) ∧
    (∀ b : ℝ, 0 ≤ b →
      let w : ℝ → ℝ := fun K => Real.sqrt ((1 + b) / K)
      let dbar : ℝ → ℝ := fun K => w K * bepD K 1 + (1 - w K) * bepD K K
      let ebar : ℝ → ℝ := fun K => w K * bepE 1 + (1 - w K) * bepE K
      let fbar : ℝ → ℝ := fun K => w K * bepF K 1 + (1 - w K) * bepF K K
      let gbar : ℝ → ℝ := fun K => w K * bepG K K 1 + (1 - w K) * bepG K K K
      Filter.Tendsto
        (fun k : ℕ =>
          catStatFlux 1 b (dbar ((k : ℝ) + 1)) (ebar ((k : ℝ) + 1))
            (fbar ((k : ℝ) + 1)) (gbar ((k : ℝ) + 1)) /
          catFastCap b ((k : ℝ) + 1))
        Filter.atTop (nhds 1)) ∧
    (∀ (b rho : ℝ) (J_dyn : ℕ → ℝ),
      0 ≤ b → 0 < rho →
      (∃ C0 : ℝ, ∀ k : ℕ, |J_dyn k - rho| ≤ C0 / ((k : ℝ) + 1)) →
      (0 < b →
        Filter.Tendsto
          (fun k : ℕ => J_dyn k / (catFastCap b ((k : ℝ) + 1) * ((k : ℝ) + 1)))
          Filter.atTop (nhds (b * rho))) ∧
      (b = 0 →
        Filter.Tendsto
          (fun k : ℕ => J_dyn k / (catFastCap 0 ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)))
          Filter.atTop (nhds (2 * rho)))) :=
  bep_sharpness_and_unbounded_separation_proof

/-- Jensen convexity/concavity for power-law rates, monotonicity of positive stationary
turnover, and the one-line pointwise Lyapunov upper bound `≤ U`. -/
theorem foley_fast_equals_static_and_lyapunov_cap :
    (∀ {k : ℕ} (α D F0 G0 : ℝ) (w e : Fin k → ℝ),
      0 < α → α < 1 → 0 < D → 0 < F0 → 0 < G0 →
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, 0 < e i) →
      let z := ∑ i, w i * e i
      D * z ^ 2 ≤ ∑ i, w i * (D * (e i) ^ 2) ∧
      G0 * z ^ (α - 1) ≤ ∑ i, w i * (G0 * (e i) ^ (α - 1)) ∧
      ∑ i, w i * (F0 * (e i) ^ α) ≤ F0 * z ^ α) ∧
    (∀ a b d1 d2 e f1 f2 g1 g2 : ℝ,
      0 < a → 0 ≤ b → 0 < e →
      0 < d1 → d1 ≤ d2 → 0 < g1 → g1 ≤ g2 → 0 < f2 → f2 ≤ f1 →
      0 < catStatFlux a b d2 e f2 g2 →
      catStatFlux a b d2 e f2 g2 ≤ catStatFlux a b d1 e f1 g1) ∧
    (∀ a U x y v d f g : ℝ,
      0 < a → 0 < U → U ≤ a →
      0 ≤ x → 0 ≤ y → 0 ≤ v → x + y + v = 1 →
      0 ≤ d → 0 ≤ f → 0 ≤ g → foleyCapU a d f ≤ U →
      let p0 := U / a
      f * x - g * y + p0 * (a * v - (d + f) * x + g * y) =
        U + x * ((1 - p0) * f - p0 * (a + d)) - y * (U + (1 - p0) * g) ∧
      f * x - g * y + p0 * (a * v - (d + f) * x + g * y) ≤ U) :=
  foley_fast_equals_static_and_lyapunov_cap_proof

/-- Exact pointwise thermodynamic entropy production identity and nonnegativity,
fixed-price weak duality for work and turnover, and exact bimolecular CO-oxidation static cap `< 3/25`. -/
theorem thermodynamic_work_second_law_frontier_and_co_static_cap :
    (∀ b x y v d e f g : ℝ,
      0 < b → 0 < x → 0 < y → 0 < v →
      0 < d → 0 < e → 0 < f → 0 < g → f * e = d * g →
      let xp := v - (d + f) * x + g * y
      let yp := b * v + f * x - (e + g) * y
      let vp := -(xp + yp)
      let W_inst := -(Real.log d * xp + Real.log e * yp)
      let J_inst := e * y - b * v
      let S_dot := -(vp * Real.log v + xp * Real.log x + yp * Real.log y)
      let ep :=
        (v - d * x) * Real.log (v / (d * x)) +
        (f * x - g * y) * Real.log ((f * x) / (g * y)) +
        (e * y - b * v) * Real.log ((e * y) / (b * v))
      W_inst - J_inst * Real.log b + S_dot = ep ∧ 0 ≤ ep) ∧
    (∀ (K_JW : Set (ℝ × ℝ)) (w J W lam S_lam : ℝ),
      (J, W) ∈ K_JW → W ≤ w → 0 ≤ lam →
      (∀ p ∈ K_JW, p.1 - lam * p.2 ≤ S_lam) →
      J ≤ lam * w + S_lam) ∧
    (∀ y : ℝ, 0 < y → y < 1 → coStaticFlux y < (3 : ℝ) / 25) :=
  thermodynamic_work_second_law_frontier_and_co_static_cap_proof

/-- Abstract consistency witness for `ConverseNoPumpingInput`. -/
theorem nv_converse_no_pumping_input :
    Nonempty (ConverseNoPumpingInput 2 1 Unit) :=
  nv_converse_no_pumping_input_proof

/-- Abstract consistency witness for `PalindromicSynthesisInput`. -/
theorem nv_palindromic_synthesis_input :
    Nonempty (PalindromicSynthesisInput 3) :=
  nv_palindromic_synthesis_input_proof

/-- Abstract consistency witness for `ReplicaHierarchyInput`. -/
theorem nv_replica_hierarchy_input :
    Nonempty (ReplicaHierarchyInput 2 1) :=
  nv_replica_hierarchy_input_proof

/-- Abstract consistency witness for `CatalysisDynamicsInput`. -/
theorem nv_catalysis_dynamics_input :
    Nonempty CatalysisDynamicsInput :=
  nv_catalysis_dynamics_input_proof

/-- Conditional converse no-pumping characterization, closure convexity, and
relative-interior realization from `ConverseNoPumpingInput`. -/
theorem thm_2_1_and_2_3_converse_no_pumping_and_synthesis
    {n m : ℕ} {U : Type} (inp : ConverseNoPumpingInput n m U) :
    (∀ ℓ : Fin m → ℝ,
      (∀ a ∈ inp.A, vecDot ℓ (a - inp.c0) = 0) ↔
      (∀ u, ∀ v ∈ inp.V,
        vecDot ℓ ((inp.C u).mulVec v) =
          vecDot ℓ inp.c0 * (∑ i, v i) +
            vecDot (inp.H.transpose.mulVec ℓ) ((inp.Q u).mulVec v))) ∧
    Convex ℝ (closure inp.A) ∧
    (∀ (a : Fin m → ℝ) (ε : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ)),
      0 < ε →
      ContinuousOn F {z | ∀ i, |z i - a i| ≤ ε} →
      (∀ z, (∀ i, |z i - a i| ≤ ε) → F z ∈ inp.A ∧ ∀ i, |F z i - z i| ≤ ε) →
      a ∈ inp.A) :=
  thm_2_1_and_2_3_converse_no_pumping_and_synthesis_proof inp

/-- Conditional two-sided fixed-period synthesis radius bounds
`49 c(λ) / (128 T) ≤ r_n ≤ √6 / (3 ⌊n/3⌋)` from `PalindromicSynthesisInput`. -/
theorem thm_3_2_sharp_palindromic_synthesis
    {n : ℕ} (inp : PalindromicSynthesisInput n) :
    let lam := Real.exp (-(inp.T / (16 * (n : ℝ))))
    49 * fourHoldC lam / (128 * inp.T) ≤ inp.r_n ∧
    inp.r_n ≤ Real.sqrt 6 / (3 * ((n / 3 : ℕ) : ℝ)) :=
  thm_3_2_sharp_palindromic_synthesis_proof inp

/-- Conditional outer-region nesting, uniform `O(1/√N)` Hausdorff error bound,
and exact intersection identity `⋂_{N ≥ 1} K_N = K` from `ReplicaHierarchyInput`. -/
theorem thm_4_2_replica_lp_nesting_and_convergence
    {n m : ℕ} (inp : ReplicaHierarchyInput n m) :
    (∀ N : ℕ, 1 ≤ N → inp.K_closed ⊆ inp.K_outer (N + 1) ∧ inp.K_outer (N + 1) ⊆ inp.K_outer N) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ y ∈ inp.K_outer N, ∃ z ∈ inp.K_closed,
      dist y z ≤
        inp.M * (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau) /
          (((n : ℝ) * inp.eps) * Real.sqrt (N : ℝ))) ∧
    (⋂ (N : ℕ) (_ : 1 ≤ N), inp.K_outer N) = inp.K_closed :=
  thm_4_2_replica_lp_nesting_and_convergence_proof inp

/-- Conditional all-waveform Bellman ceiling, unbounded `Θ(K)` / `Θ(√K)` separation
over fast switching, and periodic second-law inequality from `CatalysisDynamicsInput`. -/
theorem thm_5_1_to_6_1_dynamic_catalysis_and_work_frontier
    (inp : CatalysisDynamicsInput) :
    let Cb := 1 + if inp.b = 0 then 2 / inp.rho else min (2 / inp.rho) (1 / inp.b)
    inp.J_per ≤ inp.rho + (1 + inp.b + max 1 inp.b * Cb) / inp.K ∧
    (0 < inp.b →
      Filter.Tendsto
        (fun k : ℕ => inp.J_dyn k / (catFastCap inp.b ((k : ℝ) + 1) * ((k : ℝ) + 1)))
        Filter.atTop (nhds (inp.b * inp.rho))) ∧
    (inp.b = 0 →
      Filter.Tendsto
        (fun k : ℕ => inp.J_dyn k / (catFastCap 0 ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)))
        Filter.atTop (nhds (2 * inp.rho))) ∧
    (0 < inp.b → 0 ≤ inp.W_per - inp.J_per * Real.log inp.b) :=
  thm_5_1_to_6_1_dynamic_catalysis_and_work_frontier_proof inp

end DynamicCatalysis
