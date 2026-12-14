/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Core
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Explicit External Input Records for Conditional Headline Applications

Each record isolates the continuous-time ODE, Brouwer fixed-point, stochastic
martingale, or periodic-integration assumptions supplied from outside the
pure-Mathlib core, keeping the formal interface boundary explicit and
non-circular.
-/

@[expose] public section

namespace DynamicCatalysis

/-- Explicit external-input package for the converse no-pumping affine-hull
characterization and Brouwer relative-interior synthesis. -/
structure ConverseNoPumpingInput (n m : ℕ) (U : Type) where
  Q : U → Matrix (Fin n) (Fin n) ℝ
  C : U → Matrix (Fin m) (Fin n) ℝ
  u0 : U
  pi0 : Fin n → ℝ
  c0 : Fin m → ℝ
  H : Matrix (Fin m) (Fin n) ℝ
  V : Submodule ℝ (Fin n → ℝ)
  A : Set (Fin m → ℝ)
  hPi0_sum : ∑ i, pi0 i = 1
  hPi0_mem : pi0 ∈ V
  hQ_inv : ∀ u, ∀ v ∈ V, (Q u).mulVec v ∈ V
  hQ_cons : ∀ u, ∀ v, ∑ i, ((Q u).mulVec v) i = 0
  hPoisson : H * Q u0 = C u0 - Matrix.of (fun i _ => c0 i)
  hH_pi0 : H.mulVec pi0 = 0
  hForward : ∀ a ∈ A, ∀ ℓ : Fin m → ℝ,
    (∀ u, ∀ v ∈ V,
      vecDot ℓ ((C u - Matrix.of (fun i _ => c0 i) - H * Q u).mulVec v) = 0) →
    vecDot ℓ (a - c0) = 0
  hPrefixAnnihil : ∀ ℓ : Fin m → ℝ,
    (∀ a ∈ A, vecDot ℓ (a - c0) = 0) →
    ∀ u, ∀ v ∈ V,
      vecDot ℓ ((C u - Matrix.of (fun i _ => c0 i) - H * Q u).mulVec v) = 0
  hBlockApprox : ∀ a b : Fin m → ℝ, a ∈ A → b ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ T : ℝ, 0 < T →
      ∃ x ∈ A, ∀ i, |x i - ((1 - t) * a i + t * b i)| ≤ C0 / T
  hBrouwerBox : ∀ (a : Fin m → ℝ) (ε : ℝ) (G : (Fin m → ℝ) → (Fin m → ℝ)),
    0 < ε →
    ContinuousOn G {z | ∀ i, |z i - a i| ≤ ε} →
    (∀ z, (∀ i, |z i - a i| ≤ ε) → ∀ i, |G z i - a i| ≤ ε) →
    ∃ z, (∀ i, |z i - a i| ≤ ε) ∧ G z = z
  hc0_mem : c0 ∈ A

/-- Explicit external-input package for fixed-period palindromic circulation
synthesis on the complete graph `K_n`. -/
structure PalindromicSynthesisInput (n : ℕ) where
  hn : 3 ≤ n
  T : ℝ
  hT : 0 < T
  PiInv : Matrix (Fin n) (Fin n) ℝ
  hPiInv_left : PiInv * normDestMat n (Real.log (16 * (n : ℝ))) = 1
  hPiInv_right : normDestMat n (Real.log (16 * (n : ℝ))) * PiInv = 1
  realizable : Set (Matrix (Fin n) (Fin n) ℝ)
  r_n : ℝ
  hLowerBridge : ∀ J : Matrix (Fin n) (Fin n) ℝ, IsCircMat J →
    matEntryL1 (PiInv * J * PiInv.transpose) <
      fourHoldC (Real.exp (-(T / (16 * (n : ℝ))))) * (n : ℝ) / (2 * T) →
    J ∈ realizable
  hUpperBridge : ∀ J ∈ realizable, IsCircMat J ∧
    (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) ≤ 1
  hBallSubset : ∀ J : Matrix (Fin n) (Fin n) ℝ, IsCircMat J → frobNorm J < r_n →
    J ∈ realizable
  hBallSup : ∀ ρ : ℝ,
    (∀ J : Matrix (Fin n) (Fin n) ℝ, IsCircMat J → frobNorm J < ρ → J ∈ realizable) →
    ρ ≤ r_n

/-- Explicit external-input package for the `N`-replica LP outer hierarchy and
uniform `O(1/√N)` Hausdorff convergence. -/
structure ReplicaHierarchyInput (n m : ℕ) where
  hn : 2 ≤ n
  K_closed : Set (Fin m → ℝ)
  hCompact : IsCompact K_closed
  K_outer : ℕ → Set (Fin m → ℝ)
  M : ℝ
  R : ℝ
  tau : ℝ
  eps : ℝ
  hM : 0 < M
  hR : 0 < R
  hTau : 0 < tau
  hEps_pos : 0 < eps
  hEps_lt : (n : ℝ) * eps < 1
  hIncl : ∀ N : ℕ, 1 ≤ N → K_closed ⊆ K_outer N
  hNest : ∀ N : ℕ, 1 ≤ N → K_outer (N + 1) ⊆ K_outer N
  hBlockError : ∀ N : ℕ, 1 ≤ N → ∀ y ∈ K_outer N,
    ∃ z : ℕ → Fin m → ℝ, ∃ e : ℕ → ℝ, ∃ Cper : ℝ,
      (∀ k, z k ∈ K_closed) ∧
      0 ≤ Cper ∧
      e 0 ≤ 2 ∧
      (∀ k, 0 ≤ e k) ∧
      (∀ k, e (k + 1) ≤ (1 - (n : ℝ) * eps) * e k +
        (1 + 2 * R * tau) * Real.sqrt (2 * (n : ℝ) * R * tau / (N : ℝ))) ∧
      (∀ k : ℕ, 1 ≤ k → dist y (z k) ≤ M * e k + Cper / (k : ℝ))

/-- Explicit external-input package for periodic catalytic turnover, Bellman
envelope integration, two-stroke asymptotics, and thermodynamic work. -/
structure CatalysisDynamicsInput where
  b : ℝ
  K : ℝ
  rho : ℝ
  J_per : ℝ
  mean_ex : ℝ
  W_per : ℝ
  sigma_per : ℝ
  J_dyn : ℕ → ℝ
  hb : 0 ≤ b
  hK : 0 < K
  hrho_pos : 0 < rho
  hrho_lt : rho < 1 / (1 + b)
  hJ_nonneg : 0 ≤ J_per
  hMeanEx_nonneg : 0 ≤ mean_ex
  hMeanEx_le : mean_ex ≤ 1 / K
  hBellmanAvg :
    J_per ≤
      (rho + max 1 b * (1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)) / K) +
      (1 + b) * mean_ex
  hTwoStrokeAsymp : ∃ C0 : ℝ, ∀ k : ℕ, |J_dyn k - rho| ≤ C0 / ((k : ℝ) + 1)
  hSigma_nonneg : 0 ≤ sigma_per
  hWorkBalance : 0 < b → W_per - J_per * Real.log b = sigma_per

end DynamicCatalysis
