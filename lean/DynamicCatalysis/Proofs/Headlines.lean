/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Inputs
public import DynamicCatalysis.Proofs.Section2ConverseDB
public import DynamicCatalysis.Proofs.Section3PalindromicKn
public import DynamicCatalysis.Proofs.Section4ReplicaLP
public import DynamicCatalysis.Proofs.Section5and6Catalysis
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace DynamicCatalysis

theorem nv_converse_no_pumping_input_proof :
    Nonempty (ConverseNoPumpingInput 2 1 Unit) := by
  let Q0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]
  let pi0 : Fin 2 → ℝ := ![(1 : ℝ) / 2, (1 : ℝ) / 2]
  refine ⟨{
    Q := fun _ => Q0
    C := fun _ => 0
    u0 := ()
    pi0 := pi0
    c0 := 0
    H := 0
    V := ⊤
    A := {0}
    hPi0_sum := by simp [pi0, Fin.sum_univ_two]; norm_num
    hPi0_mem := trivial
    hQ_inv := fun _ _ _ => trivial
    hQ_cons := fun _ v => by
      simp [Q0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    hPoisson := by ext i j; simp
    hH_pi0 := by ext i; simp
    hForward := fun a ha _ _ => by
      rw [Set.mem_singleton_iff.mp ha]
      simp [vecDot]
    hPrefixAnnihil := fun _ _ _ _ _ => by
      simp [vecDot, Matrix.mulVec, dotProduct]
    hBlockApprox := fun a b ha hb t _ _ => by
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      refine ⟨0, le_rfl, fun T _ => ⟨0, Set.mem_singleton 0, fun i => by simp⟩⟩
    hBrouwerBox := fun a ε G hε hcont hmaps => by
      let I : Set ℝ := Set.Icc (a 0 - ε) (a 0 + ε)
      let emb : ℝ → Fin 1 → ℝ := fun t _ => t
      have hemb_cont : Continuous emb := continuous_pi fun _ => continuous_id
      have hemb_maps : Set.MapsTo emb I {z | ∀ i, |z i - a i| ≤ ε} := by
        intro t ht i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      let g : ℝ → ℝ := fun t => G (emb t) 0 - t
      have hg_cont : ContinuousOn g I := by
        have h1 : ContinuousOn (fun t => G (emb t)) I :=
          hcont.comp hemb_cont.continuousOn hemb_maps
        exact ((continuous_apply (0 : Fin 1)).comp_continuousOn h1).sub continuousOn_id
      have hlo_mem : a 0 - ε ∈ I := ⟨le_rfl, by linarith⟩
      have hhi_mem : a 0 + ε ∈ I := ⟨by linarith, le_rfl⟩
      have hlo : 0 ≤ g (a 0 - ε) := by
        have hbd := hmaps (emb (a 0 - ε)) (hemb_maps hlo_mem) 0
        have := (abs_le.mp hbd).1
        dsimp only [g]
        linarith
      have hhi : g (a 0 + ε) ≤ 0 := by
        have hbd := hmaps (emb (a 0 + ε)) (hemb_maps hhi_mem) 0
        have := (abs_le.mp hbd).2
        dsimp only [g]
        linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (g (a 0 + ε)) (g (a 0 - ε)) := ⟨hhi, hlo⟩
      rcases intermediate_value_Icc' (by linarith : a 0 - ε ≤ a 0 + ε) hg_cont h0mem with
        ⟨t, htI, hgt⟩
      refine ⟨emb t, hemb_maps htI, ?_⟩
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      dsimp only [g, emb] at hgt ⊢
      linarith
    hc0_mem := Set.mem_singleton 0
  }⟩

theorem nv_palindromic_synthesis_input_proof :
    Nonempty (PalindromicSynthesisInput 3) := by
  have hnd := norm_dest_matrix_and_jtilde_bound_proof (n := 3) (by omega)
  dsimp only at hnd
  rcases hnd with ⟨hPi_pos, hPi_col, _, hDet, _⟩
  set PiMat : Matrix (Fin 3) (Fin 3) ℝ := normDestMat 3 (Real.log (16 * (3 : ℝ)))
  let PiInv : Matrix (Fin 3) (Fin 3) ℝ := PiMat⁻¹
  have hL : PiInv * PiMat = 1 := Matrix.nonsing_inv_mul PiMat hDet
  have hR : PiMat * PiInv = 1 := Matrix.mul_nonsing_inv PiMat hDet
  let Rset : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    {J | IsCircMat J ∧ (∑ i : Fin 3, ∑ j : Fin 3, if i < j then |J i j| else 0) ≤ 1}
  have hPi_colL1 : ∀ j, colL1 PiMat j = 1 := by
    intro j
    calc colL1 PiMat j = ∑ i, PiMat i j :=
          Finset.sum_congr rfl fun i _ => abs_of_pos (hPi_pos i j)
      _ = 1 := hPi_col j
  have hcirc3_rel : ∀ J : Matrix (Fin 3) (Fin 3) ℝ, IsCircMat J →
      (∑ i : Fin 3, ∑ j : Fin 3, if i < j then |J i j| else 0) = 3 * |J 0 1| ∧
      frobNorm J = Real.sqrt 6 * |J 0 1| := by
    intro J hJ
    have h00 : J 0 0 = 0 := by linarith [hJ.1 0 0]
    have h11 : J 1 1 = 0 := by linarith [hJ.1 1 1]
    have h22 : J 2 2 = 0 := by linarith [hJ.1 2 2]
    have h10 : J 1 0 = -J 0 1 := hJ.1 0 1
    have h20 : J 2 0 = -J 0 2 := hJ.1 0 2
    have h21 : J 2 1 = -J 1 2 := hJ.1 1 2
    have hr0 : J 0 0 + J 0 1 + J 0 2 = 0 := by simpa [Fin.sum_univ_three] using hJ.2 0
    have hr1 : J 1 0 + J 1 1 + J 1 2 = 0 := by simpa [Fin.sum_univ_three] using hJ.2 1
    have h02 : J 0 2 = -J 0 1 := by linarith
    have h12 : J 1 2 = J 0 1 := by linarith
    refine ⟨?_, ?_⟩
    · simp only [Fin.sum_univ_three]
      have hlt : (0 : Fin 3) < 1 ∧ (0 : Fin 3) < 2 ∧ (1 : Fin 3) < 2 := by decide
      have hnlt : ¬(0 : Fin 3) < 0 ∧ ¬(1 : Fin 3) < 0 ∧ ¬(1 : Fin 3) < 1 ∧
          ¬(2 : Fin 3) < 0 ∧ ¬(2 : Fin 3) < 1 ∧ ¬(2 : Fin 3) < 2 := by decide
      simp only [hlt.1, hlt.2.1, hlt.2.2, hnlt.1, hnlt.2.1, hnlt.2.2.1, hnlt.2.2.2.1,
        hnlt.2.2.2.2.1, hnlt.2.2.2.2.2, ite_true, ite_false, h02, h12, abs_neg]
      ring
    · have hsq : frobNormSq J = 6 * |J 0 1| ^ 2 := by
        simp only [frobNormSq, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21, h02, h12, sq_abs]
        ring
      rw [frobNorm, hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_sq (abs_nonneg _)]
  refine ⟨{
    hn := by omega
    T := 1
    hT := by norm_num
    PiInv := PiInv
    hPiInv_left := hL
    hPiInv_right := hR
    realizable := Rset
    r_n := Real.sqrt 6 / 3
    hLowerBridge := fun J hJ hlt => by
      refine ⟨hJ, ?_⟩
      set Jtilde := PiInv * J * PiInv.transpose
      have hJeq : J = PiMat * Jtilde * PiMat.transpose := by
        dsimp only [Jtilde]
        calc J = 1 * J * (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose := by simp
          _ = (PiMat * PiInv) * J * (PiMat * PiInv).transpose := by rw [hR]
          _ = (PiMat * PiInv) * J * (PiInv.transpose * PiMat.transpose) := by
              rw [Matrix.transpose_mul]
          _ = PiMat * (PiInv * J * PiInv.transpose) * PiMat.transpose := by
              simp only [Matrix.mul_assoc]
      have hmul_le : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
          (∀ j, colL1 A j ≤ 1) → matEntryL1 (A * B) ≤ matEntryL1 B := by
        intro A B hA
        calc matEntryL1 (A * B)
            = ∑ k, ∑ i, |∑ j, A i j * B j k| := by
                rw [matEntryL1, Finset.sum_comm]
                rfl
          _ ≤ ∑ k, ∑ i, ∑ j, |A i j * B j k| :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
                  Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, ∑ j, colL1 A j * |B j k| := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [colL1, abs_mul, Finset.sum_mul]
          _ ≤ ∑ k, ∑ j, 1 * |B j k| :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_right (hA j) (abs_nonneg _)
          _ = matEntryL1 B := by
                simp only [one_mul]
                rw [matEntryL1, Finset.sum_comm]
      have hL1_le : matEntryL1 J ≤ matEntryL1 Jtilde := by
        rw [hJeq]
        have h1 : matEntryL1 (PiMat * Jtilde * PiMat.transpose) ≤
            matEntryL1 (PiMat * Jtilde) := by
          have htr : matEntryL1 (PiMat * Jtilde * PiMat.transpose) =
              matEntryL1 (PiMat * (PiMat * Jtilde).transpose) := by
            have := congrArg matEntryL1 (Matrix.transpose_mul (PiMat * Jtilde) PiMat.transpose)
            rw [Matrix.transpose_transpose] at this
            have hte : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, matEntryL1 M.transpose = matEntryL1 M :=
              fun M => by simp only [matEntryL1, Matrix.transpose_apply]; exact Finset.sum_comm
            rw [← hte (PiMat * Jtilde * PiMat.transpose), this]
          rw [htr]
          have hstep := hmul_le PiMat (PiMat * Jtilde).transpose (fun j => le_of_eq (hPi_colL1 j))
          have hte : matEntryL1 (PiMat * Jtilde).transpose = matEntryL1 (PiMat * Jtilde) := by
            simp only [matEntryL1, Matrix.transpose_apply]; exact Finset.sum_comm
          rwa [hte] at hstep
        exact h1.trans (hmul_le PiMat Jtilde (fun j => le_of_eq (hPi_colL1 j)))
      have hc_le : fourHoldC (Real.exp (-((1 : ℝ) / (16 * (3 : ℝ))))) ≤ (1 : ℝ) / 3 := by
        set lam := Real.exp (-((1 : ℝ) / (16 * (3 : ℝ))))
        have hlam_pos : 0 < lam := Real.exp_pos _
        have hlam_lt1 : lam < 1 :=
          Real.exp_lt_one_iff.mpr (by norm_num : -((1 : ℝ) / (16 * (3 : ℝ))) < 0)
        dsimp only [fourHoldC]
        rw [div_le_div_iff₀ (by positivity : 0 < 1 + lam + lam ^ 2) (by norm_num : (0 : ℝ) < 3)]
        have hlam_gt : (1 : ℝ) / 2 < lam := by
          have h1 : (1 : ℝ) - (1 : ℝ) / 48 ≤ Real.exp (-((1 : ℝ) / 48)) := by
            have := Real.add_one_le_exp (-((1 : ℝ) / 48))
            linarith
          have hlam_eq : lam = Real.exp (-((1 : ℝ) / 48)) := by
            dsimp only [lam]; norm_num
          rw [hlam_eq]
          linarith
        nlinarith
      have hupper_le : (∑ i : Fin 3, ∑ j : Fin 3, if i < j then |J i j| else 0) ≤ matEntryL1 J := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _
      have hlt' : matEntryL1 Jtilde < (1 : ℝ) / 2 := by
        have : fourHoldC (Real.exp (-((1 : ℝ) / (16 * (3 : ℝ))))) * (3 : ℝ) / (2 * 1) ≤ (1 : ℝ) / 2 := by
          linarith
        linarith
      linarith
    hUpperBridge := fun J hJ => hJ
    hBallSubset := fun J hJ hfrob => by
      refine ⟨hJ, ?_⟩
      rcases hcirc3_rel J hJ with ⟨hU, hF⟩
      rw [hU]
      rw [hF] at hfrob
      have hsqrt6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      have hlt : |J 0 1| < (1 : ℝ) / 3 := by nlinarith
      linarith
    hBallSup := fun ρ hρ => by
      have h3 := (three_block_circulation_upper_bound_proof (n := 3) (by omega)).2 ρ
        (fun J hJ hf => (hρ J hJ hf).2)
      simpa using h3
  }⟩

theorem nv_replica_hierarchy_input_proof :
    Nonempty (ReplicaHierarchyInput 2 1) := by
  refine ⟨{
    hn := by omega
    K_closed := {0}
    hCompact := isCompact_singleton
    K_outer := fun _ => {0}
    M := 1
    R := 1
    tau := 1
    eps := (1 : ℝ) / 4
    hM := by norm_num
    hR := by norm_num
    hTau := by norm_num
    hEps_pos := by norm_num
    hEps_lt := by norm_num
    hIncl := fun _ _ => Set.Subset.rfl
    hNest := fun _ _ => Set.Subset.rfl
    hBlockError := fun N _ y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      refine ⟨fun _ => 0, fun _ => 0, 0, fun _ => Set.mem_singleton 0, le_rfl, by norm_num,
        fun _ => le_rfl, fun _ => ?_, fun _ _ => by simp⟩
      have hsq : 0 ≤ Real.sqrt (2 * (2 : ℝ) * 1 * 1 / (N : ℝ)) := Real.sqrt_nonneg _
      nlinarith
  }⟩

theorem nv_catalysis_dynamics_input_proof :
    Nonempty CatalysisDynamicsInput := by
  refine ⟨{
    b := 1
    K := 10
    rho := (1 : ℝ) / 4
    J_per := (1 : ℝ) / 4
    mean_ex := 0
    W_per := 1
    sigma_per := 1
    J_dyn := fun _ => (1 : ℝ) / 4
    hb := by norm_num
    hK := by norm_num
    hrho_pos := by norm_num
    hrho_lt := by norm_num
    hJ_nonneg := by norm_num
    hMeanEx_nonneg := le_rfl
    hMeanEx_le := by norm_num
    hBellmanAvg := by norm_num
    hTwoStrokeAsymp := ⟨0, fun _ => by simp⟩
    hSigma_nonneg := by norm_num
    hWorkBalance := fun _ => by simp
  }⟩

theorem thm_2_1_and_2_3_converse_no_pumping_and_synthesis_proof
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
      a ∈ inp.A) := by
  have hpoiss := (poisson_residual_no_pumping_equivalence_proof
    inp.Q inp.C inp.u0 inp.pi0 inp.c0 inp.H inp.V inp.hPoisson
    (fun k => Nat.rec (Submodule.span ℝ {inp.pi0})
      (fun _ prev => prev ⊔ ⨆ u : U, Submodule.map (Matrix.mulVecLin (inp.Q u)) prev) k)
    rfl (fun _ => rfl)).2.1
  have hconv := convex_closure_from_block_approximation_proof inp.A inp.hBlockApprox
  refine ⟨fun ℓ => ?_, hconv.1, ?_⟩
  · rw [← hpoiss ℓ]
    exact ⟨fun h => inp.hPrefixAnnihil ℓ h, fun h a ha => inp.hForward a ha ℓ h⟩
  · intro a ε F hε hFcont hF
    let B : Set (Fin m → ℝ) := {z | ∀ i, |z i - a i| ≤ ε}
    let G : (Fin m → ℝ) → (Fin m → ℝ) := fun z i => z i + a i - F z i
    have hGcont : ContinuousOn G B := by
      refine continuousOn_pi.mpr fun i => ?_
      have h1 : ContinuousOn (fun z : Fin m → ℝ => z i) B := (continuous_apply i).continuousOn
      have h2 : ContinuousOn (fun _ : Fin m → ℝ => a i) B := continuousOn_const
      have h3 : ContinuousOn (fun z : Fin m → ℝ => F z i) B :=
        (continuous_apply i).comp_continuousOn hFcont
      exact (h1.add h2).sub h3
    have hbal := hconv.2 a ε F hε (fun z hz => (hF z hz).2)
    rcases inp.hBrouwerBox a ε G hε hGcont hbal.1 with ⟨z, hzB, hzfix⟩
    have hFza : F z = a := (hbal.2 z).mp hzfix
    rw [← hFza]
    exact (hF z hzB).1

theorem thm_3_2_sharp_palindromic_synthesis_proof
    {n : ℕ} (inp : PalindromicSynthesisInput n) :
    let lam := Real.exp (-(inp.T / (16 * (n : ℝ))))
    49 * fourHoldC lam / (128 * inp.T) ≤ inp.r_n ∧
    inp.r_n ≤ Real.sqrt 6 / (3 * ((n / 3 : ℕ) : ℝ)) := by
  dsimp only
  set lam := Real.exp (-(inp.T / (16 * (n : ℝ))))
  have hnd := (norm_dest_matrix_and_jtilde_bound_proof inp.hn).2.2.2.2
    inp.PiInv inp.hPiInv_left inp.hPiInv_right
  have hc_pos : 0 < fourHoldC lam := by
    have hlam_pos : 0 < lam := Real.exp_pos _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := inp.hn; omega : 0 < n)
    have hlam_lt : lam < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos inp.hT (by positivity)))
    exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  refine ⟨?_, ?_⟩
  · apply inp.hBallSup
    intro J hJ hfrob
    have hJtilde := (hnd.2 J hJ).2.2.2 (fourHoldC lam) inp.T hc_pos inp.hT hfrob
    exact inp.hLowerBridge J hJ hJtilde
  · exact (three_block_circulation_upper_bound_proof inp.hn).2 inp.r_n
      (fun J hJ hf => (inp.hUpperBridge J (inp.hBallSubset J hJ hf)).2)

theorem thm_4_2_replica_lp_nesting_and_convergence_proof
    {n m : ℕ} (inp : ReplicaHierarchyInput n m) :
    (∀ N : ℕ, 1 ≤ N → inp.K_closed ⊆ inp.K_outer (N + 1) ∧ inp.K_outer (N + 1) ⊆ inp.K_outer N) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ y ∈ inp.K_outer N, ∃ z ∈ inp.K_closed,
      dist y z ≤
        inp.M * (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau) /
          (((n : ℝ) * inp.eps) * Real.sqrt (N : ℝ))) ∧
    (⋂ (N : ℕ) (_ : 1 ≤ N), inp.K_outer N) = inp.K_closed := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := inp.hn; omega : 0 < n)
  have hneps_pos : 0 < (n : ℝ) * inp.eps := mul_pos hn_pos inp.hEps_pos
  have htheta_nn : 0 ≤ 1 - (n : ℝ) * inp.eps := by linarith [inp.hEps_lt]
  have htheta_lt : 1 - (n : ℝ) * inp.eps < 1 := by linarith
  have hdist : ∀ N : ℕ, 1 ≤ N → ∀ y ∈ inp.K_outer N, ∃ z ∈ inp.K_closed,
      dist y z ≤
        inp.M * (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau) /
          (((n : ℝ) * inp.eps) * Real.sqrt (N : ℝ)) := by
    intro N hN y hy
    rcases inp.hBlockError N hN y hy with ⟨z, e, Cper, hzK, hCper, he0, _, hestep, hdistk⟩
    set theta : ℝ := 1 - (n : ℝ) * inp.eps
    set beta : ℝ := (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau / (N : ℝ))
    have hbeta_nn : 0 ≤ beta :=
      mul_nonneg (by positivity [inp.hR, inp.hTau]) (Real.sqrt_nonneg _)
    have he_bd : ∀ k : ℕ, e k ≤ 2 * theta ^ k + beta / (1 - theta) :=
      ((contraction_block_iteration_and_hausdorff_rate_proof).2 theta beta e
        htheta_nn htheta_lt hbeta_nn he0 hestep).1
    rcases inp.hCompact.tendsto_subseq hzK with ⟨zstar, hzstarK, φ, hφmono, hφtend⟩
    refine ⟨zstar, hzstarK, ?_⟩
    have hlim_lhs : Filter.Tendsto (fun k : ℕ => dist y (z (φ k))) Filter.atTop (nhds (dist y zstar)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hφtend
    have hφ_atTop : Filter.Tendsto φ Filter.atTop Filter.atTop := hφmono.tendsto_atTop
    have hpow : Filter.Tendsto (fun k : ℕ => theta ^ (φ k)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one htheta_nn htheta_lt).comp hφ_atTop
    have hinv : Filter.Tendsto (fun k : ℕ => Cper / (φ k : ℝ)) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun k : ℕ => ((φ k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ_atTop)
      simpa [div_eq_mul_inv] using hnat.const_mul Cper
    have hlim_rhs : Filter.Tendsto
        (fun k : ℕ => inp.M * (2 * theta ^ (φ k) + beta / (1 - theta)) + Cper / (φ k : ℝ))
        Filter.atTop (nhds (inp.M * (beta / (1 - theta)))) := by
      have h1 := ((hpow.const_mul 2).add (tendsto_const_nhds (x := beta / (1 - theta)))).const_mul inp.M
      have h2 := h1.add hinv
      simpa using h2
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        dist y (z (φ k)) ≤ inp.M * (2 * theta ^ (φ k) + beta / (1 - theta)) + Cper / (φ k : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hφk : 1 ≤ φ k := le_trans hk (hφmono.id_le k)
      calc dist y (z (φ k))
          ≤ inp.M * e (φ k) + Cper / (φ k : ℝ) := hdistk (φ k) hφk
        _ ≤ inp.M * (2 * theta ^ (φ k) + beta / (1 - theta)) + Cper / (φ k : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left (he_bd (φ k)) (le_of_lt inp.hM)]
    have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
    have hsimp : inp.M * (beta / (1 - theta)) =
        inp.M * (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau) /
          (((n : ℝ) * inp.eps) * Real.sqrt (N : ℝ)) := by
      dsimp only [beta, theta]
      have h1t : 1 - (1 - (n : ℝ) * inp.eps) = (n : ℝ) * inp.eps := by ring
      rw [h1t, Real.sqrt_div (by positivity [inp.hR, inp.hTau])]
      ring
    rwa [hsimp] at hle
  refine ⟨fun N hN => ⟨inp.hIncl (N + 1) (by omega), inp.hNest N hN⟩, hdist, ?_⟩
  apply Set.Subset.antisymm
  · intro y hy
    have hcl : y ∈ closure inp.K_closed := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set C : ℝ := inp.M * (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau) /
        ((n : ℝ) * inp.eps)
      have hC_nn : 0 ≤ C := div_nonneg
        (mul_nonneg (mul_nonneg (le_of_lt inp.hM) (by positivity [inp.hR, inp.hTau]))
          (Real.sqrt_nonneg _))
        (le_of_lt hneps_pos)
      let N : ℕ := max 1 (Nat.floor ((C / ε + 1) ^ 2) + 1)
      have hN1 : 1 ≤ N := le_max_left _ _
      have hyN : y ∈ inp.K_outer N := by
        simp only [Set.mem_iInter] at hy
        exact hy N hN1
      rcases hdist N hN1 y hyN with ⟨z, hzK, hdz⟩
      refine ⟨z, hzK, lt_of_le_of_lt hdz ?_⟩
      have hN_gt : (C / ε + 1) ^ 2 < (N : ℝ) := by
        have h1 : (Nat.floor ((C / ε + 1) ^ 2) + 1 : ℕ) ≤ N := le_max_right _ _
        have h2 : ((Nat.floor ((C / ε + 1) ^ 2) : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h1
        linarith [Nat.lt_floor_add_one ((C / ε + 1) ^ 2)]
      have hsqrt_gt : C / ε + 1 < Real.sqrt (N : ℝ) := by
        have hpos : 0 ≤ C / ε + 1 := by positivity
        rw [← Real.sqrt_sq hpos]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := by linarith [div_nonneg hC_nn (le_of_lt hε)]
      have heq : inp.M * (1 + 2 * inp.R * inp.tau) * Real.sqrt (2 * (n : ℝ) * inp.R * inp.tau) /
          (((n : ℝ) * inp.eps) * Real.sqrt (N : ℝ)) = C / Real.sqrt (N : ℝ) := by
        dsimp only [C]; ring
      rw [heq, div_lt_iff₀ hsqrt_pos]
      have hC_lt : C < ε * (C / ε + 1) := by
        have : ε * (C / ε + 1) = C + ε := by field_simp [ne_of_gt hε]
        linarith
      nlinarith
    rwa [inp.hCompact.isClosed.closure_eq] at hcl
  · intro y hy
    simp only [Set.mem_iInter]
    intro N hN
    exact inp.hIncl N hN hy

theorem thm_5_1_to_6_1_dynamic_catalysis_and_work_frontier_proof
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
    (0 < inp.b → 0 ≤ inp.W_per - inp.J_per * Real.log inp.b) := by
  dsimp only
  have hsep := (bep_sharpness_and_unbounded_separation_proof).2.2
    inp.b inp.rho inp.J_dyn inp.hb inp.hrho_pos inp.hTwoStrokeAsymp
  refine ⟨?_, hsep.1, hsep.2, fun hb => ?_⟩
  · have h1 := inp.hBellmanAvg
    have h2 : (1 + inp.b) * inp.mean_ex ≤ (1 + inp.b) * (1 / inp.K) :=
      mul_le_mul_of_nonneg_left inp.hMeanEx_le (by linarith [inp.hb])
    have heq :
        (inp.rho +
            max 1 inp.b * (1 + if inp.b = 0 then 2 / inp.rho else min (2 / inp.rho) (1 / inp.b)) /
              inp.K) +
          (1 + inp.b) * (1 / inp.K) =
        inp.rho +
          (1 + inp.b +
            max 1 inp.b * (1 + if inp.b = 0 then 2 / inp.rho else min (2 / inp.rho) (1 / inp.b))) /
          inp.K := by
      ring
    linarith
  · rw [inp.hWorkBalance hb]
    exact inp.hSigma_nonneg

end DynamicCatalysis
