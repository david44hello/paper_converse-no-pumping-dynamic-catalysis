/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Core
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace DynamicCatalysis

private lemma vecL1_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecL1 v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma vecL1_eq_zero {n : ℕ} {v : Fin n → ℝ} (h : vecL1 v = 0) : v = 0 := by
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (v j))).mp h i (Finset.mem_univ i)
  exact abs_eq_zero.mp hi

private lemma vecL1_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hA : ∀ j, colL1 A j ≤ c) (v : Fin n → ℝ) :
    vecL1 (A.mulVec v) ≤ c * vecL1 v := by
  calc vecL1 (A.mulVec v)
      = ∑ i, |∑ j, A i j * v j| := rfl
    _ ≤ ∑ i, ∑ j, |A i j * v j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, colL1 A j * |v j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [colL1, abs_mul, Finset.sum_mul]
    _ ≤ ∑ j, c * |v j| := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA j) (abs_nonneg _)
    _ = c * vecL1 v := by rw [← Finset.mul_sum]; rfl

private lemma matEntryL1_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hA : ∀ j, colL1 A j ≤ c) :
    matEntryL1 (A * B) ≤ c * matEntryL1 B := by
  have hcol : ∀ k, colL1 (A * B) k ≤ c * colL1 B k := by
    intro k
    simpa [colL1, vecL1, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      vecL1_mulVec_le A c hA (fun j => B j k)
  calc matEntryL1 (A * B)
      = ∑ k, colL1 (A * B) k := by rw [matEntryL1, Finset.sum_comm]; rfl
    _ ≤ ∑ k, c * colL1 B k := Finset.sum_le_sum fun k _ => hcol k
    _ = c * matEntryL1 B := by
        rw [← Finset.mul_sum, matEntryL1, Finset.sum_comm]; rfl

private lemma matEntryL1_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matEntryL1 A.transpose = matEntryL1 A := by
  simp only [matEntryL1, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma matEntryL1_le_n_frobNorm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    matEntryL1 J ≤ (n : ℝ) * frobNorm J := by
  have hcs : (matEntryL1 J) ^ 2 ≤ ((n : ℝ) * frobNorm J) ^ 2 := by
    let f : Fin n × Fin n → ℝ := fun p => |J p.1 p.2|
    let g : Fin n × Fin n → ℝ := fun _ => 1
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) f g
    have hLHS : ∑ p : Fin n × Fin n, f p * g p = matEntryL1 J := by
      simp [f, g, matEntryL1, Fintype.sum_prod_type]
    have hR1 : ∑ p : Fin n × Fin n, f p ^ 2 = frobNormSq J := by
      simp [f, frobNormSq, Fintype.sum_prod_type]
    have hR2 : ∑ p : Fin n × Fin n, g p ^ 2 = (n : ℝ) ^ 2 := by
      simp [g, sq]
    rw [hLHS, hR1, hR2] at h1
    have hfsq : 0 ≤ frobNormSq J :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, frobNorm, Real.sq_sqrt hfsq]
    linarith
  have hnn : 0 ≤ (n : ℝ) * frobNorm J := mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (matEntryL1 J - (n : ℝ) * frobNorm J)]

theorem norm_dest_matrix_and_jtilde_bound_proof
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
          matEntryL1 Jtilde < c * (n : ℝ) / (2 * T)))) := by
  dsimp only
  set κ : ℝ := Real.log (16 * (n : ℝ))
  set PiMat : Matrix (Fin n) (Fin n) ℝ := normDestMat n κ
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h16n_pos : (0 : ℝ) < 16 * (n : ℝ) := by linarith
  have hκ_pos : 0 < κ := Real.log_pos (by linarith : (1 : ℝ) < 16 * (n : ℝ))
  have hZ_pos : ∀ j : Fin n, 0 < ∑ r : Fin n, normDestWeight n κ ((j : ℕ) + 1 : ℝ) r := by
    intro j
    exact lt_of_lt_of_le (Real.exp_pos _)
      (Finset.single_le_sum (f := fun r : Fin n => normDestWeight n κ ((j : ℕ) + 1 : ℝ) r)
        (fun r _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ j))
  have hPi_pos : ∀ i j, 0 < PiMat i j := fun i j =>
    div_pos (Real.exp_pos _) (hZ_pos j)
  have hPi_col : ∀ j, ∑ i, PiMat i j = 1 := by
    intro j
    simp only [PiMat, normDestMat, Matrix.of_apply, normDestPi, ← Finset.sum_div]
    exact div_self (ne_of_gt (hZ_pos j))
  have hOff_le : ∀ i j : Fin n, i ≠ j → PiMat i j ≤ 1 / (16 * (n : ℝ)) := by
    intro i j hij
    have hZ_ge : normDestWeight n κ ((j : ℕ) + 1 : ℝ) j ≤
        ∑ r : Fin n, normDestWeight n κ ((j : ℕ) + 1 : ℝ) r :=
      Finset.single_le_sum (f := fun r : Fin n => normDestWeight n κ ((j : ℕ) + 1 : ℝ) r)
        (fun r _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ j)
    have hdiff_sq : (1 : ℝ) ≤ (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 := by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have heq : (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 =
          |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ 2 := by
        rw [sq_abs]; ring
      rw [heq]; nlinarith
    have hratio : normDestWeight n κ ((j : ℕ) + 1 : ℝ) i /
        normDestWeight n κ ((j : ℕ) + 1 : ℝ) j ≤ 1 / (16 * (n : ℝ)) := by
      simp only [normDestWeight, ← Real.exp_sub]
      have hexp : κ * (2 * ((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) - ((i : ℕ) + 1 : ℝ) ^ 2) -
          κ * (2 * ((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ) ^ 2) =
          -κ * (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 := by ring
      rw [hexp]
      calc Real.exp (-κ * (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2)
          ≤ Real.exp (-κ) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp κ)⁻¹ := Real.exp_neg κ
        _ = 1 / (16 * (n : ℝ)) := by rw [Real.exp_log h16n_pos, one_div]
    calc PiMat i j
        = normDestWeight n κ ((j : ℕ) + 1 : ℝ) i /
            ∑ r, normDestWeight n κ ((j : ℕ) + 1 : ℝ) r := rfl
      _ ≤ normDestWeight n κ ((j : ℕ) + 1 : ℝ) i /
            normDestWeight n κ ((j : ℕ) + 1 : ℝ) j :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (Real.exp_pos _) hZ_ge
      _ ≤ 1 / (16 * (n : ℝ)) := hratio
  have hColDiff : ∀ j : Fin n,
      colL1 (PiMat - 1) j ≤ 2 * ((n : ℝ) - 1) / (16 * (n : ℝ)) ∧ colL1 (PiMat - 1) j < (1 : ℝ) / 8 := by
    intro j
    have hsplit : colL1 (PiMat - 1) j = 2 * ∑ i ∈ Finset.univ.erase j, PiMat i j := by
      simp only [colL1, Matrix.sub_apply, Matrix.one_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [ite_true]
      have hrest : ∑ i ∈ Finset.univ.erase j, |PiMat i j - if i = j then 1 else 0| =
          ∑ i ∈ Finset.univ.erase j, PiMat i j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [hij, abs_of_pos (hPi_pos i j)]
      have hdiag : PiMat j j - 1 = -(∑ i ∈ Finset.univ.erase j, PiMat i j) := by
        have hc := hPi_col j
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hc
        linarith
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, PiMat i j :=
        Finset.sum_nonneg fun i _ => le_of_lt (hPi_pos i j)
      rw [hrest, hdiag, abs_neg, abs_of_nonneg hsum_nn]
      ring
    have hbound : ∑ i ∈ Finset.univ.erase j, PiMat i j ≤ ((n : ℝ) - 1) / (16 * (n : ℝ)) := by
      calc ∑ i ∈ Finset.univ.erase j, PiMat i j
          ≤ ∑ _i ∈ Finset.univ.erase j, (1 / (16 * (n : ℝ))) :=
            Finset.sum_le_sum fun i hi => hOff_le i j (Finset.mem_erase.mp hi).1
        _ = ((Finset.univ.erase j).card : ℝ) * (1 / (16 * (n : ℝ))) := by simp
        _ = ((n : ℝ) - 1) / (16 * (n : ℝ)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [this]; ring
    have h1 : colL1 (PiMat - 1) j ≤ 2 * ((n : ℝ) - 1) / (16 * (n : ℝ)) := by
      rw [hsplit, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hbound (by norm_num)
    have h2 : 2 * ((n : ℝ) - 1) / (16 * (n : ℝ)) < (1 : ℝ) / 8 := by
      rw [div_lt_div_iff₀ h16n_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    exact ⟨h1, lt_of_le_of_lt h1 h2⟩
  have hlower_L1 : ∀ v : Fin n → ℝ, ((7 : ℝ) / 8) * vecL1 v ≤ vecL1 (PiMat.mulVec v) := by
    intro v
    have hdiff := vecL1_mulVec_le (PiMat - 1) ((1 : ℝ) / 8) (fun j => le_of_lt (hColDiff j).2) v
    have htri : vecL1 v ≤ vecL1 (PiMat.mulVec v) + vecL1 ((PiMat - 1).mulVec v) := by
      simp only [vecL1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : v i = PiMat.mulVec v i - (PiMat - 1).mulVec v i := by
        simp [Matrix.sub_mulVec, Matrix.one_mulVec]
      calc |v i| = |PiMat.mulVec v i + -((PiMat - 1).mulVec v i)| := by rw [heq, sub_eq_add_neg]
        _ ≤ |PiMat.mulVec v i| + |-((PiMat - 1).mulVec v i)| := abs_add_le _ _
        _ = |PiMat.mulVec v i| + |(PiMat - 1).mulVec v i| := by rw [abs_neg]
    linarith
  have hDet : IsUnit PiMat.det := by
    have hinj : Function.Injective (Matrix.mulVecLin PiMat) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hle := hlower_L1 v
      have hv' : PiMat.mulVec v = 0 := hv
      rw [hv'] at hle
      have h0 : vecL1 (0 : Fin n → ℝ) = 0 := by simp [vecL1]
      rw [h0] at hle
      exact vecL1_eq_zero (le_antisymm (by linarith) (vecL1_nonneg v))
    have hbij : Function.Bijective (Matrix.mulVecLin PiMat) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin PiMat) hbij
    let Q := LinearMap.toMatrix' e.symm.toLinearMap
    have hQP : Q * PiMat = 1 := by
      have hlin : Matrix.mulVecLin (Q * PiMat) = Matrix.mulVecLin 1 := by
        rw [Matrix.mulVecLin_mul]
        have hQlin : Matrix.mulVecLin Q = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
        rw [hQlin]
        apply LinearMap.ext
        intro v
        simpa [e] using e.symm_apply_apply v
      exact Matrix.toLin'.injective hlin
    exact Matrix.isUnit_det_of_left_inverse hQP
  refine ⟨hPi_pos, hPi_col, hColDiff, hDet, ?_⟩
  intro PiInv hL hR
  have hInvCol : ∀ j, colL1 PiInv j ≤ (8 : ℝ) / 7 := by
    intro j
    let v : Fin n → ℝ := fun i => PiInv i j
    have hmv : PiMat.mulVec v = Pi.single j 1 := by
      ext i
      have hi := congrFun (congrFun hR i) j
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using hi
    have h1 : vecL1 (PiMat.mulVec v) = 1 := by
      rw [hmv]
      simp only [vecL1, Pi.single_apply]
      have hif : ∀ x : Fin n, |(if x = j then (1 : ℝ) else 0)| = if x = j then 1 else 0 := by
        intro x; split_ifs <;> norm_num
      simp_rw [hif, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hle := hlower_L1 v
    rw [h1] at hle
    change vecL1 v ≤ (8 : ℝ) / 7
    linarith
  have hInvSum : ∀ j, ∑ i, PiInv i j = 1 := by
    intro j
    have h4 : ∑ i, (PiMat * PiInv) i j = 1 := by
      rw [hR]; simp [Matrix.one_apply]
    calc ∑ i, PiInv i j
        = ∑ a, (∑ i, PiMat i a) * PiInv a j := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hPi_col a, one_mul]
      _ = ∑ i, ∑ a, PiMat i a * PiInv a j := by
            simp only [Finset.sum_mul]
            exact Finset.sum_comm
      _ = ∑ i, (PiMat * PiInv) i j := rfl
      _ = 1 := h4
  refine ⟨hInvCol, ?_⟩
  intro J hJ
  set Jtilde := PiInv * J * PiInv.transpose
  have hCirc : IsCircMat Jtilde := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have hJt : J.transpose = -J := by ext a b; exact hJ.1 a b
      have hTt : Jtilde.transpose = -Jtilde := by
        simp [Jtilde, Matrix.transpose_mul, Matrix.transpose_transpose, hJt, Matrix.mul_assoc]
      exact congrFun (congrFun hTt i) j
    · have hsum : ∑ j, Jtilde i j = ∑ a, PiInv i a * ∑ b, J a b * ∑ j, PiInv j b := by
        calc ∑ j, Jtilde i j
            = ∑ j, ∑ b, ∑ a, (PiInv i a * J a b) * PiInv j b := by
                simp only [Jtilde, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          _ = ∑ b, ∑ j, ∑ a, (PiInv i a * J a b) * PiInv j b := Finset.sum_comm
          _ = ∑ b, ∑ a, ∑ j, (PiInv i a * J a b) * PiInv j b := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ j, PiInv i a * (J a b * PiInv j b) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ a, PiInv i a * ∑ b, J a b * ∑ j, PiInv j b := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
      rw [hsum]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hinner : ∑ b, J a b * ∑ j, PiInv j b = 0 := by
        trans ∑ b, J a b
        · refine Finset.sum_congr rfl fun b _ => by rw [hInvSum b, mul_one]
        · exact hJ.2 a
      rw [hinner, mul_zero]
  have hL1_tilde : matEntryL1 Jtilde ≤ ((8 : ℝ) / 7) ^ 2 * matEntryL1 J := by
    have h1 := matEntryL1_mul_le PiInv (J * PiInv.transpose) ((8 : ℝ) / 7) hInvCol
    have h2 : matEntryL1 (J * PiInv.transpose) ≤ ((8 : ℝ) / 7) * matEntryL1 J := by
      rw [← matEntryL1_transpose (J * PiInv.transpose), Matrix.transpose_mul,
        Matrix.transpose_transpose]
      have h2' := matEntryL1_mul_le PiInv J.transpose ((8 : ℝ) / 7) hInvCol
      rwa [matEntryL1_transpose] at h2'
    have hassoc : Jtilde = PiInv * (J * PiInv.transpose) := Matrix.mul_assoc PiInv J PiInv.transpose
    rw [hassoc]
    calc matEntryL1 (PiInv * (J * PiInv.transpose))
        ≤ ((8 : ℝ) / 7) * matEntryL1 (J * PiInv.transpose) := h1
      _ ≤ ((8 : ℝ) / 7) * (((8 : ℝ) / 7) * matEntryL1 J) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = ((8 : ℝ) / 7) ^ 2 * matEntryL1 J := by ring
  have hL1_frob := matEntryL1_le_n_frobNorm J
  refine ⟨hCirc, hL1_tilde, hL1_frob, ?_⟩
  intro c T hc hT hfrob
  have hstep : matEntryL1 Jtilde ≤ ((8 : ℝ) / 7) ^ 2 * ((n : ℝ) * frobNorm J) :=
    hL1_tilde.trans (mul_le_mul_of_nonneg_left hL1_frob (by positivity))
  have hstrict : ((8 : ℝ) / 7) ^ 2 * ((n : ℝ) * frobNorm J) <
      ((8 : ℝ) / 7) ^ 2 * ((n : ℝ) * (49 * c / (128 * T))) := by
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hfrob hn_pos) (by positivity)
  have heq : ((8 : ℝ) / 7) ^ 2 * ((n : ℝ) * (49 * c / (128 * T))) = c * (n : ℝ) / (2 * T) := by
    field_simp [ne_of_gt hT]
    ring
  linarith

theorem four_hold_block_exact_increment_proof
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
       (fourHoldC lam / 2) • wedgeMat v Y) := by
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hH_gt1 : (1 : ℝ) < fourHoldHScale lam := by
    simp only [fourHoldHScale]
    have : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
    linarith
  have hH_ne : fourHoldHScale lam ≠ 0 := ne_of_gt (by linarith)
  have hden_ne : 1 + lam + lam ^ 2 ≠ 0 := ne_of_gt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, fourHoldH]
  · simp [Fin.sum_univ_four, fourHoldH, fourHoldHScale]
    field_simp [hlam_ne, hden_ne]
    ring
  · simp [Fin.sum_univ_four, fourHoldH, fourHoldHScale]
    field_simp [hlam_ne, hden_ne]
    ring
  · intro j
    fin_cases j <;> simp only [fourHoldH, abs_neg, abs_one, le_refl]
    · rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ (le_of_lt hH_gt1)
    · rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ (le_of_lt hH_gt1)
  · dsimp only
    refine ⟨?_, ?_⟩
    · ext i
      simp only [Fin.last, fourHoldStates, fourHoldH, fourHoldHScale, fourHoldF]
      field_simp [hlam_ne, hden_ne]
      ring
    · ext i j
      have hc0 : (0 : Fin 4).castSucc = ⟨0, by decide⟩ := rfl
      have hc1 : (1 : Fin 4).castSucc = ⟨1, by decide⟩ := rfl
      have hc2 : (2 : Fin 4).castSucc = ⟨2, by decide⟩ := rfl
      have hc3 : (3 : Fin 4).castSucc = ⟨3, by decide⟩ := rfl
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourHoldCurrent,
        Fin.sum_univ_four, wedgeMat, Matrix.of_apply,
        hc0, hc1, hc2, hc3, fourHoldStates, fourHoldH, fourHoldHScale, fourHoldF, fourHoldC]
      field_simp [hlam_ne, hden_ne]
      ring

theorem palindromic_allocation_and_purification_moments_proof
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
          -(Real.exp (s - r) • wedgeMat (u s) (u r))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨?_, ?_, ?_⟩
  · intro c T lam Jtilde hc hT hlam_pos hlam_lt hJ hL1
    dsimp only
    set N : Fin n → ℕ := fun i => 1 + Nat.floor (2 * T * vecL1 (Jtilde i) / c)
    set Y : Fin n → Fin n → ℝ := fun i k => (T / (c * (N i : ℝ))) * Jtilde i k
    set o : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
    have hN_pos : ∀ i, (0 : ℝ) < (N i : ℝ) := fun i => by
      have : 1 ≤ N i := Nat.le_add_right 1 _
      exact_mod_cast (by omega : 0 < N i)
    have hN_sum : (∑ i : Fin n, N i) < 2 * n := by
      have hreal : ((∑ i : Fin n, N i : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
        have hle : ∑ i : Fin n, (N i : ℝ) ≤ (n : ℝ) + (2 * T / c) * matEntryL1 Jtilde := by
          calc ∑ i : Fin n, (N i : ℝ)
              = ∑ i : Fin n, (1 + (Nat.floor (2 * T * vecL1 (Jtilde i) / c) : ℝ)) := by
                  refine Finset.sum_congr rfl fun i _ => by simp [N]
            _ ≤ ∑ i : Fin n, (1 + 2 * T * vecL1 (Jtilde i) / c) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hnn : 0 ≤ 2 * T * vecL1 (Jtilde i) / c :=
                    div_nonneg (mul_nonneg (by positivity) (vecL1_nonneg (Jtilde i))) (le_of_lt hc)
                  have hfl := Nat.floor_le hnn
                  linarith
            _ = (n : ℝ) + (2 * T / c) * matEntryL1 Jtilde := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_one]
                  congr 1
                  simp only [matEntryL1, vecL1, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
        have hlt : (2 * T / c) * matEntryL1 Jtilde < (n : ℝ) := by
          have h1 := mul_lt_mul_of_pos_left hL1 (div_pos (by positivity : 0 < 2 * T) hc)
          have h2 : (2 * T / c) * (c * (n : ℝ) / (2 * T)) = (n : ℝ) := by
            field_simp [ne_of_gt hc, ne_of_gt hT]
          linarith
        linarith
      exact_mod_cast hreal
    have hY_L1 : ∀ i, vecL1 (Y i) < (1 : ℝ) / 2 := by
      intro i
      have hfact : vecL1 (Y i) = (T / (c * (N i : ℝ))) * vecL1 (Jtilde i) := by
        simp only [vecL1, Y, abs_mul, abs_of_pos (div_pos hT (mul_pos hc (hN_pos i))),
          ← Finset.mul_sum]
      rw [hfact]
      have hgt : 2 * T * vecL1 (Jtilde i) / c < (N i : ℝ) := by
        have h1 := Nat.lt_floor_add_one (2 * T * vecL1 (Jtilde i) / c)
        have h2 : (N i : ℝ) = (Nat.floor (2 * T * vecL1 (Jtilde i) / c) : ℝ) + 1 := by
          simp [N, add_comm]
        linarith
      have hcN : 0 < c * (N i : ℝ) := mul_pos hc (hN_pos i)
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hcN (by norm_num : (0 : ℝ) < 2)]
      have hgt' : 2 * T * vecL1 (Jtilde i) < (N i : ℝ) * c :=
        (div_lt_iff₀ hc).mp hgt
      linarith
    have hH_le1 : ∀ j : Fin 4, |fourHoldH lam j| ≤ 1 :=
      (four_hold_block_exact_increment_proof (n := 1) lam hlam_pos hlam_lt 0 0 0 0).2.2.2.1
    have hY_sum : ∀ i, ∑ k, Y i k = 0 := by
      intro i
      simp only [Y, ← Finset.mul_sum, hJ.2 i, mul_zero]
    have ho_sum : ∑ k : Fin n, o k = 1 := by
      simp only [o, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hn_pos)
    refine ⟨hN_sum, hY_L1, ?_, ?_⟩
    · intro i j
      refine ⟨?_, ?_⟩
      · have h1 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) = 1 := by simp
        have ho_sum' : ∑ _k : Fin n, (1 : ℝ) / (n : ℝ) = 1 := ho_sum
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ho_sum',
          hJ.2 i, mul_zero]
        change vecL1 (Y i) + (1 - vecL1 (Y i)) * 1 + fourHoldF j * (1 - 1) + 0 = 1
        ring
      · intro k
        have hterm1 : 0 ≤ |Y i k| + fourHoldH lam j * Y i k := by
          have habs : |fourHoldH lam j * Y i k| ≤ |Y i k| := by
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hH_le1 j)
          linarith [(abs_le.mp habs).1]
        have hF_le : fourHoldF j ≤ (1 : ℝ) / 2 := by
          fin_cases j <;> norm_num [fourHoldF]
        have hF_nn : 0 ≤ fourHoldF j := by
          fin_cases j <;> norm_num [fourHoldF]
        have hterm2 : 0 < (1 - vecL1 (Y i)) * o k +
            fourHoldF j * ((if k = i then (1 : ℝ) else 0) - o k) := by
          have hind : 0 ≤ fourHoldF j * (if k = i then (1 : ℝ) else 0) := by
            split_ifs <;> positivity
          have ho_pos : 0 < o k := one_div_pos.mpr hn_pos
          have hcoef : 0 < 1 - vecL1 (Y i) - fourHoldF j := by linarith [hY_L1 i]
          nlinarith
        linarith
    · ext k l
      have hJ_col : ∀ j, ∑ i, Jtilde i j = 0 := by
        intro j
        have h0 := hJ.2 j
        have : ∑ i, Jtilde i j = -(∑ i, Jtilde j i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by linarith [hJ.1 j i]
        linarith
      have hNY : ∀ i r, (N i : ℝ) * Y i r = (T / c) * Jtilde i r := by
        intro i r
        dsimp only [Y]
        field_simp [ne_of_gt hc, ne_of_gt (hN_pos i)]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, wedgeMat, Matrix.of_apply]
      have hinner :
          ∑ i : Fin n, (N i : ℝ) *
            (((if k = i then (1 : ℝ) else 0) - o k) * Y i l -
              ((if l = i then (1 : ℝ) else 0) - o l) * Y i k) =
          (T / c) * (2 * Jtilde k l) := by
        have hstep : ∀ i : Fin n,
            (N i : ℝ) *
              (((if k = i then (1 : ℝ) else 0) - o k) * Y i l -
                ((if l = i then (1 : ℝ) else 0) - o l) * Y i k) =
            (T / c) * (((if k = i then (1 : ℝ) else 0) - o k) * Jtilde i l -
              ((if l = i then (1 : ℝ) else 0) - o l) * Jtilde i k) := by
          intro i
          calc (N i : ℝ) * (((if k = i then (1 : ℝ) else 0) - o k) * Y i l -
                ((if l = i then (1 : ℝ) else 0) - o l) * Y i k)
              = ((if k = i then (1 : ℝ) else 0) - o k) * ((N i : ℝ) * Y i l) -
                ((if l = i then (1 : ℝ) else 0) - o l) * ((N i : ℝ) * Y i k) := by ring
            _ = _ := by rw [hNY i l, hNY i k]; ring
        simp_rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ i : Fin n, (if k = i then (1 : ℝ) else 0) * Jtilde i l = Jtilde k l := by
          simp
        have h2 : ∑ i : Fin n, o k * Jtilde i l = 0 := by
          rw [← Finset.mul_sum, hJ_col l, mul_zero]
        have h3 : ∑ i : Fin n, (if l = i then (1 : ℝ) else 0) * Jtilde i k = Jtilde l k := by
          simp
        have h4 : ∑ i : Fin n, o l * Jtilde i k = 0 := by
          rw [← Finset.mul_sum, hJ_col k, mul_zero]
        rw [h1, h2, h3, h4, hJ.1 k l]
        ring
      rw [hinner]
      field_simp [ne_of_gt hc, ne_of_gt hT]
  · intro a w ha hw hwsum
    dsimp only
    let g : ℝ → ℝ := fun t => (1 - Real.exp (-t)) + Real.exp (-a) * (Real.exp t - 1)
    have hg0 : g 0 = 0 := by simp [g]
    have hga2 : g (a / 2) = 1 - Real.exp (-a) := by
      dsimp only [g]
      have hmul : Real.exp (-a) * Real.exp (a / 2) = Real.exp (-(a / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hg_mono : StrictMonoOn g (Set.Icc 0 (a / 2)) := by
      intro s _ t _ hst
      dsimp only [g]
      have h1 : Real.exp (-t) < Real.exp (-s) := Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.exp s < Real.exp t := Real.exp_lt_exp.mpr hst
      have h3 : 0 < Real.exp (-a) := Real.exp_pos _
      nlinarith
    have hg_cont : ContinuousOn g (Set.Icc 0 (a / 2)) := by
      refine Continuous.continuousOn ?_
      exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).add
        (continuous_const.mul ((Real.continuous_exp).sub continuous_const))
    let S : Fin (n + 1) → ℝ := fun k =>
      (1 - Real.exp (-a)) * ∑ i : Fin n, if (i : ℕ) < (k : ℕ) then w i else 0
    have h1ea_pos : 0 < 1 - Real.exp (-a) := by
      have : Real.exp (-a) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)
      linarith
    have hS0 : S 0 = 0 := by simp [S]
    have hSn : S (Fin.last n) = 1 - Real.exp (-a) := by
      simp [S, hwsum]
    have hS_step : ∀ i : Fin n, S i.succ - S i.castSucc = (1 - Real.exp (-a)) * w i := by
      intro i
      dsimp only [S]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      have hterm : ∀ j : Fin n,
          (if (j : ℕ) < (i.succ : ℕ) then w j else 0) - (if (j : ℕ) < (i.castSucc : ℕ) then w j else 0) =
          if j = i then w i else 0 := by
        intro j
        rw [Fin.val_succ, Fin.val_castSucc]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
          by_cases hlt : (j : ℕ) < (i : ℕ)
          · have hlt' : (j : ℕ) < (i : ℕ) + 1 := by omega
            simp [hji, hlt, hlt']
          · have hlt' : ¬ (j : ℕ) < (i : ℕ) + 1 := by omega
            simp [hji, hlt, hlt']
      simp_rw [hterm]
      simp
    have hS_mono : StrictMono S := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have := hS_step i
      have hpos : 0 < (1 - Real.exp (-a)) * w i := mul_pos h1ea_pos (hw i)
      linarith
    have hS_mem : ∀ k : Fin (n + 1), S k ∈ Set.Icc (g 0) (g (a / 2)) := by
      intro k
      rw [hg0, hga2]
      refine ⟨?_, ?_⟩
      · rw [← hS0]
        exact hS_mono.monotone (Fin.zero_le k)
      · rw [← hSn]
        exact hS_mono.monotone (Fin.le_last k)
    have hex : ∀ k : Fin (n + 1), ∃ tk ∈ Set.Icc 0 (a / 2), g tk = S k := by
      intro k
      exact intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a / 2) hg_cont (hS_mem k)
    choose t ht_mem ht_eq using hex
    have ht0 : t 0 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [(ht_mem 0).1]
      · have := hg_mono (Set.left_mem_Icc.mpr (by linarith)) (ht_mem 0) hgt
        linarith [hg0, ht_eq 0, hS0]
    have htn : t (Fin.last n) = a / 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hg_mono (ht_mem (Fin.last n)) (Set.right_mem_Icc.mpr (by linarith)) hlt
        linarith [hga2, ht_eq (Fin.last n), hSn]
      · linarith [(ht_mem (Fin.last n)).2]
    have ht_mono : StrictMono t := by
      intro j k hjk
      by_contra hle
      push Not at hle
      have hgle : g (t k) ≤ g (t j) := hg_mono.monotoneOn (ht_mem k) (ht_mem j) hle
      have hSlt : S j < S k := hS_mono hjk
      linarith [ht_eq j, ht_eq k]
    refine ⟨hg0, hga2, hg_mono, t, ht0, htn, ht_mono, fun i => ?_⟩
    change g (t i.succ) - g (t i.castSucc) = (1 - Real.exp (-a)) * w i
    rw [ht_eq i.succ, ht_eq i.castSucc, hS_step i]
  · intro a u hu s r
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, wedgeMat, Matrix.of_apply,
      hu r, hu s]
    have hexp : (a - r) - (a - s) = s - r := by ring
    rw [hexp]
    ring

private def threeBlockBlk (n : ℕ) (i : Fin n) : ℕ :=
  let k := n / 3
  if (i : ℕ) < k then 0
  else if (i : ℕ) < 2 * k then 1
  else if (i : ℕ) < 3 * k then 2
  else 3

private def threeBlockMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let bi := threeBlockBlk n i
    let bj := threeBlockBlk n j
    if (bi = 0 ∧ bj = 1) ∨ (bi = 1 ∧ bj = 2) ∨ (bi = 2 ∧ bj = 0) then 1
    else if (bi = 1 ∧ bj = 0) ∨ (bi = 2 ∧ bj = 1) ∨ (bi = 0 ∧ bj = 2) then -1
    else 0

theorem three_block_circulation_upper_bound_proof
    {n : ℕ} (hn : 3 ≤ n) :
    let k : ℕ := n / 3
    (∃ J : Matrix (Fin n) (Fin n) ℝ,
      IsCircMat J ∧
      (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) = 3 * (k : ℝ) ^ 2 ∧
      frobNorm J = Real.sqrt 6 * (k : ℝ)) ∧
    (∀ r_n : ℝ,
      (∀ J : Matrix (Fin n) (Fin n) ℝ, IsCircMat J → frobNorm J < r_n →
        (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) ≤ 1) →
      r_n ≤ Real.sqrt 6 / (3 * (k : ℝ))) := by
  dsimp only
  set k : ℕ := n / 3
  have hk_pos : 1 ≤ k := by omega
  have h3k : 3 * k ≤ n := Nat.mul_div_le n 3
  let blk : Fin n → ℕ := threeBlockBlk n
  let J : Matrix (Fin n) (Fin n) ℝ := threeBlockMat n
  have hblk_def : ∀ i, blk i =
      if (i : ℕ) < k then 0
      else if (i : ℕ) < 2 * k then 1
      else if (i : ℕ) < 3 * k then 2
      else 3 := fun _ => rfl
  have hJ_def : ∀ i j, J i j =
      if (blk i = 0 ∧ blk j = 1) ∨ (blk i = 1 ∧ blk j = 2) ∨ (blk i = 2 ∧ blk j = 0) then 1
      else if (blk i = 1 ∧ blk j = 0) ∨ (blk i = 2 ∧ blk j = 1) ∨ (blk i = 0 ∧ blk j = 2) then -1
      else 0 := fun _ _ => rfl
  have hcard : ∀ b ∈ ({0, 1, 2} : Finset ℕ),
      (Finset.univ.filter (fun i : Fin n => blk i = b)).card = k := by
    intro b hb
    have hbij : ∀ s : ℕ, s + k ≤ n →
        (Finset.univ.filter (fun i : Fin n => s ≤ (i : ℕ) ∧ (i : ℕ) < s + k)).card = k := by
      intro s hs
      have hcard_eq : (Finset.univ.filter (fun i : Fin n => s ≤ (i : ℕ) ∧ (i : ℕ) < s + k)).card =
          (Finset.range k).card := by
        refine Finset.card_nbij (fun i : Fin n => (i : ℕ) - s) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_coe, Finset.mem_range]
          omega
        · intro i hi j hj hij
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          dsimp only at hij
          exact Fin.ext (by omega)
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_range] at hm
          refine ⟨⟨s + m, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hcard_eq, Finset.card_range]
    fin_cases hb
    · convert hbij 0 (by omega) using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk_def, Nat.zero_le, zero_add]
      by_cases h1 : (i : ℕ) < k
      · simp [h1]
      · by_cases h2 : (i : ℕ) < 2 * k
        · simp [h1, h2]
        · by_cases h3 : (i : ℕ) < 3 * k <;> simp [h1, h2, h3]
    · convert hbij k (by omega) using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk_def]
      by_cases h1 : (i : ℕ) < k
      · simp only [h1, ite_true]; constructor <;> intro h <;> omega
      · by_cases h2 : (i : ℕ) < 2 * k
        · simp only [h1, h2, ite_false, ite_true, true_iff]; omega
        · by_cases h3 : (i : ℕ) < 3 * k <;>
            simp only [h1, h2, h3, ite_false, ite_true] <;> constructor <;> intro h <;> omega
    · convert hbij (2 * k) (by omega) using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hblk_def]
      by_cases h1 : (i : ℕ) < k
      · simp only [h1, ite_true]; constructor <;> intro h <;> omega
      · by_cases h2 : (i : ℕ) < 2 * k
        · simp only [h1, h2, ite_false, ite_true]; constructor <;> intro h <;> omega
        · by_cases h3 : (i : ℕ) < 3 * k
          · simp only [h1, h2, h3, ite_false, ite_true, true_iff]; omega
          · simp only [h1, h2, h3, ite_false]; constructor <;> intro h <;> omega
  have hcard0 : (Finset.univ.filter (fun i : Fin n => blk i = 0)).card = k := hcard 0 (by simp)
  have hcard1 : (Finset.univ.filter (fun i : Fin n => blk i = 1)).card = k := hcard 1 (by simp)
  have hcard2 : (Finset.univ.filter (fun i : Fin n => blk i = 2)).card = k := hcard 2 (by simp)
  have hblk_cases : ∀ i : Fin n, blk i = 0 ∨ blk i = 1 ∨ blk i = 2 ∨ blk i = 3 := by
    intro i; rw [hblk_def]; split_ifs <;> simp
  have hCirc : IsCircMat J := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [hJ_def, hJ_def]
      rcases hblk_cases i with hi | hi | hi | hi <;>
        rcases hblk_cases j with hj | hj | hj | hj <;>
        simp [hi, hj]
    · have hsum_ind : ∀ b : ℕ, ∑ j : Fin n, (if blk j = b then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun j : Fin n => blk j = b)).card : ℝ) := by
        intro b; simp [Finset.sum_boole]
      rcases hblk_cases i with h0 | h1 | h2 | h3
      · have hrow : ∀ j, J i j = (if blk j = 1 then (1 : ℝ) else 0) -
            (if blk j = 2 then (1 : ℝ) else 0) := by
          intro j
          rw [hJ_def]
          rcases hblk_cases j with hj | hj | hj | hj <;> simp [h0, hj]
        simp_rw [hrow, Finset.sum_sub_distrib, hsum_ind, hcard1, hcard2, sub_self]
      · have hrow : ∀ j, J i j = (if blk j = 2 then (1 : ℝ) else 0) -
            (if blk j = 0 then (1 : ℝ) else 0) := by
          intro j
          rw [hJ_def]
          rcases hblk_cases j with hj | hj | hj | hj <;> simp [h1, hj]
        simp_rw [hrow, Finset.sum_sub_distrib, hsum_ind, hcard2, hcard0, sub_self]
      · have hrow : ∀ j, J i j = (if blk j = 0 then (1 : ℝ) else 0) -
            (if blk j = 1 then (1 : ℝ) else 0) := by
          intro j
          rw [hJ_def]
          rcases hblk_cases j with hj | hj | hj | hj <;> simp [h2, hj]
        simp_rw [hrow, Finset.sum_sub_distrib, hsum_ind, hcard0, hcard1, sub_self]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [hJ_def]; simp [h3]
  have hUpper : (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) = 3 * (k : ℝ) ^ 2 := by
    have hlt_blk : ∀ i j : Fin n,
        (if i < j then |J i j| else 0) =
          (if blk i = 0 ∧ blk j = 1 then (1 : ℝ) else 0) +
          (if blk i = 1 ∧ blk j = 2 then (1 : ℝ) else 0) +
          (if blk i = 0 ∧ blk j = 2 then (1 : ℝ) else 0) := by
      intro i j
      have hord : ∀ b1 b2, blk i = b1 → blk j = b2 → b1 < b2 → b2 ≤ 2 → i < j := by
        intro b1 b2 hb1 hb2 hlt hb2le
        change (i : ℕ) < (j : ℕ)
        rw [hblk_def] at hb1 hb2
        split_ifs at hb1 <;> split_ifs at hb2 <;> omega
      have hrev : ∀ b1 b2, blk i = b1 → blk j = b2 → b2 < b1 → b1 ≤ 2 → ¬ i < j := by
        intro b1 b2 hb1 hb2 hlt hb1le hij
        have hlt' : (i : ℕ) < (j : ℕ) := hij
        rw [hblk_def] at hb1 hb2
        split_ifs at hb1 <;> split_ifs at hb2 <;> omega
      rcases hblk_cases i with hi0 | hi1 | hi2 | hi3 <;>
        rcases hblk_cases j with hj0 | hj1 | hj2 | hj3
      · rw [hJ_def]; simp [hi0, hj0]
      · have hij := hord 0 1 hi0 hj1 (by omega) (by omega); rw [hJ_def]; simp [hi0, hj1, hij]
      · have hij := hord 0 2 hi0 hj2 (by omega) (by omega); rw [hJ_def]; simp [hi0, hj2, hij]
      · rw [hJ_def]; simp [hi0, hj3]
      · have hnij := hrev 1 0 hi1 hj0 (by omega) (by omega); simp [hi1, hj0, hnij]
      · rw [hJ_def]; simp [hi1, hj1]
      · have hij := hord 1 2 hi1 hj2 (by omega) (by omega); rw [hJ_def]; simp [hi1, hj2, hij]
      · rw [hJ_def]; simp [hi1, hj3]
      · have hnij := hrev 2 0 hi2 hj0 (by omega) (by omega); simp [hi2, hj0, hnij]
      · have hnij := hrev 2 1 hi2 hj1 (by omega) (by omega); simp [hi2, hj1, hnij]
      · rw [hJ_def]; simp [hi2, hj2]
      · rw [hJ_def]; simp [hi2, hj3]
      · rw [hJ_def]; simp [hi3, hj0]
      · rw [hJ_def]; simp [hi3, hj1]
      · rw [hJ_def]; simp [hi3, hj2]
      · rw [hJ_def]; simp [hi3, hj3]
    have hpair : ∀ b1 b2,
        (∑ i : Fin n, ∑ j : Fin n, if blk i = b1 ∧ blk j = b2 then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun i : Fin n => blk i = b1)).card : ℝ) *
        ((Finset.univ.filter (fun j : Fin n => blk j = b2)).card : ℝ) := by
      intro b1 b2
      have hsplit : ∀ i j : Fin n,
          (if blk i = b1 ∧ blk j = b2 then (1 : ℝ) else 0) =
          (if blk i = b1 then (1 : ℝ) else 0) * (if blk j = b2 then (1 : ℝ) else 0) := by
        intro i j
        by_cases h1 : blk i = b1 <;> by_cases h2 : blk j = b2 <;> simp [h1, h2]
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
    simp_rw [hlt_blk, Finset.sum_add_distrib, hpair, hcard0, hcard1, hcard2]
    ring
  have hFrob : frobNorm J = Real.sqrt 6 * (k : ℝ) := by
    have hsq : frobNormSq J = 6 * (k : ℝ) ^ 2 := by
      have hsq_eq : ∀ i j, (J i j) ^ 2 = |J i j| := by
        intro i j
        rw [hJ_def]
        rcases hblk_cases i with hi | hi | hi | hi <;>
          rcases hblk_cases j with hj | hj | hj | hj <;>
          simp [hi, hj]
      have hdiag0 : ∀ i, |J i i| = 0 := by
        intro i
        rw [hJ_def]
        rcases hblk_cases i with hi | hi | hi | hi <;> simp [hi]
      have hsym : ∀ i j, |J j i| = |J i j| := fun i j => by rw [hCirc.1 i j, abs_neg]
      have hsplit : frobNormSq J =
          2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) := by
        simp only [frobNormSq, hsq_eq]
        have htri : ∀ i j : Fin n, |J i j| =
            (if i < j then |J i j| else 0) + (if j < i then |J i j| else 0) := by
          intro i j
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [hdiag0 i]
          · simp [hgt, not_lt.mpr (le_of_lt hgt)]
        have htri_sum : (∑ i : Fin n, ∑ j : Fin n, |J i j|) =
            (∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if j < i then |J i j| else 0) := by
          calc (∑ i : Fin n, ∑ j : Fin n, |J i j|)
              = ∑ i : Fin n, ∑ j : Fin n,
                  ((if i < j then |J i j| else 0) + (if j < i then |J i j| else 0)) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => htri i j
            _ = _ := by simp only [Finset.sum_add_distrib]
        rw [htri_sum]
        have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then |J i j| else 0) =
            ∑ i : Fin n, ∑ j : Fin n, if i < j then |J i j| else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsym i j]
        rw [hswap]; ring
      rw [hsplit, hUpper]; ring
    rw [frobNorm, hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
      Real.sqrt_sq (Nat.cast_nonneg k)]
  refine ⟨⟨J, hCirc, hUpper, hFrob⟩, ?_⟩
  intro r_n hr
  by_contra hgt
  push Not at hgt
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hsqrt6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  let t : ℝ := (Real.sqrt 6 / (3 * (k : ℝ)) + r_n) / 2
  have ht_gt : Real.sqrt 6 / (3 * (k : ℝ)) < t := by dsimp only [t]; linarith
  have ht_lt : t < r_n := by dsimp only [t]; linarith
  have ht_pos : 0 < t := lt_trans (div_pos hsqrt6 (by positivity)) ht_gt
  let α : ℝ := t / (Real.sqrt 6 * (k : ℝ))
  have hα_pos : 0 < α := div_pos ht_pos (mul_pos hsqrt6 hk_r)
  let J' : Matrix (Fin n) (Fin n) ℝ := α • J
  have hCirc' : IsCircMat J' := (circSubspace n).smul_mem α hCirc
  have hFrob' : frobNorm J' = t := by
    have hsq' : frobNormSq J' = α ^ 2 * frobNormSq J := by
      simp only [frobNormSq, J', Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [frobNorm, hsq', Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq (le_of_lt hα_pos)]
    change α * frobNorm J = t
    rw [hFrob]
    dsimp only [α]
    field_simp [ne_of_gt hsqrt6, ne_of_gt hk_r]
  have hle1 := hr J' hCirc' (by rw [hFrob']; exact ht_lt)
  have hsum' : (∑ i : Fin n, ∑ j : Fin n, if i < j then |J' i j| else 0) = α * (3 * (k : ℝ) ^ 2) := by
    rw [← hUpper, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [J', abs_mul, abs_of_pos hα_pos]
  have hgt1 : 1 < α * (3 * (k : ℝ) ^ 2) := by
    dsimp only [α]
    have hmul : Real.sqrt 6 < t * (3 * (k : ℝ)) := by
      rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (k : ℝ))] at ht_gt
    rw [div_mul_eq_mul_div, one_lt_div (mul_pos hsqrt6 hk_r)]
    nlinarith
  linarith

end DynamicCatalysis
