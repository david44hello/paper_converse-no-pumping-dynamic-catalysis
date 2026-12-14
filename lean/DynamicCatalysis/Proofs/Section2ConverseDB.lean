/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Core
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace DynamicCatalysis

private lemma vecDot_mulVec_transpose {m n : ℕ} (ℓ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecDot ℓ (A.mulVec v) = vecDot (A.transpose.mulVec ℓ) v := by
  simp only [vecDot, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma vecDot_constCol_mulVec {m n : ℕ} (ℓ c0 : Fin m → ℝ) (v : Fin n → ℝ) :
    vecDot ℓ ((Matrix.of fun i (_ : Fin n) => c0 i).mulVec v) =
      vecDot ℓ c0 * (∑ j, v j) := by
  simp only [vecDot, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ← Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem poisson_residual_no_pumping_equivalence_proof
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
    (∃ r ≤ n, K (r + 1) = K r ∧ pi0 ∈ K r ∧ ∀ u, ∀ v ∈ K r, (Q u).mulVec v ∈ K r) := by
  refine ⟨by rw [hPoisson, sub_self], ?_, ?_⟩
  · intro ℓ
    constructor <;> intro h u v hv
    · have h0 := h u v hv
      have hexp :
          vecDot ℓ ((C u - Matrix.of (fun i _ => c0 i) - H * Q u).mulVec v) =
            vecDot ℓ ((C u).mulVec v) - vecDot ℓ c0 * (∑ i, v i) -
              vecDot (H.transpose.mulVec ℓ) ((Q u).mulVec v) := by
        simp only [Matrix.sub_mulVec]
        have hlin : ∀ x y : Fin m → ℝ, vecDot ℓ (x - y) = vecDot ℓ x - vecDot ℓ y := by
          intro x y
          simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hlin, hlin, vecDot_constCol_mulVec, ← Matrix.mulVec_mulVec, vecDot_mulVec_transpose ℓ H]
      linarith
    · have h0 := h u v hv
      have hexp :
          vecDot ℓ ((C u - Matrix.of (fun i _ => c0 i) - H * Q u).mulVec v) =
            vecDot ℓ ((C u).mulVec v) - vecDot ℓ c0 * (∑ i, v i) -
              vecDot (H.transpose.mulVec ℓ) ((Q u).mulVec v) := by
        simp only [Matrix.sub_mulVec]
        have hlin : ∀ x y : Fin m → ℝ, vecDot ℓ (x - y) = vecDot ℓ x - vecDot ℓ y := by
          intro x y
          simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hlin, hlin, vecDot_constCol_mulVec, ← Matrix.mulVec_mulVec, vecDot_mulVec_transpose ℓ H]
      linarith
  · have hmono : ∀ k, K k ≤ K (k + 1) := fun k => by rw [hKstep k]; exact le_sup_left
    have hK0_le : ∀ k, K 0 ≤ K k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hmono k)
    have hstab : ∃ r ≤ n, K (r + 1) = K r := by
      by_contra hno
      push Not at hno
      have hlt : ∀ k ≤ n + 1, k ≤ Module.finrank ℝ (K k) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          have hkr : K k < K (k + 1) := lt_of_le_of_ne (hmono k) (Ne.symm (hno k (by omega)))
          have hfl : Module.finrank ℝ (K k) < Module.finrank ℝ (K (k + 1)) :=
            Submodule.finrank_lt_finrank_of_lt hkr
          have hk' := ih (by omega)
          omega
      have hbig := hlt (n + 1) le_rfl
      have hle : Module.finrank ℝ (K (n + 1)) ≤ n := by
        calc Module.finrank ℝ (K (n + 1))
            ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le (K (n + 1))
          _ = n := Module.finrank_fin_fun ℝ
      omega
    rcases hstab with ⟨r, hrn, hrEq⟩
    refine ⟨r, hrn, hrEq, ?_, ?_⟩
    · apply hK0_le r
      rw [hK0]
      exact Submodule.subset_span (Set.mem_singleton pi0)
    · intro u v hv
      have hmem : (Q u).mulVec v ∈ K (r + 1) := by
        rw [hKstep r]
        exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem u ⟨v, hv, rfl⟩)
      rwa [hrEq] at hmem

private lemma scaled_mem_of_min_support {E : ℕ} (K : Submodule ℝ (Fin E → ℝ))
    (r : Fin E → ℝ)
    (hmin : ∀ z : Fin E → ℝ, IsMinSupport K z →
      ∀ e₁ e₂, z e₁ ≠ 0 → z e₂ ≠ 0 → r e₁ = r e₂) :
    ∀ z ∈ K, (fun e => r e * z e) ∈ K := by
  suffices h : ∀ k : ℕ, ∀ z ∈ K, (Finset.univ.filter (fun e => z e ≠ 0)).card ≤ k →
      (fun e => r e * z e) ∈ K by
    intro z hz
    exact h E z hz (by
      calc (Finset.univ.filter (fun e => z e ≠ 0)).card
          ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_filter_le _ _
        _ = E := Fintype.card_fin E)
  intro k
  induction k with
  | zero =>
    intro z hz hcard
    have hz0 : z = 0 := by
      ext e
      by_contra hne
      have hne' : z e ≠ 0 := hne
      have hmem : e ∈ Finset.univ.filter (fun e => z e ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne'⟩
      have hpos : 0 < (Finset.univ.filter (fun e => z e ≠ 0)).card := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    subst hz0
    have hfun0 : (fun e : Fin E => r e * (0 : Fin E → ℝ) e) = 0 := by ext e; simp
    rw [hfun0]
    exact K.zero_mem
  | succ k ih =>
    intro z hz hcard
    by_cases hz0 : z = 0
    · subst hz0
      have hfun0 : (fun e : Fin E => r e * (0 : Fin E → ℝ) e) = 0 := by ext e; simp
      rw [hfun0]
      exact K.zero_mem
    by_cases hms : IsMinSupport K z
    · have hex : ∃ e0, z e0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hz0 (funext h)
      rcases hex with ⟨e0, he0⟩
      have heq : (fun e => r e * z e) = r e0 • z := by
        ext e
        by_cases hze : z e = 0
        · simp [hze]
        · simp [Pi.smul_apply, smul_eq_mul, hmin z hms e e0 hze he0]
      rw [heq]
      exact K.smul_mem (r e0) hz
    · have hms' : ∃ w ∈ K, (∀ e, w e ≠ 0 → z e ≠ 0) ∧ w ≠ 0 ∧ ∃ e1, z e1 ≠ 0 ∧ w e1 = 0 := by
        by_contra hno
        apply hms
        refine ⟨hz, hz0, fun w hw hsub => ?_⟩
        by_cases hw0 : w = 0
        · exact Or.inl hw0
        · right
          intro e1 hze1
          by_contra hwe1
          exact hno ⟨w, hw, hsub, hw0, e1, hze1, hwe1⟩
      rcases hms' with ⟨w, hwK, hsub, hw0, e1, hze1, hwe1⟩
      have hw_card_lt : (Finset.univ.filter (fun e => w e ≠ 0)).card <
          (Finset.univ.filter (fun e => z e ≠ 0)).card := by
        refine Finset.card_lt_card ⟨fun e he => ?_, fun hle => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact hsub e he
        · have hmem : e1 ∈ Finset.univ.filter (fun e => z e ≠ 0) := by simp [hze1]
          have := hle hmem
          simp [hwe1] at this
      have hw_ex : ∃ e2, w e2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hw0 (funext h)
      rcases hw_ex with ⟨e2, hwe2⟩
      let c : ℝ := z e2 / w e2
      let z' : Fin E → ℝ := z - c • w
      have hz'K : z' ∈ K := K.sub_mem hz (K.smul_mem c hwK)
      have hz'_card_lt : (Finset.univ.filter (fun e => z' e ≠ 0)).card <
          (Finset.univ.filter (fun e => z e ≠ 0)).card := by
        refine Finset.card_lt_card ⟨fun e he => ?_, fun hle => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          intro hze
          apply he
          have hwe : w e = 0 := by
            by_contra hne
            exact hsub e hne hze
          simp [z', hze, hwe]
        · have hze2 : z e2 ≠ 0 := hsub e2 hwe2
          have hmem : e2 ∈ Finset.univ.filter (fun e => z e ≠ 0) := by simp [hze2]
          have hmem' := hle hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, c] at hmem'
          apply hmem'
          field_simp [hwe2]
          ring
      have hrz' : (fun e => r e * z' e) ∈ K := ih z' hz'K (by omega)
      have hrw : (fun e => r e * w e) ∈ K := ih w hwK (by omega)
      have hdecomp : (fun e => r e * z e) =
          (fun e => r e * z' e) + c • (fun e => r e * w e) := by
        ext e
        simp only [z', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdecomp]
      exact K.add_mem hrz' (K.smul_mem c hrw)

theorem detailed_balance_cycle_constancy_criterion_proof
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
          ∀ e₁ e₂, z e₁ ≠ 0 → z e₂ ≠ 0 → g u e₁ / g u0 e₁ = g u e₂ / g u0 e₂)) := by
  dsimp only
  set W : Submodule ℝ (Fin E → ℝ) :=
    Submodule.span ℝ {z | ∃ u, ∃ v ∈ V, z = (C u - H * Q u).mulVec v}
  set sumCV : Submodule ℝ (Fin E → ℝ) :=
    ⨆ u : U, Submodule.map (Matrix.mulVecLin (C u)) V
  set K : Submodule ℝ (Fin E → ℝ) := LinearMap.ker (Matrix.mulVecLin B)
  have hB_sum : ∀ z : Fin E → ℝ, ∑ i, (B.mulVec z) i = 0 := by
    intro z
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.sum_mul, hB_cons e, zero_mul]
  have hQ_cons : ∀ u (v : Fin n → ℝ), ∑ i, ((Q u).mulVec v) i = 0 := by
    intro u v
    rw [hQ u, ← Matrix.mulVec_mulVec]
    exact hB_sum _
  have hpi0_ne : pi u0 ≠ 0 := by
    intro h0
    have : ∑ i, pi u0 i = 0 := by simp [h0]
    linarith
  have hQ0_surj : ∀ y ∈ V, ∑ i, y i = 0 → ∃ w ∈ V, (Q u0).mulVec w = y := by
    let T : V →ₗ[ℝ] ↥(V ⊓ massZeroSubspace n) :=
      { toFun := fun v => ⟨(Q u0).mulVec v.1, hV_inv u0 v.1 v.2, hQ_cons u0 v.1⟩
        map_add' := fun a b => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c a => by ext i; simp [Matrix.mulVec_smul] }
    let s : V →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ i, v.1 i
        map_add' := fun a b => by simp [Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [← Finset.mul_sum] }
    have hs_surj : LinearMap.range s = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨c • ⟨pi u0, hpi0_V⟩, ?_⟩
      simp [s, ← Finset.mul_sum, hpi0_sum]
    have hker_s_eq : Module.finrank ℝ (LinearMap.ker s) =
        Module.finrank ℝ ↥(V ⊓ massZeroSubspace n) := by
      let e : LinearMap.ker s ≃ₗ[ℝ] ↥(V ⊓ massZeroSubspace n) :=
        { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun v => by ext; rfl
          right_inv := fun y => by ext; rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hfin_s := LinearMap.finrank_range_add_finrank_ker s
    rw [hs_surj, finrank_top, Module.finrank_self, hker_s_eq] at hfin_s
    have hkerT : LinearMap.ker T = Submodule.span ℝ {(⟨pi u0, hpi0_V⟩ : V)} := by
      ext ⟨v, hv⟩
      simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.mem_span_singleton]
      constructor
      · intro h0
        have hvker : v ∈ LinearMap.ker (Matrix.mulVecLin (Q u0)) := h0
        rw [hkerQ0, Submodule.mem_span_singleton] at hvker
        rcases hvker with ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, ha⟩
        change (Q u0).mulVec v = 0
        have hvker : v ∈ LinearMap.ker (Matrix.mulVecLin (Q u0)) := by
          rw [hkerQ0, Submodule.mem_span_singleton]
          exact ⟨a, ha⟩
        exact hvker
    have hfin_kerT : Module.finrank ℝ (LinearMap.ker T) = 1 := by
      rw [hkerT, finrank_span_singleton]
      intro h0
      exact hpi0_ne (congrArg Subtype.val h0)
    have hfin_T := LinearMap.finrank_range_add_finrank_ker T
    rw [hfin_kerT] at hfin_T
    have hrangeT_top : LinearMap.range T = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      omega
    intro y hyV hysum
    have hmem : (⟨y, hyV, hysum⟩ : ↥(V ⊓ massZeroSubspace n)) ∈ LinearMap.range T := by
      rw [hrangeT_top]; trivial
    rcases hmem with ⟨⟨w, hwV⟩, hwEq⟩
    exact ⟨w, hwV, congrArg Subtype.val hwEq⟩
  have hW_eq : W = K ⊓ sumCV := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨u, v, hv, rfl⟩
      rcases hQ0_surj ((Q u).mulVec v) (hV_inv u v hv) (hQ_cons u v) with ⟨w, hwV, hwEq⟩
      have hHQ : (H * Q u).mulVec v = (C u0).mulVec w := by
        rw [← Matrix.mulVec_mulVec, ← hwEq, Matrix.mulVec_mulVec, hPoisson]
      refine ⟨?_, ?_⟩
      · change B.mulVec ((C u - H * Q u).mulVec v) = 0
        rw [Matrix.sub_mulVec, Matrix.mulVec_sub, hHQ, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← hQ u, ← hQ u0, hwEq, sub_self]
      · rw [Matrix.sub_mulVec, hHQ]
        exact Submodule.sub_mem sumCV
          (Submodule.mem_iSup_of_mem u ⟨v, hv, rfl⟩)
          (Submodule.mem_iSup_of_mem u0 ⟨w, hwV, rfl⟩)
    · intro z ⟨hzK, hzSum⟩
      have hmap : Submodule.map (Matrix.mulVecLin (1 - H * B)) sumCV ≤ W := by
        rw [Submodule.map_iSup]
        refine iSup_le fun u => ?_
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        apply Submodule.subset_span
        refine ⟨u, v, hv, ?_⟩
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec, hQ u]
      have hz' : (1 - H * B).mulVec z ∈ W := hmap ⟨z, hzSum, rfl⟩
      have hfix : (1 - H * B).mulVec z = z := by
        have hBz : B.mulVec z = 0 := hzK
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hBz,
          Matrix.mulVec_zero, sub_zero]
      rwa [hfix] at hz'
  refine ⟨hW_eq, ?_⟩
  intro hVtop
  set R0 : Submodule ℝ (Fin E → ℝ) := LinearMap.range (Matrix.mulVecLin B.transpose)
  have hK_ortho : ∀ z : Fin E → ℝ, z ∈ K ↔ ∀ y ∈ R0, vecDot z y = 0 := by
    intro z
    constructor
    · intro hz y hy
      rcases hy with ⟨x, rfl⟩
      change vecDot z (B.transpose.mulVec x) = 0
      have h1 : vecDot z (B.transpose.mulVec x) = vecDot (B.mulVec z) x := by
        rw [vecDot_mulVec_transpose, Matrix.transpose_transpose]
      rw [h1]
      have hBz : B.mulVec z = 0 := hz
      simp [vecDot, hBz]
    · intro h
      change B.mulVec z = 0
      have hsq : ∑ i, (B.mulVec z i) ^ 2 = 0 := by
        have h0 := h (B.transpose.mulVec (B.mulVec z)) ⟨B.mulVec z, rfl⟩
        have h1 : vecDot z (B.transpose.mulVec (B.mulVec z)) = vecDot (B.mulVec z) (B.mulVec z) := by
          rw [vecDot_mulVec_transpose, Matrix.transpose_transpose]
        rw [h1] at h0
        simpa [vecDot, sq] using h0
      ext i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (B.mulVec z j))).mp hsq i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hterm
  have hCu_eq : ∀ u : U, Submodule.map (Matrix.mulVecLin (C u)) V =
      Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u))) R0 := by
    intro u
    rw [hVtop]
    ext y
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, Matrix.mulVecLin_apply, R0,
      LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨B.transpose.mulVec (fun i => -(pi u i)⁻¹ * x i), ?_, ?_⟩
      · exact ⟨fun i => -(pi u i)⁻¹ * x i, rfl⟩
      · rw [hC u]
        have hdiag : (Matrix.diagonal (fun i => (pi u i)⁻¹)).mulVec x =
            fun i => (pi u i)⁻¹ * x i := by ext i; simp [Matrix.mulVec_diagonal]
        have h1 : (-Matrix.diagonal (g u) * B.transpose * Matrix.diagonal (fun i => (pi u i)⁻¹)).mulVec x =
            (Matrix.diagonal (g u)).mulVec (B.transpose.mulVec (fun i => -(pi u i)⁻¹ * x i)) := by
          rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hdiag]
          ext e
          simp only [Pi.neg_apply, Matrix.mulVec_diagonal]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        exact h1.symm
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun i => -(pi u i) * x i, ?_⟩
      have hdiag : (Matrix.diagonal (fun i => (pi u i)⁻¹)).mulVec (fun i => -(pi u i) * x i) =
          fun i => -x i := by
        ext i
        simp only [Matrix.mulVec_diagonal]
        have hpi : pi u i ≠ 0 := ne_of_gt (hpi_pos u i)
        field_simp [hpi]
      rw [hC u, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hdiag]
      ext e
      simp only [Pi.neg_apply, Matrix.mulVec_diagonal]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  set A0 : Submodule ℝ (Fin E → ℝ) := Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u0))) R0
  have hK_A0_bot : K ⊓ A0 = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzK, hzA0⟩
    rcases hzA0 with ⟨y, hyR0, rfl⟩
    have h0 := (hK_ortho _).mp hzK y hyR0
    have hsq : ∑ e, g u0 e * (y e) ^ 2 = 0 := by
      simpa [vecDot, Matrix.mulVec_diagonal, sq, mul_assoc] using h0
    have hy0 : y = 0 := by
      ext e
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ g u0 j * (y j) ^ 2 := fun j _ =>
        mul_nonneg (le_of_lt (hg_pos u0 j)) (sq_nonneg _)
      have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsq e (Finset.mem_univ e)
      rcases mul_eq_zero.mp he with hge | hye
      · exact absurd hge (ne_of_gt (hg_pos u0 e))
      · exact sq_eq_zero_iff.mp hye
    simp [hy0]
  have hfin_map_inj : ∀ (f : (Fin E → ℝ) →ₗ[ℝ] (Fin E → ℝ)) (S : Submodule ℝ (Fin E → ℝ)),
      Function.Injective f → Module.finrank ℝ (Submodule.map f S) = Module.finrank ℝ S := by
    intro f S hfinj
    have hcomp : Function.Injective (f.domRestrict S) := fun a b hab =>
      Subtype.ext (hfinj hab)
    have hr : LinearMap.range (f.domRestrict S) = Submodule.map f S := by
      ext y; simp [Submodule.mem_map]
    rw [← hr]
    exact (LinearEquiv.ofInjective (f.domRestrict S) hcomp).finrank_eq.symm
  have hfin_K_A0 : Module.finrank ℝ K + Module.finrank ℝ A0 = E := by
    have hdiag_inj : Function.Injective (Matrix.mulVecLin (Matrix.diagonal (g u0))) := by
      intro x y hxy
      ext e
      have he := congrFun hxy e
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] at he
      exact mul_left_cancel₀ (ne_of_gt (hg_pos u0 e)) he
    have hfin_A0 : Module.finrank ℝ A0 = Module.finrank ℝ R0 :=
      hfin_map_inj _ R0 hdiag_inj
    have hfin_R0 : Module.finrank ℝ R0 = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin B)) :=
      Matrix.rank_transpose B
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin B)
    rw [Module.finrank_fin_fun] at hrn
    change Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin B)) + Module.finrank ℝ A0 = E
    omega
  have hK_A0_top : K ⊔ A0 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq K A0
    rw [hK_A0_bot, finrank_bot, add_zero] at h
    rw [Module.finrank_fin_fun]
    omega
  have hW_bot_iff : W = ⊥ ↔ ∀ u : U, Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u))) R0 = A0 := by
    rw [hW_eq]
    constructor
    · intro hbot u
      set Au := Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u))) R0
      have hsub : Au ≤ A0 := by
        intro y hy
        have hmem_top : y ∈ K ⊔ A0 := by rw [hK_A0_top]; trivial
        rcases Submodule.mem_sup.mp hmem_top with ⟨k, hkK, a, haA0, hka⟩
        have hk_sum : k ∈ sumCV := by
          have hk_eq : k = y - a := by rw [← hka]; abel
          rw [hk_eq]
          have hy_sum : y ∈ sumCV := Submodule.mem_iSup_of_mem u (by rwa [hCu_eq u])
          have ha_sum : a ∈ sumCV := Submodule.mem_iSup_of_mem u0 (by rwa [hCu_eq u0])
          exact sumCV.sub_mem hy_sum ha_sum
        have hk0 : k = 0 := by
          have : k ∈ K ⊓ sumCV := ⟨hkK, hk_sum⟩
          rw [hbot] at this
          exact this
        rw [← hka, hk0, zero_add]
        exact haA0
      have hfin_eq : Module.finrank ℝ Au = Module.finrank ℝ A0 := by
        have hinj : ∀ u', Function.Injective (Matrix.mulVecLin (Matrix.diagonal (g u'))) := by
          intro u' x y hxy
          ext e
          have he := congrFun hxy e
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] at he
          exact mul_left_cancel₀ (ne_of_gt (hg_pos u' e)) he
        rw [hfin_map_inj _ R0 (hinj u), hfin_map_inj _ R0 (hinj u0)]
      exact Submodule.eq_of_le_of_finrank_eq hsub hfin_eq
    · intro hall
      have hsum_eq : sumCV = A0 := by
        apply le_antisymm
        · refine iSup_le fun u => ?_
          rw [hCu_eq u, hall u]
        · exact le_iSup_of_le u0 (by rw [hCu_eq u0])
      rw [hsum_eq, hK_A0_bot]
  rw [hW_bot_iff]
  have hpres_iff : ∀ u : U,
      Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u))) R0 = A0 ↔
        ∀ z ∈ K, (fun e => (g u e / g u0 e) * z e) ∈ K := by
    intro u
    let r : Fin E → ℝ := fun e => g u e / g u0 e
    have hr_pos : ∀ e, 0 < r e := fun e => div_pos (hg_pos u e) (hg_pos u0 e)
    have hAu_eq : Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u))) R0 = A0 ↔
        Submodule.map (Matrix.mulVecLin (Matrix.diagonal r)) R0 = R0 := by
      constructor
      · intro hEq
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hmem : (Matrix.diagonal (g u)).mulVec w ∈ A0 := by
            rw [← hEq]; exact ⟨w, hw, rfl⟩
          rcases hmem with ⟨v, hv, hgv⟩
          have hvw : (Matrix.diagonal r).mulVec w = v := by
            ext e
            have he := congrFun hgv e
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, r] at he ⊢
            have hg0 : g u0 e ≠ 0 := ne_of_gt (hg_pos u0 e)
            field_simp [hg0]
            linarith
          rw [Matrix.mulVecLin_apply, hvw]; exact hv
        · intro hy
          have hmem : (Matrix.diagonal (g u0)).mulVec y ∈
              Submodule.map (Matrix.mulVecLin (Matrix.diagonal (g u))) R0 := by
            rw [hEq]; exact ⟨y, hy, rfl⟩
          rcases hmem with ⟨w, hw, hgw⟩
          refine ⟨w, hw, ?_⟩
          ext e
          have he := congrFun hgw e
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, r] at he ⊢
          have hg0 : g u0 e ≠ 0 := ne_of_gt (hg_pos u0 e)
          field_simp [hg0]
          linarith
      · intro hEq
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(Matrix.diagonal r).mulVec w, ?_, ?_⟩
          · rw [← hEq]; exact ⟨w, hw, rfl⟩
          · ext e
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, r]
            have hg0 : g u0 e ≠ 0 := ne_of_gt (hg_pos u0 e)
            field_simp [hg0]
        · rintro ⟨v, hv, rfl⟩
          have hv' : v ∈ Submodule.map (Matrix.mulVecLin (Matrix.diagonal r)) R0 := by
            rwa [hEq]
          rcases hv' with ⟨w, hw, hvw⟩
          refine ⟨w, hw, ?_⟩
          ext e
          have he := congrFun hvw e
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, r] at he ⊢
          have hg0 : g u0 e ≠ 0 := ne_of_gt (hg_pos u0 e)
          rw [← he]; field_simp [hg0]
    rw [hAu_eq]
    constructor
    · intro hR0 z hz
      rw [hK_ortho]
      intro y hy
      have hry : (fun e => r e * y e) ∈ R0 := by
        rw [← hR0]
        exact ⟨y, hy, by ext e; simp [Matrix.mulVec_diagonal]⟩
      have h0 := (hK_ortho z).mp hz _ hry
      simpa [vecDot, mul_assoc, mul_left_comm, mul_comm] using h0
    · intro hKpres
      have hsub : Submodule.map (Matrix.mulVecLin (Matrix.diagonal r)) R0 ≤ R0 := by
        rintro _ ⟨y, hy, rfl⟩
        by_contra hnot
        have hmem_top : (Matrix.diagonal r).mulVec y ∈ K ⊔ R0 := by
          have hKR0_bot : K ⊓ R0 = ⊥ := by
            rw [eq_bot_iff]
            intro z ⟨hzK, hzR0⟩
            have h0 := (hK_ortho z).mp hzK z hzR0
            ext e
            have hnn : ∀ j ∈ Finset.univ, 0 ≤ z j * z j := fun j _ => mul_self_nonneg (z j)
            have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 e (Finset.mem_univ e)
            exact mul_self_eq_zero.mp he
          have hKR0_top : K ⊔ R0 = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have h := Submodule.finrank_sup_add_finrank_inf_eq K R0
            rw [hKR0_bot, finrank_bot, add_zero] at h
            have hfin_R0 : Module.finrank ℝ R0 = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin B)) :=
              Matrix.rank_transpose B
            have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin B)
            rw [Module.finrank_fin_fun] at hrn ⊢
            have hKeq : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin B)) := rfl
            omega
          rw [hKR0_top]; trivial
        rcases Submodule.mem_sup.mp hmem_top with ⟨k, hkK, y', hy'R0, hky⟩
        have hk_dot : vecDot k ((Matrix.diagonal r).mulVec y) = 0 := by
          have hrk := hKpres k hkK
          have h0 := (hK_ortho _).mp hrk y hy
          simpa [vecDot, Matrix.mulVec_diagonal, mul_assoc, mul_left_comm, mul_comm] using h0
        have hk_sq : vecDot k k = 0 := by
          have hky' := (hK_ortho k).mp hkK y' hy'R0
          have hadd : vecDot k ((Matrix.diagonal r).mulVec y) = vecDot k k + vecDot k y' := by
            have hky2 : (Matrix.diagonal r).mulVec y = k + y' := hky.symm
            rw [hky2]
            simp [vecDot, mul_add, Finset.sum_add_distrib]
          linarith
        have hk0 : k = 0 := by
          ext e
          have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (k j))).mp hk_sq e (Finset.mem_univ e)
          exact mul_self_eq_zero.mp he
        apply hnot
        have hky2 : (Matrix.diagonal r).mulVec y = k + y' := hky.symm
        rw [Matrix.mulVecLin_apply, hky2, hk0, zero_add]
        exact hy'R0
      have hinj : Function.Injective (Matrix.mulVecLin (Matrix.diagonal r)) := by
        intro x y hxy
        ext e
        have he := congrFun hxy e
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] at he
        exact mul_left_cancel₀ (ne_of_gt (hr_pos e)) he
      exact Submodule.eq_of_le_of_finrank_eq hsub (hfin_map_inj _ R0 hinj)
  constructor
  · intro hall u z hms e₁ e₂ he₁ he₂
    have hKpres := (hpres_iff u).mp (hall u)
    let r : Fin E → ℝ := fun e => g u e / g u0 e
    let w : Fin E → ℝ := fun e => (r e - r e₁) * z e
    have hwK : w ∈ K := by
      have h1 := hKpres z hms.1
      have h2 := K.smul_mem (r e₁) hms.1
      have hwEq : w = (fun e => r e * z e) - r e₁ • z := by
        ext e; simp [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hwEq]
      exact K.sub_mem h1 h2
    have hsub : ∀ e, w e ≠ 0 → z e ≠ 0 := by
      intro e hwe hze
      exact hwe (by simp [w, hze])
    rcases hms.2.2 w hwK hsub with hw0 | hfull
    · have h0 : w e₂ = 0 := congrFun hw0 e₂
      simp only [w, mul_eq_zero] at h0
      rcases h0 with hsub0 | hz0
      · linarith
      · exact absurd hz0 he₂
    · have := hfull e₁ he₁
      simp [w] at this
  · intro hmin u
    rw [hpres_iff u]
    exact scaled_mem_of_min_support K (fun e => g u e / g u0 e) (hmin u)

theorem convex_closure_from_block_approximation_proof
    {m : ℕ} (A : Set (Fin m → ℝ))
    (hApprox : ∀ a b : Fin m → ℝ, a ∈ A → b ∈ A → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ T : ℝ, 0 < T →
        ∃ x ∈ A, ∀ i, |x i - ((1 - t) * a i + t * b i)| ≤ C0 / T) :
    Convex ℝ (closure A) ∧
    (∀ (a : Fin m → ℝ) (ε : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ)),
      0 < ε →
      (∀ z, (∀ i, |z i - a i| ≤ ε) → ∀ i, |F z i - z i| ≤ ε) →
      (∀ z, (∀ i, |z i - a i| ≤ ε) → ∀ i, |(z i + a i - F z i) - a i| ≤ ε) ∧
      (∀ z, (fun i => z i + a i - F z i) = z ↔ F z = a)) := by
  refine ⟨?_, ?_⟩
  · have hseg : ∀ a ∈ A, ∀ b ∈ A, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (1 - t) • a + t • b ∈ closure A := by
      intro a ha b hb t ht0 ht1
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases hApprox a b ha hb t ht0 ht1 with ⟨C0, hC0, hT⟩
      let T : ℝ := (C0 + 1) / ε
      have hTpos : 0 < T := div_pos (by linarith) hε
      rcases hT T hTpos with ⟨x, hxA, hxbd⟩
      refine ⟨x, hxA, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, abs_sub_comm]
      have h1 : |x i - ((1 - t) * a i + t * b i)| ≤ C0 / T := hxbd i
      have h2 : C0 / T < ε := by
        dsimp only [T]
        rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C0 + 1)]
        nlinarith
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using lt_of_le_of_lt h1 h2
    intro a ha b hb s t hs ht hst
    have hs1 : s = 1 - t := by linarith
    subst hs1
    have ht1 : t ≤ 1 := by linarith
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    rcases Metric.mem_closure_iff.mp ha (ε / 3) hε3 with ⟨a', ha'A, hda⟩
    rcases Metric.mem_closure_iff.mp hb (ε / 3) hε3 with ⟨b', hb'A, hdb⟩
    have hmid := hseg a' ha'A b' hb'A t ht ht1
    rcases Metric.mem_closure_iff.mp hmid (ε / 3) hε3 with ⟨x, hxA, hdx⟩
    refine ⟨x, hxA, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i
    have hi_a : |a i - a' i| < ε / 3 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hε3).mp hda i
    have hi_b : |b i - b' i| < ε / 3 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hε3).mp hdb i
    have hi_x : |((1 - t) * a' i + t * b' i) - x i| < ε / 3 := by
      simpa [Real.dist_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (dist_pi_lt_iff hε3).mp hdx i
    have hdiff : ((1 - t) * a i + t * b i) - x i =
        (1 - t) * (a i - a' i) + t * (b i - b' i) + (((1 - t) * a' i + t * b' i) - x i) := by
      ring
    rw [Real.dist_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hdiff]
    have htri1 := abs_add_le ((1 - t) * (a i - a' i) + t * (b i - b' i))
      (((1 - t) * a' i + t * b' i) - x i)
    have htri2 := abs_add_le ((1 - t) * (a i - a' i)) (t * (b i - b' i))
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht] at htri2
    nlinarith
  · intro a ε F hε hF
    refine ⟨fun z hz i => ?_, fun z => ?_⟩
    · have h1 : (z i + a i - F z i) - a i = -(F z i - z i) := by ring
      rw [h1, abs_neg]
      exact hF z hz i
    · constructor
      · intro h
        ext i
        have hi := congrFun h i
        linarith
      · intro h
        ext i
        have hi := congrFun h i
        linarith

theorem kn_two_level_nullity_and_three_hold_area_law_proof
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
      circSubspace n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B lam lam'
    ext i j
    simp [wedgeMat]
    ring
  · intro k w q _ _ _ qbar pibar i j
    dsimp only [qbar, pibar]
    ring
  · intro A B C a b c hne
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have hne' : 1 - c * b * a ≠ 0 := by
        have : 1 - c * b * a = 1 - a * b * c := by ring
        rw [this]; exact hne
      field_simp [hne, hne']
      ring
    · ext i j
      simp only [wedgeMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hne]
      ring
    · ext i j
      simp only [wedgeMat, Matrix.of_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      have hne' : 1 - b * a * c ≠ 0 := by rwa [mul_comm b a]
      field_simp [hne, hne']
      ring
  · intro u hu
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro J ⟨a, b, rfl⟩
      have hpi_sum : ∀ x : ℝ, ∑ i : Fin n, logLinPi n x i = 1 := by
        intro x
        simp only [logLinPi, ← Finset.sum_div]
        have hpos : 0 < ∑ r : Fin n, logLinQ n x r := by
          have hmem : k0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k0
          exact lt_of_lt_of_le (Real.exp_pos _)
            (Finset.single_le_sum (f := fun r => logLinQ n x r) (fun r _ => le_of_lt (Real.exp_pos _)) hmem)
        exact div_self (ne_of_gt hpos)
      refine ⟨fun i j => by simp [wedgeMat], fun i => ?_⟩
      simp only [wedgeMat, Matrix.of_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hpi_sum, sub_self, mul_zero, zero_mul]
    · intro J hJ
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => logLinQ n (u j) i
      have hMt : M.transpose = Matrix.vandermonde (fun j => Real.exp (u j)) := by
        ext j i
        simp only [M, Matrix.transpose_apply, Matrix.of_apply, Matrix.vandermonde_apply,
          logLinQ, ← Real.exp_nat_mul]
      have hMdet : M.det ≠ 0 := by
        rw [← Matrix.det_transpose, hMt, Matrix.det_vandermonde]
        rw [Finset.prod_ne_zero_iff]
        intro i _
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        rw [Finset.mem_Ioi] at hj
        apply sub_ne_zero.mpr
        intro heq
        exact ne_of_gt hj (hu (Real.exp_injective heq))
      let Z : Fin n → ℝ := fun j => ∑ r : Fin n, logLinQ n (u j) r
      have hZ_pos : ∀ j, 0 < Z j := fun j =>
        lt_of_lt_of_le (Real.exp_pos _)
          (Finset.single_le_sum (fun r _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ k0))
      let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => logLinPi n (u j) i
      have hP_eq : P = M * Matrix.diagonal (fun j => (Z j)⁻¹) := by
        ext i j
        simp [P, M, Z, logLinPi, Matrix.mul_diagonal, div_eq_mul_inv]
      have hPdet : IsUnit P.det := by
        rw [hP_eq, Matrix.det_mul, Matrix.det_diagonal]
        refine isUnit_iff_ne_zero.mpr (mul_ne_zero hMdet ?_)
        rw [Finset.prod_ne_zero_iff]
        intro j _
        exact inv_ne_zero (ne_of_gt (hZ_pos j))
      let Pinv : Matrix (Fin n) (Fin n) ℝ := P⁻¹
      have hPPinv : P * Pinv = 1 := Matrix.mul_nonsing_inv P hPdet
      have hPinvP : Pinv * P = 1 := Matrix.nonsing_inv_mul P hPdet
      have hP_col : ∀ j, ∑ i, P i j = 1 := by
        intro j
        simp only [P, Matrix.of_apply, logLinPi, ← Finset.sum_div]
        exact div_self (ne_of_gt (hZ_pos j))
      have hPinv_col : ∀ j, ∑ i, Pinv i j = 1 := by
        intro j
        have h1 : ∑ a, (∑ i, Pinv i a) * P a j = ∑ i, (Pinv * P) i j := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_comm
        have h2 : ∑ i, (Pinv * P) i j = 1 := by
          rw [hPinvP]
          simp [Matrix.one_apply]
        have h3 : ∀ k, ∑ a, Pinv a k = ∑ i, (1 : Fin n → ℝ) i * Pinv i k := by
          intro k; simp
        -- Better: 1^T = 1^T * (P * Pinv) = (1^T * P) * Pinv = 1^T * Pinv
        have h4 : ∑ i, (P * Pinv) i j = 1 := by
          rw [hPPinv]; simp [Matrix.one_apply]
        calc ∑ i, Pinv i j
            = ∑ a, (∑ i, P i a) * Pinv a j := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hP_col a, one_mul]
          _ = ∑ i, ∑ a, P i a * Pinv a j := by
                simp only [Finset.sum_mul]
                exact Finset.sum_comm
          _ = ∑ i, (P * Pinv) i j := rfl
          _ = 1 := h4
      let A : Matrix (Fin n) (Fin n) ℝ := Pinv * J * Pinv.transpose
      have hA_skew : ∀ a b, A b a = -A a b := by
        intro a b
        have hJt : J.transpose = -J := by ext i j; exact hJ.1 i j
        have hAt : A.transpose = -A := by
          simp [A, Matrix.transpose_mul, Matrix.transpose_transpose, hJt, Matrix.mul_assoc]
        exact congrFun (congrFun hAt a) b
      have hA_row : ∀ a, ∑ b, A a b = 0 := by
        intro a
        have hJsum : ∀ i, ∑ j, J i j = 0 := hJ.2
        have hsum' : ∑ b, A a b = ∑ i, Pinv a i * ∑ j, J i j * ∑ b, Pinv b j := by
          calc ∑ b, A a b
              = ∑ b, ∑ j, ∑ i, (Pinv a i * J i j) * Pinv b j := by
                  simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            _ = ∑ j, ∑ b, ∑ i, (Pinv a i * J i j) * Pinv b j := Finset.sum_comm
            _ = ∑ j, ∑ i, ∑ b, (Pinv a i * J i j) * Pinv b j := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ b, Pinv a i * (J i j * Pinv b j) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                    Finset.sum_congr rfl fun b _ => by ring
            _ = ∑ i, Pinv a i * ∑ j, J i j * ∑ b, Pinv b j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
        rw [hsum']
        refine Finset.sum_eq_zero fun i _ => ?_
        have hinner : ∑ j, J i j * ∑ b, Pinv b j = 0 := by
          trans ∑ j, J i j
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hPinv_col j, mul_one]
          · exact hJsum i
        rw [hinner, mul_zero]
      have hA_col : ∀ b, ∑ a, A a b = 0 := by
        intro b
        have h0 := hA_row b
        have : ∑ a, A a b = -(∑ a, A b a) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by linarith [hA_skew b a]
        linarith
      have hJ_recon : J = ∑ a : Fin n, ∑ b : Fin n,
          (((1 : ℝ) / 2) * A a b) •
            wedgeMat (fun i => logLinPi n (u a) i - logLinPi n (u k0) i)
              (fun i => logLinPi n (u b) i - logLinPi n (u k0) i) := by
        have hPAP : P * A * P.transpose = J := by
          dsimp only [A]
          calc P * (Pinv * J * Pinv.transpose) * P.transpose
              = (P * Pinv) * J * (Pinv.transpose * P.transpose) := by
                  simp only [Matrix.mul_assoc]
            _ = 1 * J * (P * Pinv).transpose := by rw [← Matrix.transpose_mul]; rw [hPPinv]
            _ = J := by rw [hPPinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        ext i j
        have h1 : J i j = ∑ a, ∑ b, A a b * (P i a * P j b) := by
          rw [← hPAP]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
        have h2 : J i j = ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) * (P i a * P j b - P j a * P i b) := by
          have hswap : ∑ a, ∑ b, A a b * (P j a * P i b) = -(∑ a, ∑ b, A a b * (P i a * P j b)) := by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hA_skew a b]; ring
          have hexp : ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) * (P i a * P j b - P j a * P i b) =
              ((1 : ℝ) / 2) * (∑ a, ∑ b, A a b * (P i a * P j b)) -
                ((1 : ℝ) / 2) * (∑ a, ∑ b, A a b * (P j a * P i b)) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
          rw [hexp, hswap, ← h1]
          ring
        rw [h2]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wedgeMat, Matrix.of_apply]
        have hzero :
            ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) *
              ((P i a - P i k0) * (P j b - P j k0) - (P j a - P j k0) * (P i b - P i k0) -
                (P i a * P j b - P j a * P i b)) = 0 := by
          have hsplit : ∀ a b,
              (((1 : ℝ) / 2) * A a b) *
                ((P i a - P i k0) * (P j b - P j k0) - (P j a - P j k0) * (P i b - P i k0) -
                  (P i a * P j b - P j a * P i b)) =
              (((1 : ℝ) / 2) * A a b) * (-P i a * P j k0 + P j a * P i k0) +
              (((1 : ℝ) / 2) * A a b) * (-P i k0 * P j b + P j k0 * P i b) := by
            intro a b; ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hT1 : ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) * (-P i a * P j k0 + P j a * P i k0) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hA_row a, mul_zero, zero_mul]
          have hT2 : ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) * (-P i k0 * P j b + P j k0 * P i b) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, hA_col b, mul_zero, zero_mul]
          rw [hT1, hT2, add_zero]
        have hdiff :
            (∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) *
              ((P i a - P i k0) * (P j b - P j k0) - (P j a - P j k0) * (P i b - P i k0))) -
            (∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) * (P i a * P j b - P j a * P i b)) = 0 := by
          simp only [← Finset.sum_sub_distrib, ← mul_sub]
          exact hzero
        have : ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) * (P i a * P j b - P j a * P i b) =
            ∑ a, ∑ b, (((1 : ℝ) / 2) * A a b) *
              ((P i a - P i k0) * (P j b - P j k0) - (P j a - P j k0) * (P i b - P i k0)) := by
          linarith
        simpa [P] using this
      rw [hJ_recon]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, rfl⟩)

end DynamicCatalysis
