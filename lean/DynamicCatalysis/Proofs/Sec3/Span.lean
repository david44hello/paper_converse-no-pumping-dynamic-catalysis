-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec3.Basic
public import DynamicCatalysis.Proofs.Sec2.Synthesis
public import DynamicCatalysis.Proofs.Sec2.DetailedBalance

/-! # Theorem 3.1 (3): three holds span the cycle space of the complete graph -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ}

/-! ## The cycle space of the complete graph -/

lemma mem_circulations_top {J : Fin n → Fin n → ℝ} :
    J ∈ circulations (⊤ : SimpleGraph (Fin n)) ↔ (∀ i j, J j i = -J i j) ∧ ∀ i, ∑ j, J i j = 0 := by
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun i j h => ?_, h3⟩
    have hij : i = j := by by_contra hne; exact h hne
    subst hij
    have := h1 i i; linarith

lemma wedge_mem_circulations {v w : Vec n} (hv : ∑ i, v i = 0) (hw : ∑ i, w i = 0) :
    wedge v w ∈ circulations (⊤ : SimpleGraph (Fin n)) := by
  refine mem_circulations_top.2 ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [wedge]; ring
  · simp only [wedge, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv, hw, mul_zero, zero_mul,
      sub_self]

/-- A skew function is the sum of the wedges of unit vectors. -/
lemma skew_eq_sum {J : Fin n → Fin n → ℝ} (h : ∀ i j, J j i = -J i j) :
    J = ∑ i, ∑ j, (J i j / 2) • wedge (Pi.single i 1) (Pi.single j 1) := by
  ext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wedge, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, J i j / 2 * ((if a = i then (1 : ℝ) else 0) * if b = j then 1 else 0) = J a b / 2 := by
    simp [Finset.sum_ite_eq, mul_ite, ite_mul]
  have h2 : ∑ i, ∑ j, J i j / 2 * ((if b = i then (1 : ℝ) else 0) * if a = j then 1 else 0) = J b a / 2 := by
    simp [Finset.sum_ite_eq, mul_ite, ite_mul]
  rw [h1, h2, h a b]; ring

lemma wedge_add_left (u v w : Vec n) : wedge (u + v) w = wedge u w + wedge v w := by
  ext i j; simp only [wedge, Pi.add_apply]; ring

lemma wedge_smul_left (c : ℝ) (v w : Vec n) : wedge (c • v) w = c • wedge v w := by
  ext i j; simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring

lemma wedge_swap (v w : Vec n) : wedge v w = -wedge w v := by
  ext i j; simp only [wedge, Pi.neg_apply]; ring

lemma wedge_self (v : Vec n) : wedge v v = 0 := by ext i j; simp [wedge, mul_comm]

/-- `v ↦ v ∧ w` as a linear map. -/
def wedgeL (w : Vec n) : Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun v := wedge v w
  map_add' u v := wedge_add_left u v w
  map_smul' c v := wedge_smul_left c v w

/-- The wedges of a spanning family of a space of vectors contain all wedges of the space. -/
lemma wedge_mem_span {ι : Type*} (e : ι → Vec n) (S : Submodule ℝ (Fin n → Fin n → ℝ))
    (h : ∀ i j, wedge (e i) (e j) ∈ S) {v w : Vec n} (hv : v ∈ Submodule.span ℝ (range e))
    (hw : w ∈ Submodule.span ℝ (range e)) : wedge v w ∈ S := by
  have h1 : ∀ i, wedge v (e i) ∈ S := fun i => by
    have : Submodule.span ℝ (range e) ≤ S.comap (wedgeL (e i)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩; exact h k i
    exact this hv
  have h2 : Submodule.span ℝ (range e) ≤ S.comap (wedgeL v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    change wedge (e k) v ∈ S
    rw [wedge_swap]; exact S.neg_mem (h1 k)
  have h3 : wedge w v ∈ S := h2 hw
  rw [wedge_swap]; exact S.neg_mem h3

/-- Every circulation is a combination of wedges of vectors of sum zero. -/
lemma circulations_le_of_wedges (hn : 1 ≤ n) (S : Submodule ℝ (Fin n → Fin n → ℝ))
    (h : ∀ v w : Vec n, ∑ i, v i = 0 → ∑ i, w i = 0 → wedge v w ∈ S) :
    circulations (⊤ : SimpleGraph (Fin n)) ≤ S := by
  intro J hJ
  obtain ⟨h1, h2⟩ := mem_circulations_top.1 hJ
  let o : Vec n := Pi.single ⟨0, hn⟩ 1
  let e : Fin n → Vec n := fun i => Pi.single i 1 - o
  have he : ∀ i, ∑ k, e i k = 0 := fun i => (isProb_single i).sub_sum (isProb_single _)
  have key : J = ∑ i, ∑ j, (J i j / 2) • wedge (e i) (e j) := by
    have h3 : ∀ i j, wedge (e i) (e j) = wedge (Pi.single i 1) (Pi.single j 1) -
        wedge (Pi.single i 1) o - wedge o (Pi.single j 1) := by
      intro i j; ext a b; simp only [e, wedge, Pi.sub_apply]; ring
    simp only [h3, smul_sub, Finset.sum_sub_distrib]
    rw [← skew_eq_sum h1]
    have h4 : ∑ i, ∑ j, (J i j / 2) • wedge (Pi.single i 1) o = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_smul, ← Finset.sum_div, h2 i, zero_div, zero_smul]
    have h5 : ∑ i, ∑ j, (J i j / 2) • wedge o (Pi.single j 1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_smul, ← Finset.sum_div]
      have : ∑ i, J i j = 0 := by
        have h6 : ∑ i, J i j = -∑ i, J j i := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => h1 j i
        rw [h6, h2 j, neg_zero]
      rw [this, zero_div, zero_smul]
    rw [h4, h5, sub_zero, sub_zero]
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => S.smul_mem _ (h _ _ (he i) (he j))

/-- The entries `(i, j)` with `i < j` below the last index determine a circulation. -/
lemma finrank_circulations_top (hn : 1 ≤ n) :
    Module.finrank ℝ (circulations (⊤ : SimpleGraph (Fin n))) = (n - 1).choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let P := {x : Fin m × Fin m // x.1 < x.2}
  -- restriction to the pairs below the last index
  let R : circulations (⊤ : SimpleGraph (Fin (m + 1))) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun J x => J.1 x.1.1.castSucc x.1.2.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨J, hJ⟩ h
    obtain ⟨h1, h2⟩ := mem_circulations_top.1 hJ
    have h3 : ∀ i j : Fin m, i < j → J i.castSucc j.castSucc = 0 := fun i j hij => congrFun h ⟨(i, j), hij⟩
    have h4 : ∀ i j : Fin m, J i.castSucc j.castSucc = 0 := by
      intro i j
      rcases lt_trichotomy i j with h5 | h5 | h5
      · exact h3 i j h5
      · subst h5; have := h1 i.castSucc i.castSucc; linarith
      · rw [h1 j.castSucc i.castSucc, h3 j i h5, neg_zero]
    have h5 : ∀ i : Fin m, J i.castSucc (Fin.last m) = 0 := by
      intro i
      have h6 := h2 i.castSucc
      rw [Fin.sum_univ_castSucc] at h6
      simpa [h4] using h6
    apply Subtype.ext
    ext i j
    change J i j = 0
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · have := h1 (Fin.last m) (Fin.last m); linarith
      · rw [h1 j.castSucc (Fin.last m), h5, neg_zero]
    · refine Fin.lastCases (h5 i) (fun j => h4 i j) j
  have hsurj : Function.Surjective R := by
    intro x
    -- extend by skew symmetry, then close with the last index
    let a : Fin m → Fin m → ℝ := fun i j => if h : i < j then x ⟨(i, j), h⟩ else
      if h : j < i then -x ⟨(j, i), h⟩ else 0
    have ha : ∀ i j, a j i = -a i j := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [a, h, not_lt.2 h.le]
      · subst h; simp [a]
      · simp [a, h, not_lt.2 h.le]
    let J : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
      Fin.lastCases (Fin.lastCases 0 (fun j => ∑ k, a j k) j)
        (fun i => Fin.lastCases (-∑ k, a i k) (fun j => a i j) j) i
    have J1 : ∀ i j : Fin m, J i.castSucc j.castSucc = a i j := fun i j => by simp [J]
    have J2 : ∀ i : Fin m, J i.castSucc (Fin.last m) = -∑ k, a i k := fun i => by simp [J]
    have J3 : ∀ j : Fin m, J (Fin.last m) j.castSucc = ∑ k, a j k := fun j => by simp [J]
    have J4 : J (Fin.last m) (Fin.last m) = 0 := by simp [J]
    have hJ : J ∈ circulations (⊤ : SimpleGraph (Fin (m + 1))) := by
      refine mem_circulations_top.2 ⟨fun i j => ?_, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · rw [J4, neg_zero]
          · rw [J2, J3]
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · rw [J2, J3, neg_neg]
          · rw [J1, J1]; exact ha i j
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.sum_univ_castSucc, J4, add_zero]
          simp only [J3]
          have h1 : ∑ j, ∑ k, a j k = -∑ j, ∑ k, a j k := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun k _ => ha j k
          linarith
        · rw [Fin.sum_univ_castSucc, J2]; simp only [J1]; ring
    refine ⟨⟨J, hJ⟩, ?_⟩
    ext ⟨⟨i, j⟩, hij⟩
    change J i.castSucc j.castSucc = _
    rw [J1]; simp only [a]; rw [dite_eq_left hij]
  rw [(LinearEquiv.ofBijective R ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have h1 : Fintype.card P = (Finset.univ.filter fun x : Fin m × Fin m => x.1 < x.2).card :=
    Fintype.card_subtype _
  rw [h1, Nat.add_sub_cancel]
  have h2 := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [← h2]
  refine Finset.card_bij (fun x _ => {x.1, x.2}) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hx.2.ne⟩
  · rintro ⟨a, b⟩ hx ⟨c, d⟩ hy h
    rw [Finset.mem_filter] at hx hy
    have hab : a < b := hx.2
    have hcd : c < d := hy.2
    have h3 : a ∈ ({c, d} : Finset (Fin m)) := by rw [← h]; simp
    have h4 : b ∈ ({c, d} : Finset (Fin m)) := by rw [← h]; simp
    have h5 : c ∈ ({a, b} : Finset (Fin m)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3 h4 h5
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · exact absurd (h3.trans h4.symm) hab.ne
    · rw [h3, h4]
    · rw [h3, h4] at hab; exact absurd (hab.trans hcd) (lt_irrefl _)
    · exact absurd (h3.trans h4.symm) hab.ne
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs.2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), by simp [h], rfl⟩
    · exact ⟨(b, a), by simp [h], Finset.pair_comm _ _⟩

/-! ## The equilibria of `n` distinct levels -/

/-- The weights of `n` distinct levels of either family are linearly independent. -/
lemma levels_independent (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n) {level : Fin n → ℝ}
    (hlevel : Function.Injective level) : LinearIndependent ℝ fun k => q (level k) := by
  -- both families are Vandermonde up to positive factors of rows and columns
  obtain ⟨x, hx, r, hr, c, hc, h⟩ : ∃ x : Fin n → ℝ, Function.Injective x ∧ ∃ r : Fin n → ℝ, (∀ k, r k ≠ 0) ∧
      ∃ c : Fin n → ℝ, (∀ j, c j ≠ 0) ∧ ∀ k j, q (level k) j = r k * x k ^ (j : ℕ) * c j := by
    rcases hq with rfl | rfl
    · refine ⟨fun k => Real.exp (level k), fun a b h => hlevel (Real.exp_injective h), fun _ => 1,
        fun _ => one_ne_zero, fun _ => 1, fun _ => one_ne_zero, fun k j => ?_⟩
      rw [logLinear, Real.exp_nat_mul]; ring
    · by_cases hn : n = 0
      · subst hn
        exact ⟨fun _ => 0, fun a => a.elim0, fun _ => 1, fun _ => one_ne_zero, fun _ => 1,
          fun _ => one_ne_zero, fun k => k.elim0⟩
      have hn1 : 1 ≤ n := by omega
      set κ := Real.log (16 * n) with hκ
      have hκ0 : 0 < κ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        exact Real.log_pos (by linarith)
      refine ⟨fun k => Real.exp (2 * κ * level k), fun a b h => hlevel ?_,
        fun k => Real.exp (2 * κ * level k) / ∑ r : Fin n, Real.exp (κ * (2 * ((r : ℝ) + 1) * level k -
          ((r : ℝ) + 1) ^ 2)), fun k => ?_, fun j => Real.exp (-(κ * ((j : ℝ) + 1) ^ 2)),
        fun j => (Real.exp_pos _).ne', fun k j => ?_⟩
      · have h1 := Real.exp_injective h
        have h2 : 2 * κ ≠ 0 := by positivity
        exact mul_left_cancel₀ h2 h1
      · exact (div_pos (Real.exp_pos _) (gaussian_sum_pos hn1 (level k))).ne'
      · rw [gaussian, ← Real.exp_nat_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add,
          ← Real.exp_add]
        congr 2
        ring
  have hdet : (Matrix.of fun k j => q (level k) j : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by
    have h1 : (Matrix.of fun k j => q (level k) j : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal r * Matrix.vandermonde x * Matrix.diagonal c := by
      ext k j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vandermonde_apply, Matrix.of_apply, h]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr k)
      (Matrix.det_vandermonde_ne_zero_iff.2 hx)) (Finset.prod_ne_zero_iff.2 fun j _ => hc j)
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- The differences of the equilibria of `n` levels span the vectors of sum zero. -/
lemma equilibria_span (hn : 1 ≤ n) {e : Fin n → Vec n} (he : ∀ k, IsProb (e k))
    (hli : LinearIndependent ℝ e) (k₀ : Fin n) {v : Vec n} (hv : ∑ i, v i = 0) :
    v ∈ Submodule.span ℝ (range fun k => e k - e k₀) := by
  have h1 : Submodule.span ℝ (range e) = ⊤ := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have h2 : v ∈ Submodule.span ℝ (range e) := by rw [h1]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h2
  have h3 : ∑ k, c k = 0 := by
    have h4 := congrArg (fun x : Vec n => ∑ i, x i) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
    rw [Finset.sum_comm, hv] at h4
    simpa [← Finset.mul_sum, (he _).2] using h4
  have h5 : v = ∑ k, c k • (e k - e k₀) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h3, zero_smul, sub_zero, hc]
  rw [h5]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma frobenius_nonneg (J : Fin n → Fin n → ℝ) : 0 ≤ frobenius J := Real.sqrt_nonneg _

lemma abs_entry_le_frobenius (J : Fin n → Fin n → ℝ) (i j : Fin n) : |J i j| ≤ frobenius J := by
  refine Real.abs_le_sqrt ?_
  have h1 := Finset.single_le_sum (f := fun j => J i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, J i j ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

lemma norm_le_frobenius (J : Fin n → Fin n → ℝ) : ‖J‖ ≤ frobenius J := by
  refine (pi_norm_le_iff_of_nonneg (frobenius_nonneg J)).2 fun i => ?_
  exact (pi_norm_le_iff_of_nonneg (frobenius_nonneg J)).2 fun j => abs_entry_le_frobenius J i j

lemma edgeCurrent_norm_le {A : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : ∀ i j, |A i j| ≤ B) (p : Vec n) :
    ‖edgeCurrent A p‖ ≤ 2 * B * l1 p := by
  have hl := l1_nonneg p
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : edgeCurrent A p = 0 := by ext i; exact i.elim0
    rw [this]; simp [l1]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, h0⟩ ⟨0, h0⟩)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [edgeCurrent_apply, Real.norm_eq_abs]
  calc |p i * A j i - p j * A i j| ≤ |p i * A j i| + |p j * A i j| := abs_sub _ _
    _ ≤ l1 p * B + l1 p * B := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (abs_le_l1 p i) (hB j i) (abs_nonneg _) hl)
          (mul_le_mul (abs_le_l1 p j) (hB i j) (abs_nonneg _) hl)
    _ = 2 * B * l1 p := by ring

/-- The total current of a word is skew, and its divergence is the change of the state. -/
lemma totalCurrent {U : Type*} {Q : U → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ u, IsGenerator (Q u))
    (w : Word U) (p : Vec n) :
    totalOutput Q (fun u => edgeCurrent (Q u)) w p ∈ skewOn (⊤ : SimpleGraph (Fin n)) ∧
      divergence n (totalOutput Q (fun u => edgeCurrent (Q u)) w p) = finalState Q w p - p := by
  induction w generalizing p with
  | nil => exact ⟨Submodule.zero_mem _, by simp [totalOutput, finalState]⟩
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := ih (flow (Q a.1) a.2 p)
    have hskew : ∀ v, edgeCurrent (Q a.1) v ∈ skewOn (⊤ : SimpleGraph (Fin n)) := fun v => by
      refine ⟨fun i j => ?_, fun i j h => ?_⟩
      · simp only [edgeCurrent_apply]; ring
      · have hij : i = j := by by_contra hne; exact h hne
        subst hij; simp [edgeCurrent_apply]
    refine ⟨Submodule.add_mem _ (integral_mem_submodule _ (continuous_comp_flow _ _ _)
      (fun s => hskew _) _ _) h1, ?_⟩
    rw [totalOutput, map_add, h2, finalState]
    have h3 := (LinearMap.toContinuousLinearMap (divergence n)).intervalIntegral_comp_comm
      ((continuous_comp_flow (Q a.1) (edgeCurrent (Q a.1)) p).intervalIntegrable (μ := volume) 0 (a.2 : ℝ))
    have h4 : ∀ s, (LinearMap.toContinuousLinearMap (divergence n)) (edgeCurrent (Q a.1) (flow (Q a.1) s p)) =
        Q a.1 *ᵥ flow (Q a.1) s p := fun s => divergence_edgeCurrent (hQ a.1) _
    simp only [h4] at h3
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (a.2 : ℝ))
      (fun t _ => hasDerivAt_flow (Q a.1) p t)
      (((Matrix.mulVecLin (Q a.1)).continuous_of_finiteDimensional.comp
        (continuous_flow (Q a.1) p)).intervalIntegrable _ _)
    have h6 : divergence n (∫ s in (0 : ℝ)..a.2, edgeCurrent (Q a.1) (flow (Q a.1) s p)) =
        flow (Q a.1) a.2 p - p := by
      rw [flow_zero] at h5
      exact h3.symm.trans h5
    rw [h6]; abel

lemma currents_mem_circulations {U : Type*} {q : U → Vec n} (hq : ∀ u i, 0 ≤ q u i) {P : Word U → Prop}
    {J : Fin n → Fin n → ℝ} (hJ : J ∈ currents q P) : J ∈ circulations (⊤ : SimpleGraph (Fin n)) := by
  obtain ⟨w, p, -, -, -, hfix, rfl⟩ := hJ
  obtain ⟨h1, h2⟩ := totalCurrent (fun u => isGenerator_destGen (hq u)) w p
  refine Submodule.smul_mem _ _ (mem_circulations_iff.2 ⟨h1, ?_⟩)
  rw [h2, hfix, sub_self]

/-- A convex set that contains a symmetric spanning set of a subspace contains a ball of it. -/
lemma exists_ball_of_symmetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S R : Set F} {D : Submodule ℝ F} (hR : Convex ℝ R) (hSR : S ⊆ R) (hne : S.Nonempty)
    (hneg : ∀ x ∈ S, -x ∈ S) (hspan : Submodule.span ℝ S = D) :
    ∃ r, 0 < r ∧ ∀ x ∈ D, ‖x‖ < r → x ∈ R := by
  let T : Set D := {x | (x : F) ∈ S}
  have hST : ∀ x ∈ S, x ∈ D := fun x hx => hspan ▸ Submodule.subset_span hx
  have hTne : T.Nonempty := by obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, hST x hx⟩, hx⟩
  have hTneg : -T = T := by
    ext x
    constructor
    · intro hx; have h1 := hneg _ hx; simpa [T] using h1
    · intro hx; exact hneg _ hx
  have hTspan : Submodule.span ℝ T = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have h1 : Submodule.span ℝ S ≤ (Submodule.span ℝ T).map D.subtype := by
      refine Submodule.span_le.2 fun y hy => ?_
      exact ⟨⟨y, hST y hy⟩, Submodule.subset_span hy, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 (hspan.symm ▸ hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← this]
  have haff : affineSpan ℝ T = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ D D hTne, eq_top_iff, ← hTspan]
    refine Submodule.span_le.2 fun x hx => ?_
    have h1 : -x ∈ T := by rw [← hTneg]; simpa using hx
    have h2 := vsub_mem_vectorSpan ℝ hx h1
    have h3 : x = (1 / 2 : ℝ) • (x -ᵥ -x) := by
      rw [vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ x, smul_smul]; norm_num
    rw [SetLike.mem_coe, h3]
    exact Submodule.smul_mem _ _ h2
  obtain ⟨y, hy⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 haff
  have hsymm : -interior (convexHull ℝ T) = interior (convexHull ℝ T) := by
    have h1 : -interior (convexHull ℝ T) = interior (-(convexHull ℝ T)) :=
      (Homeomorph.neg D).preimage_interior _
    rw [h1, ← convexHull_neg, hTneg]
  have hy' : -y ∈ interior (convexHull ℝ T) := by rw [← hsymm]; simpa using hy
  have h0 : (0 : D) ∈ interior (convexHull ℝ T) := by
    have h1 := (convex_convexHull ℝ T).interior hy hy' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    simpa using h1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  have h1 : (⟨x, hx⟩ : D) ∈ convexHull ℝ T := hball (by rw [mem_ball_zero_iff]; exact hxr)
  have h2 : convexHull ℝ T ⊆ D.subtype ⁻¹' R :=
    convexHull_min (fun z hz => hSR hz) (hR.linear_preimage D.subtype)
  exact h2 h1

theorem theorem_3_1_span_proof (hn : 3 ≤ n) (q : ℝ → Vec n) (hq : q = logLinear n ∨ q = gaussian n)
    (level : Fin n → ℝ) (hlevel : Function.Injective level) :
    Submodule.span ℝ (currents (fun k => q (level k)) fun w => w.length = 3) =
        circulations (⊤ : SimpleGraph (Fin n)) ∧
      Module.finrank ℝ (circulations (⊤ : SimpleGraph (Fin n))) = (n - 1).choose 2 ∧
      (∀ J ∈ currents (fun k => q (level k)) fun w => w.length = 3,
        -J ∈ currents (fun k => q (level k)) fun w => w.length = 3) ∧
      ∃ ε, 0 < ε ∧ ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ε →
        J ∈ currents (fun k => q (level k)) fun _ => True := by
  have hn1 : 1 ≤ n := by omega
  have hpos : ∀ k j, 0 < q (level k) j := fun k j => family_pos hq _ j
  set Q : Fin n → Matrix (Fin n) (Fin n) ℝ := fun k => destGen (q (level k)) with hQdef
  set C : Fin n → Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ) := fun k => edgeCurrent (destGen (q (level k))) with hCdef
  have hQ : ∀ k, IsGenerator (Q k) := fun k => isGenerator_destGen fun i => (hpos k i).le
  have hirr : ∀ k, IsIrreducible (Q k) := fun k => isIrreducible_destGen (hpos k)
  let e : Fin n → Vec n := fun k => equilibrium (q (level k))
  have he : ∀ k, IsProb (e k) := fun k => equilibrium_prob hn1 (hpos k)
  have hZ : ∀ k, 0 < ∑ i, q (level k) i := fun k => sum_pos_of_pos hn1 (hpos k)
  have hli : LinearIndependent ℝ e := by
    have h1 := (levels_independent q hq hlevel).units_smul fun k => Units.mk0 _ (inv_ne_zero (hZ k).ne')
    convert h1 using 1
    ext k j
    simp [e, equilibrium, Units.smul_def, div_eq_inv_mul]
  -- the output of a word of three holds
  have hform : ∀ (u₁ u₂ u₃ : Fin n) (t₁ t₂ t₃ : Ioi (0 : ℝ)) (p : Vec n), IsProb p →
      finalState Q [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = p →
      ∃ c : ℝ, 0 < c ∧ (duration [(u₁, t₁), (u₂, t₂), (u₃, t₃)])⁻¹ •
        totalOutput Q C [(u₁, t₁), (u₂, t₂), (u₃, t₃)] p = c • wedge (e u₁ - e u₃) (e u₂ - e u₃) ∧
        c = (duration [(u₁, t₁), (u₂, t₂), (u₃, t₃)])⁻¹ *
          ((1 - Real.exp (-((∑ r, q (level u₁) r) * t₁))) * (1 - Real.exp (-((∑ r, q (level u₂) r) * t₂))) *
          (1 - Real.exp (-((∑ r, q (level u₃) r) * t₃))) /
          (1 - Real.exp (-((∑ r, q (level u₁) r) * t₁)) * Real.exp (-((∑ r, q (level u₂) r) * t₂)) *
            Real.exp (-((∑ r, q (level u₃) r) * t₃)))) := by
    intro u₁ u₂ u₃ t₁ t₂ t₃ p hp hfix
    have h1 := area_law_aux (hpos u₁) (hpos u₂) (hpos u₃) (fun k => q (level k)) u₁ u₂ u₃ rfl rfl rfl
      t₁ t₂ t₃ hp hfix
    have hlt : ∀ (k : Fin n) (t : Ioi (0 : ℝ)), Real.exp (-((∑ r, q (level k) r) * t)) < 1 := fun k t => by
      rw [Real.exp_lt_one_iff]; have := mul_pos (hZ k) t.2; linarith
    have ha := hlt u₁ t₁
    have hb := hlt u₂ t₂
    have hc := hlt u₃ t₃
    have ha0 := Real.exp_pos (-((∑ r, q (level u₁) r) * t₁))
    have hb0 := Real.exp_pos (-((∑ r, q (level u₂) r) * t₂))
    have hc0 := Real.exp_pos (-((∑ r, q (level u₃) r) * t₃))
    refine ⟨_, ?_, by rw [h1, smul_smul], rfl⟩
    have hab := mul_lt_mul'' ha hb ha0.le hb0.le
    have habc := mul_lt_mul'' hab hc (mul_pos ha0 hb0).le hc0.le
    simp only [mul_one] at habc
    refine mul_pos (inv_pos.2 (duration_pos (by simp))) (div_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) <;> linarith
  have hthree : ∀ w : Word (Fin n), w.length = 3 → ∃ a b c, w = [a, b, c] := fun w hw =>
    List.length_eq_three.1 hw
  -- every wedge of differences occurs up to a positive factor
  have hocc : ∀ u₁ u₂ u₃ : Fin n, ∃ c : ℝ, 0 < c ∧ c • wedge (e u₁ - e u₃) (e u₂ - e u₃) ∈
      currents (fun k => q (level k)) fun w => w.length = 3 := by
    intro u₁ u₂ u₃
    obtain ⟨p, ⟨hp, hfix⟩, -⟩ := existsUnique_periodic hn1 hQ hirr
      (w := [(u₁, ⟨1, one_pos⟩), (u₂, ⟨1, one_pos⟩), (u₃, ⟨1, one_pos⟩)]) (by simp)
    obtain ⟨c, hc, h1, -⟩ := hform u₁ u₂ u₃ _ _ _ p hp hfix
    exact ⟨c, hc, _, p, by simp, rfl, hp, hfix, h1.symm⟩
  have hsum0 : ∀ i j, ∑ k, (e i - e j) k = 0 := fun i j => (he i).sub_sum (he j)
  have hspan : Submodule.span ℝ (currents (fun k => q (level k)) fun w => w.length = 3) =
      circulations (⊤ : SimpleGraph (Fin n)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨w, p, -, hw, hp, hfix, rfl⟩
      obtain ⟨⟨u₁, t₁⟩, ⟨u₂, t₂⟩, ⟨u₃, t₃⟩, rfl⟩ := hthree w hw
      obtain ⟨c, -, h1, -⟩ := hform u₁ u₂ u₃ t₁ t₂ t₃ p hp hfix
      rw [SetLike.mem_coe]
      change (duration _)⁻¹ • totalOutput Q C _ p ∈ _
      rw [h1]
      exact Submodule.smul_mem _ _ (wedge_mem_circulations (hsum0 _ _) (hsum0 _ _))
    · refine circulations_le_of_wedges hn1 _ fun v w hv hw => ?_
      let k₀ : Fin n := ⟨0, by omega⟩
      refine wedge_mem_span (fun k => e k - e k₀) _ (fun i j => ?_) (equilibria_span hn1 he hli k₀ hv)
        (equilibria_span hn1 he hli k₀ hw)
      obtain ⟨c, hc, h1⟩ := hocc i j k₀
      have h2 := Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (R := ℝ) h1)
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h2
  have hneg : ∀ J ∈ currents (fun k => q (level k)) fun w => w.length = 3,
      -J ∈ currents (fun k => q (level k)) fun w => w.length = 3 := by
    rintro _ ⟨w, p, -, hw, hp, hfix, rfl⟩
    obtain ⟨⟨u₁, t₁⟩, ⟨u₂, t₂⟩, ⟨u₃, t₃⟩, rfl⟩ := hthree w hw
    obtain ⟨p', ⟨hp', hfix'⟩, -⟩ := existsUnique_periodic hn1 hQ hirr (w := [(u₃, t₃), (u₂, t₂), (u₁, t₁)])
      (by simp)
    refine ⟨[(u₃, t₃), (u₂, t₂), (u₁, t₁)], p', by simp, rfl, hp', hfix', ?_⟩
    obtain ⟨c, -, h1, hc⟩ := hform u₁ u₂ u₃ t₁ t₂ t₃ p hp hfix
    obtain ⟨c', -, h1', hc'⟩ := hform u₃ u₂ u₁ t₃ t₂ t₁ p' hp' hfix'
    refine Eq.trans ?_ h1'.symm
    refine (congrArg Neg.neg h1).trans ?_
    have h2 : c' = c := by
      rw [hc, hc']
      congr 1
      · simp only [duration_cons, duration_nil]; congr 1; ring
      · congr 1 <;> ring
    rw [h2, ← smul_neg]
    congr 1
    ext i j
    simp only [wedge, Pi.neg_apply, Pi.sub_apply]; ring
  refine ⟨hspan, finrank_circulations_top hn1, hneg, ?_⟩
  -- a neighbourhood of zero in the cycle space
  obtain ⟨B, hB⟩ : ∃ B, ∀ k i j, |Q k i j| ≤ B := by
    refine ⟨∑ k, ∑ i, ∑ j, |Q k i j|, fun k i j => ?_⟩
    have h1 := Finset.single_le_sum (f := fun j => |Q k i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, |Q k i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := Finset.single_le_sum (f := fun k => ∑ i, ∑ j, |Q k i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    exact h1.trans (h2.trans h3)
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨-, hconv, -, hint⟩ := theorem_2_3_proof hn1 Q C hQ hirr (2 * B) fun k v =>
    edgeCurrent_norm_le (hB k) v
  have hRcirc : region Q C ⊆ circulations (⊤ : SimpleGraph (Fin n)) :=
    closure_minimal (fun J hJ => currents_mem_circulations (fun k i => (hpos k i).le) hJ)
      (Submodule.closed_of_finiteDimensional _)
  have hSR : (currents (fun k => q (level k)) fun w => w.length = 3) ⊆ region Q C := fun J hJ =>
    subset_closure (outputs_mono Q C (fun _ _ => trivial) hJ)
  obtain ⟨r, hr, hball⟩ := exists_ball_of_symmetric hconv hSR
    (by obtain ⟨c, -, h1⟩ := hocc ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩; exact ⟨_, h1⟩) hneg hspan
  refine ⟨r, hr, fun J hJ hJr => ?_⟩
  have hJr' : ‖J‖ < r := (norm_le_frobenius J).trans_lt hJr
  have hmem : J ∈ intrinsicInterior ℝ (region Q C) := by
    refine mem_intrinsicInterior.2 ⟨⟨J, subset_affineSpan ℝ _ (hball J hJ hJr')⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r - ‖J‖, by linarith, fun z hz => ?_⟩
    have h1 : (z : Fin n → Fin n → ℝ) ∈ circulations (⊤ : SimpleGraph (Fin n)) := by
      have h2 : affineSpan ℝ (region Q C) ≤ (circulations (⊤ : SimpleGraph (Fin n))).toAffineSubspace :=
        affineSpan_le.2 hRcirc
      exact h2 z.2
    refine hball _ h1 ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hz
    have h3 := norm_add_le ((z : Fin n → Fin n → ℝ) - J) J
    rw [sub_add_cancel] at h3
    have h4 : ‖(z : Fin n → Fin n → ℝ) - J‖ < r - ‖J‖ := hz
    linarith
  obtain ⟨T₀, -, hT₀⟩ := hint J hmem
  exact outputs_mono Q C (fun _ _ => trivial) (hT₀ T₀ le_rfl)

end NoPumping
