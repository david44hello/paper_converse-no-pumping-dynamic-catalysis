-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec3.Relaxed

/-! # Theorem 3.2: the explicit palindromic construction -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ}

/-! ## Coordinates with respect to the columns -/

/-- The matrix with the given columns. -/
def columns (col : Fin n → Vec n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i => col i a

/-- The current in physical coordinates, `Π K Πᵀ`. -/
def push (M : Matrix (Fin n) (Fin n) ℝ) (K : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun a b => (M * (Matrix.of K) * Mᵀ) a b

lemma push_apply (M : Matrix (Fin n) (Fin n) ℝ) (K : Fin n → Fin n → ℝ) (a b : Fin n) :
    push M K a b = ∑ j, (∑ i, M a i * K i j) * M b j := by
  simp [push, Matrix.mul_apply]

lemma push_add (M : Matrix (Fin n) (Fin n) ℝ) (K L : Fin n → Fin n → ℝ) :
    push M (K + L) = push M K + push M L := by
  ext a b; simp only [push_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]

lemma push_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (K : Fin n → Fin n → ℝ) :
    push M (c • K) = c • push M K := by
  ext a b
  simp only [push_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma push_wedge (M : Matrix (Fin n) (Fin n) ℝ) (v w : Vec n) :
    push M (wedge v w) = wedge (M *ᵥ v) (M *ᵥ w) := by
  ext a b
  simp only [push_apply, wedge, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, sub_mul]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma isStoch_columns {col : Fin n → Vec n} (h : ∀ i, IsProb (col i)) : IsStoch (columns col) :=
  ⟨fun a i => (h i).1 a, fun i => (h i).2⟩

lemma columns_single (col : Fin n → Vec n) (i : Fin n) : columns col *ᵥ (Pi.single i 1) = col i := by
  rw [mulVec_single_one]; rfl

/-- A word of pure holds in physical coordinates and as a program. -/
lemma physical {col : Fin n → Vec n} (hcol : ∀ i, IsProb (col i)) (W : Word (Fin n)) : ∀ z : Vec n,
    ∑ i, z i = 1 →
    finalState (fun u => destGen (col u)) W (columns col *ᵥ z) = columns col *ᵥ (pureProgram W).state z ∧
    totalOutput (fun u => destGen (col u)) (fun u => edgeCurrent (destGen (col u))) W (columns col *ᵥ z) =
      push (columns col) ((pureProgram W).current z) := by
  induction W with
  | nil =>
    intro z _
    refine ⟨rfl, ?_⟩
    ext a b; simp [totalOutput, pureProgram, Program.current, push_apply]
  | cons a W ih =>
    intro z hz
    have h1 := (hcol a.1).2
    have h0 : ∑ i, col a.1 i ≠ 0 := by rw [h1]; exact one_ne_zero
    have hzM : ∑ i, (columns col *ᵥ z) i = 1 := by rw [(isStoch_columns hcol).sum, hz]
    set x := Real.exp (-(a.2 : ℝ)) with hx
    have hz' : ∑ i, (x • z + (1 - x) • (Pi.single a.1 1 : Vec n)) i = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hz,
        (isProb_single a.1).2]; ring
    have hflow : flow (destGen (col a.1)) a.2 (columns col *ᵥ z) =
        columns col *ᵥ (x • z + (1 - x) • (Pi.single a.1 1 : Vec n)) := by
      rw [flow_destGen_prob h0 _ hzM, equilibrium_of_sum_one h1, h1, one_mul, mulVec_add, mulVec_smul,
        mulVec_smul, columns_single]
    obtain ⟨h2, h3⟩ := ih _ hz'
    have h4 := holdCurrent h0 (a.2 : ℝ) hzM
    rw [equilibrium_of_sum_one h1, h1, one_mul, ← hx] at h4
    constructor
    · rw [finalState, hflow, h2]; rfl
    · rw [totalOutput, hflow, h3, h4]
      change _ = push (columns col) ((1 - x) • wedge z (Pi.single a.1 1) +
        (pureProgram W).current (x • z + (1 - x) • (Pi.single a.1 1 : Vec n)))
      rw [push_add, push_smul, push_wedge, columns_single]

/-! ## The inverse of a matrix near the identity -/

lemma near_lower {col : Fin n → Vec n}
    (hnear : ∀ i, ∑ j, |col i j - if i = j then 1 else 0| ≤ 1 / 8) (y : Vec n) :
    7 / 8 * l1 y ≤ l1 (columns col *ᵥ y) := by
  have h1 : ∀ a, |y a| ≤ |(columns col *ᵥ y) a| + ∑ i, |col i a - if i = a then 1 else 0| * |y i| := by
    intro a
    have h2 : y a = (columns col *ᵥ y) a - ∑ i, (col i a - if i = a then 1 else 0) * y i := by
      simp only [columns, mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    calc |y a| = |(columns col *ᵥ y) a - ∑ i, (col i a - if i = a then 1 else 0) * y i| := by rw [← h2]
      _ ≤ |(columns col *ᵥ y) a| + |∑ i, (col i a - if i = a then 1 else 0) * y i| := abs_sub _ _
      _ ≤ _ := by
        refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
        exact Finset.sum_congr rfl fun i _ => abs_mul _ _
  have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  rw [Finset.sum_add_distrib, Finset.sum_comm] at h3
  have h4 : ∑ i, ∑ a, |col i a - if i = a then 1 else 0| * |y i| ≤ ∑ i, 1 / 8 * |y i| :=
    Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hnear i) (abs_nonneg _)
  rw [← Finset.mul_sum] at h4
  unfold l1; linarith

lemma entryNorm_mul_left {M : Matrix (Fin n) (Fin n) ℝ} (h : ∀ y : Vec n, 7 / 8 * l1 y ≤ l1 (M *ᵥ y))
    (A : Matrix (Fin n) (Fin n) ℝ) : 7 / 8 * entryNorm A ≤ entryNorm (M * A) := by
  have h1 : ∀ B : Matrix (Fin n) (Fin n) ℝ, entryNorm B = ∑ j, l1 fun i => B i j := fun B => Finset.sum_comm
  rw [h1, h1, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h fun i => A i j

lemma entryNorm_transpose (A : Matrix (Fin n) (Fin n) ℝ) : entryNorm Aᵀ = entryNorm A := Finset.sum_comm

lemma entryNorm_le_frobenius (J : Fin n → Fin n → ℝ) : entryNorm J ≤ n * frobenius J := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) (fun q => |J q.1 q.2|)
    fun _ => 1
  have e1 : ∑ q : Fin n × Fin n, |J q.1 q.2| * 1 = entryNorm J := by
    simp [entryNorm, Fintype.sum_prod_type]
  have e2 : ∑ q : Fin n × Fin n, |J q.1 q.2| ^ 2 = ∑ i, ∑ j, J i j ^ 2 := by simp [Fintype.sum_prod_type]
  have e3 : ∑ _q : Fin n × Fin n, (1 : ℝ) ^ 2 = n ^ 2 := by simp [sq]
  rw [e1, e2, e3] at h1
  have h0 : 0 ≤ ∑ i, ∑ j, J i j ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)) |>.2
  rw [mul_pow, Real.sq_sqrt h0]; linarith

/-- The target in coordinates. -/
lemma exists_coordinates {col : Fin n → Vec n} (hcol : ∀ i, IsProb (col i))
    (hnear : ∀ i, ∑ j, |col i j - if i = j then 1 else 0| ≤ 1 / 8) {J : Fin n → Fin n → ℝ}
    (hJ : J ∈ circulations (⊤ : SimpleGraph (Fin n))) :
    ∃ K : Fin n → Fin n → ℝ, push (columns col) K = J ∧ (∀ i j, K j i = -K i j) ∧ (∀ i, ∑ j, K i j = 0) ∧
      entryNorm K ≤ (8 / 7) ^ 2 * entryNorm J := by
  rw [mem_circulations_top] at hJ
  obtain ⟨hskew, hrow⟩ := hJ
  set M := columns col with hM
  have hlow := near_lower hnear
  rw [← hM] at hlow
  have hinj : Function.Injective M.mulVec := by
    intro y y' h
    have h1 := hlow (y - y')
    have h2 : M *ᵥ (y - y') = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 h
    rw [h2, l1_zero] at h1
    exact sub_eq_zero.1 (eq_zero_of_l1 (le_antisymm (by linarith) (l1_nonneg _)))
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hinv1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinv2 : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← transpose_mul, hinv1, transpose_one]
  let Jm : Matrix (Fin n) (Fin n) ℝ := Matrix.of J
  let K : Matrix (Fin n) (Fin n) ℝ := M⁻¹ * Jm * (M⁻¹)ᵀ
  have hMK : M * K * Mᵀ = Jm := by
    calc M * K * Mᵀ = (M * M⁻¹) * Jm * ((M⁻¹)ᵀ * Mᵀ) := by simp only [K, Matrix.mul_assoc]
      _ = Jm := by rw [hinv1, hinv2, Matrix.one_mul, Matrix.mul_one]
  have hJt : Jmᵀ = -Jm := by ext i j; exact hskew i j
  have hKt : Kᵀ = -K := by
    simp only [K, transpose_mul, transpose_transpose, hJt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  refine ⟨K, ?_, fun i j => ?_, fun i => ?_, ?_⟩
  · ext a b
    change (M * K * Mᵀ) a b = J a b
    rw [hMK]; rfl
  · exact congrFun (congrFun hKt i) j
  · have h1 : Mᵀ *ᵥ (1 : Vec n) = 1 := by
      ext j; simp only [mulVec, dotProduct, transpose_apply, Pi.one_apply, mul_one]; exact (hcol j).2
    have h2 : M *ᵥ (K *ᵥ (1 : Vec n)) = 0 := by
      have h3 : (M * K * Mᵀ) *ᵥ (1 : Vec n) = 0 := by
        rw [hMK]; ext i; simp only [mulVec, dotProduct, Pi.one_apply, mul_one]; exact hrow i
      rw [← mulVec_mulVec, h1, ← mulVec_mulVec] at h3; exact h3
    have h4 : K *ᵥ (1 : Vec n) = 0 := hinj (by simpa using h2)
    have := congrFun h4 i
    simpa [mulVec, dotProduct] using this
  · have h1 := entryNorm_mul_left hlow (M * K * Mᵀ)ᵀ
    have h2 := entryNorm_mul_left hlow K
    have h3 := entryNorm_mul_left hlow (M * K)ᵀ
    have h4 : M * (M * K)ᵀ = (M * K * Mᵀ)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h4, entryNorm_transpose, entryNorm_transpose, hMK] at h3
    have h5 : entryNorm Jm = entryNorm J := rfl
    rw [h5] at h3
    change entryNorm (K : Matrix (Fin n) (Fin n) ℝ) ≤ _
    linarith

/-! ## States of programs -/

lemma state_nonneg (L : Program n) (hL : ∀ a ∈ L, IsProb a.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1) :
    ∀ z : Vec n, (∀ i, 0 ≤ z i) → ∀ i, 0 ≤ L.state z i := by
  induction L with
  | nil => intro z hz; exact hz
  | cons a L ih =>
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hL a List.mem_cons_self
    refine ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) _ fun i => ?_
    exact add_nonneg (mul_nonneg h2 (hz i)) (mul_nonneg (sub_nonneg.2 h3) (h1.1 i))

lemma state_sum (L : Program n) (hL : ∀ a ∈ L, IsProb a.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1) :
    ∀ z : Vec n, ∑ i, z i = 1 → ∑ i, L.state z i = 1 := by
  induction L with
  | nil => intro z hz; exact hz
  | cons a L ih =>
    intro z hz
    obtain ⟨h1, -, -⟩ := hL a List.mem_cons_self
    refine ih (fun c hc => hL c (List.mem_cons_of_mem _ hc)) _ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hz, h1.2]
    ring

/-! ## The blocks -/

/-- A block is admissible if all its weight vectors are probability vectors. -/
def Admissible (q : Vec n × Vec n × Vec n) : Prop :=
  ∑ i, q.1 i = 1 ∧ ∑ i, q.2.1 i = 0 ∧ ∑ i, q.2.2 i = 0 ∧
    ∀ i, |q.2.2 i| ≤ q.1 i ∧ |q.2.2 i| ≤ q.1 i + 1 / 2 * q.2.1 i

lemma block_prob {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {q : Vec n × Vec n × Vec n} (hq : Admissible q) :
    (∀ a ∈ block lam q, IsProb a.1 ∧ a.2 = lam) ∧ ∀ a ∈ block₀ lam q, IsProb a.1 ∧ a.2 = lam := by
  obtain ⟨s1, s2, s3, hb⟩ := hq
  have hg0 : 0 ≤ lam / (1 + lam + lam ^ 2) := by positivity
  have hg1 : lam / (1 + lam + lam ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  set g := lam / (1 + lam + lam ^ 2) with hg
  have hY : ∀ i, |g * q.2.2 i| ≤ |q.2.2 i| := fun i => by
    rw [abs_mul, abs_of_nonneg hg0]; exact mul_le_of_le_one_left (abs_nonneg _) hg1
  have hall : ∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.1 i + 1 / 2 * q.2.1 i ∧ 0 ≤ q.1 i + 1 / 2 * q.2.1 i - g * q.2.2 i ∧
      0 ≤ q.1 i + q.2.2 i ∧ 0 ≤ q.1 i - q.2.2 i ∧ 0 ≤ q.1 i + g * q.2.2 i := fun i => by
    obtain ⟨b1, b2⟩ := hb i
    have b3 := abs_le.1 ((hY i).trans b1)
    have b4 := abs_le.1 ((hY i).trans b2)
    have b5 := abs_le.1 b1
    have b6 := abs_nonneg (q.2.2 i)
    exact ⟨by linarith, by linarith, by linarith [b4.2], by linarith [b5.1], by linarith [b5.2],
      by linarith [b3.1]⟩
  constructor
  · intro a ha
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> refine ⟨⟨fun i => ?_, ?_⟩, rfl⟩
    · exact (hall i).2.2.1
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3]; ring
    · exact (hall i).2.2.2.1
    · simp only [Pi.add_apply, Finset.sum_add_distrib, s1, s3, add_zero]
    · exact (hall i).2.2.2.2.1
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, s1, s3, sub_zero]
    · exact (hall i).2.2.2.2.2
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s3]
      ring
  · intro a ha
    simp only [block₀, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> refine ⟨⟨fun i => ?_, ?_⟩, rfl⟩
    · exact (hall i).2.1
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2]
      ring
    · exact (hall i).1
    · exact s1
    · exact (hall i).1
    · exact s1
    · exact (hall i).1
    · exact s1

lemma length_blocks (lam : ℝ) (B : List (Vec n × Vec n × Vec n)) :
    (B.flatMap (block lam)).length = 4 * B.length ∧ (B.flatMap (block₀ lam)).length = 4 * B.length := by
  induction B with
  | nil => simp
  | cons q B ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.flatMap_cons, List.length_append, h1, h2, List.length_cons]
    constructor <;> simp only [block, block₀, List.length_cons, List.length_nil] <;> ring

/-- **The palindromic word of a list of blocks:** `8` holds for every block, all of the duration `a`. -/
lemma exists_word_of_blocks (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (B : List (Vec n × Vec n × Vec n))
    (hB : B ≠ []) (hadm : ∀ q ∈ B, Admissible q) :
    ∃ (W : Word (Fin n)) (z : Vec n), duration W = 8 * B.length * a ∧
      W.length ≤ 8 * B.length * (2 * n - 1) ∧ IsProb z ∧ (pureProgram W).state z = z ∧
      (pureProgram W).current z = ((1 - Real.exp (-a)) ^ 2 / (1 + Real.exp (-a) + Real.exp (-a) ^ 2) / 2) •
        (B.map fun q => wedge q.2.1 q.2.2).sum := by
  set lam := Real.exp (-a) with hlam
  have h0 : 0 < lam := Real.exp_pos _
  have h1 : lam < 1 := by rw [hlam, Real.exp_lt_one_iff]; linarith
  set P : Program n := B.flatMap (block lam) with hP
  set P₀ : Program n := B.flatMap (block₀ lam) with hP₀
  have hPmem : ∀ c ∈ P, IsProb c.1 ∧ c.2 = lam := fun c hc => by
    obtain ⟨q, hq, hc⟩ := List.mem_flatMap.1 hc; exact (block_prob h0 h1 (hadm q hq)).1 c hc
  have hP₀mem : ∀ c ∈ P₀, IsProb c.1 ∧ c.2 = lam := fun c hc => by
    obtain ⟨q, hq, hc⟩ := List.mem_flatMap.1 hc; exact (block_prob h0 h1 (hadm q hq)).2 c hc
  have hlen0 : 0 < B.length := List.length_pos_iff.2 hB
  have hP₀ne : P₀ ≠ [] := by
    rw [← List.length_pos_iff, hP₀, (length_blocks lam B).2]; omega
  obtain ⟨X, m, hsym, hX0, hX1, hXlt⟩ := isSymmetric_palindrome P₀ fun c hc => by
    rw [(hP₀mem c hc).2]; exact ⟨h0, h1⟩
  have hX := hXlt hP₀ne
  have hbase : ∀ c ∈ P₀ ++ P₀.reverse, IsProb c.1 ∧ 0 ≤ c.2 ∧ c.2 ≤ 1 := fun c hc => by
    have : c ∈ P₀ := by simpa using hc
    obtain ⟨h2, h3⟩ := hP₀mem c this
    exact ⟨h2, by rw [h3]; exact h0.le, by rw [h3]; exact h1.le⟩
  -- the periodic state of the baseline
  have hm0 : ∀ i, 0 ≤ m i := fun i => by
    have h2 := state_nonneg _ hbase 0 (fun _ => le_rfl) i
    rw [(hsym 0).1] at h2; simpa using h2
  have hmsum : ∑ i, m i = 1 - X := by
    have h2 := state_sum _ hbase (Pi.single ⟨0, hn⟩ 1) (isProb_single _).2
    rw [(hsym _).1] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      (isProb_single (⟨0, hn⟩ : Fin n)).2] at h2
    linarith
  have hX' : 0 < 1 - X := sub_pos.2 hX
  let z : Vec n := (1 - X)⁻¹ • m
  have hmz : m = (1 - X) • z := by simp only [z, smul_smul, mul_inv_cancel₀ hX'.ne', one_smul]
  have hz : IsProb z := ⟨fun i => mul_nonneg (inv_pos.2 hX').le (hm0 i), by
    simp only [z, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hmsum]; exact inv_mul_cancel₀ hX'.ne'⟩
  have hbst : Program.state (P₀ ++ P₀.reverse) z = z := by
    calc Program.state (P₀ ++ P₀.reverse) z = X • z + m := (hsym z).1
      _ = X • z + (1 - X) • z := by rw [← hmz]
      _ = z := by rw [← add_smul, add_sub_cancel, one_smul]
  have hbcur : Program.current (P₀ ++ P₀.reverse) z = 0 := by
    rw [(hsym z).2, hmz]
    ext i j; simp only [wedge, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  -- the perturbed program
  obtain ⟨hst, hcur⟩ := blocks_increment h0 B z
  rw [← hP, ← hP₀] at hst hcur
  have hR1 : Program.state (P ++ P₀.reverse) z = z := by
    rw [state_append, hst, ← state_append, hbst]
  have hR2 : Program.current (P ++ P₀.reverse) z = ((1 - lam) ^ 2 / (1 + lam + lam ^ 2) / 2) •
      (B.map fun q => wedge q.2.1 q.2.2).sum := by
    rw [current_append, hst, hcur, add_right_comm, ← current_append, hbcur, zero_add]
  have hRlen : (P ++ P₀.reverse).length = 8 * B.length := by
    rw [List.length_append, List.length_reverse, hP, hP₀, (length_blocks lam B).1, (length_blocks lam B).2]
    ring
  obtain ⟨W, hd, hl, hW⟩ := exists_pure_program hn ha (P ++ P₀.reverse) fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact hPmem c hc
    · exact hP₀mem c (List.mem_reverse.1 hc)
  rw [hRlen] at hd hl
  exact ⟨W, z, by rw [hd]; push_cast; ring, hl, hz, by rw [(hW z).1, hR1], by rw [(hW z).2, hR2]⟩

/-! ## The allocation -/

lemma blockGain_pos (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) : 0 < blockGain n T := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.exp (-(T / (16 * n))) < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < T / (16 * n) := by positivity
    linarith
  have h0 := Real.exp_pos (-(T / (16 * (n : ℝ))))
  have h2 : 0 < 1 - Real.exp (-(T / (16 * n))) := sub_pos.2 h1
  unfold blockGain; positivity

/-- A list with `N i` copies of `q i` and copies of `r` up to the length `m`. -/
lemma exists_allocation {α : Type*} (N : Fin n → ℕ) (q : Fin n → α) (r : α) {m : ℕ} (hm : ∑ i, N i ≤ m) :
    ∃ B : List α, B.length = m ∧ (∀ c ∈ B, (∃ i, c = q i) ∨ c = r) ∧
      ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (f : α → G), f r = 0 →
        (B.map f).sum = ∑ i, (N i : ℝ) • f (q i) := by
  let B₁ : List α := (List.finRange n).flatMap fun i => List.replicate (N i) (q i)
  have hgen : ∀ L : List (Fin n), ((L.flatMap fun i => List.replicate (N i) (q i)).length =
      (L.map N).sum) ∧ ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (f : α → G),
      ((L.flatMap fun i => List.replicate (N i) (q i)).map f).sum = (L.map fun i => (N i : ℝ) • f (q i)).sum := by
    intro L
    induction L with
    | nil => exact ⟨rfl, fun f => rfl⟩
    | cons i L ih =>
      refine ⟨?_, fun f => ?_⟩
      · simp only [List.flatMap_cons, List.length_append, List.length_replicate, ih.1, List.map_cons,
          List.sum_cons]
      · simp only [List.flatMap_cons, List.map_append, List.sum_append, ih.2 f, List.map_cons, List.sum_cons,
          List.map_replicate, List.sum_replicate]
        rw [Nat.cast_smul_eq_nsmul]
  have hlen : B₁.length = ∑ i, N i := by rw [(hgen _).1, Fin.sum_univ_def]
  refine ⟨B₁ ++ List.replicate (m - ∑ i, N i) r, ?_, fun c hc => ?_, fun {G} _ _ f hf => ?_⟩
  · rw [List.length_append, List.length_replicate, hlen]; omega
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hc; exact Or.inl ⟨i, List.eq_of_mem_replicate hi⟩
    · exact Or.inr (List.eq_of_mem_replicate hc)
  · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, hf, smul_zero, add_zero,
      (hgen _).2 f, Fin.sum_univ_def]

/-- The base weight for a perturbation `Y`. -/
noncomputable def baseWeight (Y : Vec n) : Vec n := fun k => |Y k| + (1 - l1 Y) * (1 / n)

/-- The direction `e_i - o`, `o` the uniform vector. -/
noncomputable def direction (i : Fin n) : Vec n := fun k => (if k = i then 1 else 0) - 1 / n

lemma sum_uniform (hn : 1 ≤ n) : ∑ _k : Fin n, (1 / n : ℝ) = 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [this]

lemma admissible_target (hn : 1 ≤ n) {Y : Vec n} (hY : ∑ k, Y k = 0) (h : l1 Y ≤ 1 / 2) (i : Fin n) :
    Admissible (baseWeight Y, direction i, Y) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < 1 / n := by positivity
  have hu := sum_uniform hn
  refine ⟨?_, ?_, hY, fun k => ⟨?_, ?_⟩⟩
  · simp only [baseWeight, Finset.sum_add_distrib, ← Finset.mul_sum, hu]
    change l1 Y + _ = 1; ring
  · simp only [direction, Finset.sum_sub_distrib, hu, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  · simp only [baseWeight]
    have := mul_nonneg (by linarith : 0 ≤ 1 - l1 Y) hn1.le; linarith
  · simp only [baseWeight, direction]
    have h1 : 1 / 2 * (1 / n : ℝ) ≤ (1 - l1 Y) * (1 / n) := mul_le_mul_of_nonneg_right (by linarith) hn1.le
    split_ifs <;> linarith

lemma admissible_idle (hn : 1 ≤ n) : Admissible ((fun _ => 1 / n : Vec n), (0 : Vec n), (0 : Vec n)) := by
  have hn1 : (0 : ℝ) ≤ 1 / n := by positivity
  exact ⟨sum_uniform hn, by simp, by simp, fun k => by simp⟩

theorem theorem_3_2_construction_proof (hn : 3 ≤ n) (col : Fin n → Vec n) (hcol : ∀ i, IsProb (col i))
    (hnear : ∀ i, ∑ j, |col i j - if i = j then 1 else 0| ≤ 1 / 8) (T : ℝ) (hT : 0 < T)
    (J : Fin n → Fin n → ℝ) (hJ : J ∈ circulations (⊤ : SimpleGraph (Fin n)))
    (hsmall : entryNorm J < 49 * blockGain n T * n / (128 * T) ∨
      frobenius J < 49 * blockGain n T / (128 * T)) :
    J ∈ currents col fun w => duration w = T ∧ w.length ≤ 16 * n * (2 * n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set c := blockGain n T with hc
  have hc0 : 0 < c := blockGain_pos hn1 hT
  obtain ⟨K, hpush, hskew, hrow, hKJ⟩ := exists_coordinates hcol hnear hJ
  have hJsmall : entryNorm J < 49 * c * n / (128 * T) := by
    rcases hsmall with h | h
    · exact h
    · refine (entryNorm_le_frobenius J).trans_lt ?_
      have := mul_lt_mul_of_pos_left h hn0
      refine this.trans_le (le_of_eq ?_); ring
  have hKsmall : 2 * T * entryNorm K / c < n := by
    have h1 : (8 / 7 : ℝ) ^ 2 * entryNorm J < (8 / 7) ^ 2 * (49 * c * n / (128 * T)) :=
      mul_lt_mul_of_pos_left hJsmall (by norm_num)
    rw [div_lt_iff₀ hc0]
    have h2 := mul_lt_mul_of_pos_left (hKJ.trans_lt h1) (by positivity : 0 < 2 * T)
    refine h2.trans_le (le_of_eq ?_); field_simp; ring
  -- the numbers of blocks and the perturbations
  let N : Fin n → ℕ := fun i => 1 + ⌊2 * T * l1 (K i) / c⌋₊
  have hN0 : ∀ i, (0 : ℝ) < N i := fun i => by simp only [N]; positivity
  have hNlt : ∀ i, 2 * T * l1 (K i) / c < N i := fun i => by
    have := Nat.lt_floor_add_one (2 * T * l1 (K i) / c)
    simp only [N]; push_cast; linarith
  have hNsum : ∑ i, N i ≤ 2 * n := by
    have h1 : ((∑ i, N i : ℕ) : ℝ) ≤ n + 2 * T * entryNorm K / c := by
      push_cast
      calc ∑ i, (N i : ℝ) ≤ ∑ i, (1 + 2 * T * l1 (K i) / c) := Finset.sum_le_sum fun i _ => by
            have h2 : 0 ≤ 2 * T * l1 (K i) / c :=
              div_nonneg (mul_nonneg (by positivity) (l1_nonneg _)) hc0.le
            have := Nat.floor_le h2
            simp only [N]; push_cast; linarith
        _ = n + 2 * T * entryNorm K / c := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
            simp [entryNorm, l1]
    have h2 : ((∑ i, N i : ℕ) : ℝ) < (2 * n : ℕ) := by push_cast at h1 ⊢; linarith
    exact_mod_cast h2.le
  let Y : Fin n → Vec n := fun i => (T / (c * N i)) • K i
  have hYsum : ∀ i, ∑ k, Y i k = 0 := fun i => by
    simp only [Y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow i, mul_zero]
  have hYl1 : ∀ i, l1 (Y i) ≤ 1 / 2 := fun i => by
    have h1 := hN0 i
    simp only [Y]
    rw [l1_smul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ hc0).1 (hNlt i)
    linarith
  obtain ⟨B, hBlen, hBmem, hBsum⟩ := exists_allocation N (fun i => (baseWeight (Y i), direction i, Y i))
    ((fun _ => 1 / n : Vec n), (0 : Vec n), (0 : Vec n)) hNsum
  have hBne : B ≠ [] := by rw [← List.length_pos_iff, hBlen]; omega
  have hadm : ∀ q ∈ B, Admissible q := fun q hq => by
    rcases hBmem q hq with ⟨i, rfl⟩ | rfl
    · exact admissible_target hn1 (hYsum i) (hYl1 i) i
    · exact admissible_idle hn1
  have ha : 0 < T / (16 * n) := by positivity
  obtain ⟨W, z, hd, hl, hz, hst, hcur⟩ := exists_word_of_blocks hn1 ha B hBne hadm
  have hgain : (1 - Real.exp (-(T / (16 * n)))) ^ 2 / (1 + Real.exp (-(T / (16 * n))) +
      Real.exp (-(T / (16 * n))) ^ 2) = c := rfl
  rw [hgain] at hcur
  rw [hBlen] at hd hl
  have hd' : duration W = T := by rw [hd]; push_cast; field_simp; ring
  -- the current in coordinates is `T K`
  have hTK : (c / 2) • (B.map fun q => wedge q.2.1 q.2.2).sum = T • K := by
    rw [hBsum (fun q : Vec n × Vec n × Vec n => wedge q.2.1 q.2.2) (wedge_self 0)]
    ext a b
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hcolK : ∀ b, ∑ i, K i b = 0 := fun b => by
      have h1 : ∀ i, K i b = -K b i := fun i => hskew b i
      simp only [h1, Finset.sum_neg_distrib, hrow b, neg_zero]
    have h1 : ∀ i, (N i : ℝ) * wedge (direction i) (Y i) a b =
        T / c * (((if a = i then 1 else 0) - 1 / n) * K i b - ((if b = i then 1 else 0) - 1 / n) * K i a) := by
      intro i
      have h2 := (hN0 i).ne'
      simp only [wedge, direction, Y, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum, hcolK, mul_zero, sub_zero]
    rw [hskew a b]; field_simp; ring
  rw [hTK] at hcur
  obtain ⟨h1, h2⟩ := physical hcol W z hz.2
  refine ⟨W, columns col *ᵥ z, fun h => ?_, ⟨hd', ?_⟩, (isStoch_columns hcol).prob hz, ?_, ?_⟩
  · rw [h, duration_nil] at hd'; linarith
  · calc W.length ≤ 8 * (2 * n) * (2 * n - 1) := hl
      _ = 16 * n * (2 * n - 1) := by ring
  · rw [h1, hst]
  · rw [h2, hcur, push_smul, hpush, hd', smul_smul, inv_mul_cancel₀ hT.ne', one_smul]

end NoPumping
