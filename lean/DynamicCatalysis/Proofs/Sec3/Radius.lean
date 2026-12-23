-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec3.Palindrome

/-! # Theorem 3.2 (1): the synthesis radius and its order `1/n` -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ}

/-! ## The integer levels are near the unit vectors -/

lemma integerLevels_near (hn : 1 ≤ n) (i : Fin n) :
    ∑ j, |integerLevels n i j - if i = j then 1 else 0| ≤ 1 / 8 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h16 : (0 : ℝ) < 16 * n := by positivity
  have hprob := gaussian_prob hn ((i : ℝ) + 1)
  set q := gaussian n ((i : ℝ) + 1) with hq
  have hκ : 0 ≤ Real.log (16 * n) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hsmall : ∀ j, j ≠ i → q j ≤ 1 / (16 * n) := by
    intro j hj
    set E : Fin n → ℝ := fun j => Real.exp (Real.log (16 * n) * (2 * ((j : ℝ) + 1) * ((i : ℝ) + 1) -
      ((j : ℝ) + 1) ^ 2)) with hE
    have hS : 0 < ∑ r, E r := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
    have hqE : q j = E j / ∑ r, E r := rfl
    have h1 : E j ≤ 1 / (16 * n) * E i := by
      have h2 : (1 : ℝ) / (16 * n) = Real.exp (-Real.log (16 * n)) := by
        rw [Real.exp_neg, Real.exp_log h16, one_div]
      rw [h2, hE]
      simp only
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : (1 : ℝ) ≤ ((j : ℝ) - i) ^ 2 := by
        have h4 : (j : ℤ) - (i : ℤ) ≠ 0 := by
          intro h; apply hj; ext; omega
        have h5 : (1 : ℤ) ≤ ((j : ℤ) - i) ^ 2 := by
          have := sq_nonneg ((j : ℤ) - i)
          have h6 : ((j : ℤ) - i) ^ 2 ≠ 0 := pow_ne_zero 2 h4
          omega
        exact_mod_cast h5
      nlinarith [mul_le_mul_of_nonneg_left h3 hκ]
    have h7 : E i ≤ ∑ r, E r :=
      Finset.single_le_sum (f := E) (fun r _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    rw [hqE, div_le_iff₀ hS]
    exact h1.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
  change ∑ j, |q j - if i = j then 1 else 0| ≤ 1 / 8
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  have hsum := hprob.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have h8 : ∑ j ∈ Finset.univ.erase i, |q j - if i = j then 1 else 0| = ∑ j ∈ Finset.univ.erase i, q j :=
    Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm, sub_zero, abs_of_nonneg (hprob.1 j)]
  have h9 : ∑ j ∈ Finset.univ.erase i, q j ≤ (n - 1) * (1 / (16 * n)) := by
    refine (Finset.sum_le_sum fun j hj => hsmall j (Finset.ne_of_mem_erase hj)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  have h10 : 0 ≤ ∑ j ∈ Finset.univ.erase i, q j := Finset.sum_nonneg fun j _ => hprob.1 j
  have h11 : ((n : ℝ) - 1) * (1 / (16 * n)) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_div_iff₀ h16 (by norm_num)]; linarith
  rw [h8, abs_of_nonpos (by linarith)]
  linarith

/-! ## The total jump rate bounds the current -/

lemma entryNorm_add_le (J K : Fin n → Fin n → ℝ) : entryNorm (J + K) ≤ entryNorm J + entryNorm K := by
  unfold entryNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le _ _

lemma entryNorm_smul (c : ℝ) (J : Fin n → Fin n → ℝ) : entryNorm (c • J) = |c| * entryNorm J := by
  unfold entryNorm
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

lemma entryNorm_wedge_le {p q : Vec n} (hp : IsProb p) (hq : IsProb q) : entryNorm (wedge p q) ≤ 2 := by
  have h1 : entryNorm (wedge p q) ≤ ∑ i, ∑ j, (p i * q j + p j * q i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      have h2 := mul_nonneg (hp.1 i) (hq.1 j)
      have h3 := mul_nonneg (hp.1 j) (hq.1 i)
      simp only [wedge]; rw [abs_le]; constructor <;> linarith
  refine h1.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, hq.2]; norm_num

lemma entryNorm_total {U : Type*} {q : U → Vec n} (hq : ∀ u, IsProb (q u)) (w : Word U) : ∀ {p : Vec n},
    IsProb p → entryNorm (totalOutput (fun u => destGen (q u)) (fun u => edgeCurrent (destGen (q u))) w p) ≤
      2 * duration w := by
  induction w with
  | nil => intro p _; simp [totalOutput, entryNorm]
  | cons a w ih =>
    intro p hp
    have ht : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    have h1 := (hq a.1).2
    have h0 : ∑ i, q a.1 i ≠ 0 := by rw [h1]; exact one_ne_zero
    have h2 := ih ((isGenerator_destGen (hq a.1).1).flow_prob ht hp)
    rw [totalOutput, duration_cons]
    refine (entryNorm_add_le _ _).trans ?_
    have h3 := holdCurrent h0 (a.2 : ℝ) hp.2
    rw [equilibrium_of_sum_one h1, h1, one_mul] at h3
    rw [h3, entryNorm_smul]
    have h4 := Real.add_one_le_exp (-(a.2 : ℝ))
    have h5 : Real.exp (-(a.2 : ℝ)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    rw [abs_of_nonneg (by linarith)]
    have h6 : (1 - Real.exp (-(a.2 : ℝ))) * entryNorm (wedge p (q a.1)) ≤ a.2 * 2 :=
      mul_le_mul (by linarith) (entryNorm_wedge_le hp (hq a.1))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ht
    linarith

lemma entryNorm_currents {U : Type*} {q : U → Vec n} (hq : ∀ u, IsProb (q u)) {P : Word U → Prop}
    {J : Fin n → Fin n → ℝ} (hJ : J ∈ currents q P) : entryNorm J ≤ 2 := by
  obtain ⟨w, p, hw, -, hp, -, rfl⟩ := hJ
  have hT := duration_pos hw
  rw [entryNorm_smul, abs_of_pos (inv_pos.2 hT), inv_mul_le_iff₀ hT]
  linarith [entryNorm_total hq w hp]

/-! ## Three blocks -/

/-- The indicator of the block `[l k, (l + 1) k)`. -/
def blockOf (n k l : ℕ) : Vec n := fun i => if l * k ≤ i.1 ∧ i.1 < (l + 1) * k then 1 else 0

lemma sum_blockOf {k l : ℕ} (h : (l + 1) * k ≤ n) : ∑ i, blockOf n k l i = k := by
  have h1 : ∑ i : Fin n, blockOf n k l i =
      ∑ i ∈ Finset.range n, if l * k ≤ i ∧ i < (l + 1) * k then (1 : ℝ) else 0 :=
    Fin.sum_univ_eq_sum_range (fun i => if l * k ≤ i ∧ i < (l + 1) * k then (1 : ℝ) else 0) n
  rw [h1, Finset.sum_boole]
  have h2 : (Finset.range n).filter (fun i => l * k ≤ i ∧ i < (l + 1) * k) = Finset.Ico (l * k) ((l + 1) * k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2, Nat.card_Ico]
  congr 1
  rw [Nat.succ_mul]; omega

/-- The circulation `A → B → C → A`. -/
def threeBlock (n k : ℕ) : Fin n → Fin n → ℝ :=
  wedge (blockOf n k 0) (blockOf n k 1) + wedge (blockOf n k 1) (blockOf n k 2) +
    wedge (blockOf n k 2) (blockOf n k 0)

lemma threeBlock_mem {k : ℕ} (hk : 3 * k ≤ n) : threeBlock n k ∈ circulations (⊤ : SimpleGraph (Fin n)) := by
  rw [mem_circulations_top]
  have s0 := sum_blockOf (n := n) (k := k) (l := 0) (by omega)
  have s1 := sum_blockOf (n := n) (k := k) (l := 1) (by omega)
  have s2 := sum_blockOf (n := n) (k := k) (l := 2) (by omega)
  constructor
  · intro i j; simp only [threeBlock, wedge, Pi.add_apply]; ring
  · intro i
    simp only [threeBlock, wedge, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, s0, s1, s2]; ring

/-- The unordered product of the blocks. -/
def blockPairs (n k : ℕ) (i j : Fin n) : ℝ :=
  blockOf n k 0 i * blockOf n k 1 j + blockOf n k 1 i * blockOf n k 0 j +
    (blockOf n k 1 i * blockOf n k 2 j + blockOf n k 2 i * blockOf n k 1 j) +
    (blockOf n k 2 i * blockOf n k 0 j + blockOf n k 0 i * blockOf n k 2 j)

lemma blockOf_cases (n k : ℕ) (i : Fin n) :
    (blockOf n k 0 i = 1 ∧ blockOf n k 1 i = 0 ∧ blockOf n k 2 i = 0) ∨
    (blockOf n k 0 i = 0 ∧ blockOf n k 1 i = 1 ∧ blockOf n k 2 i = 0) ∨
    (blockOf n k 0 i = 0 ∧ blockOf n k 1 i = 0 ∧ blockOf n k 2 i = 1) ∨
    (blockOf n k 0 i = 0 ∧ blockOf n k 1 i = 0 ∧ blockOf n k 2 i = 0) := by
  unfold blockOf
  rcases lt_or_ge i.1 k with h | h
  · left; refine ⟨ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)⟩
  rcases lt_or_ge i.1 (2 * k) with h2 | h2
  · right; left; refine ⟨ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)⟩
  rcases lt_or_ge i.1 (3 * k) with h3 | h3
  · right; right; left; refine ⟨ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)⟩
  · right; right; right; refine ⟨ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)⟩

lemma threeBlock_abs (n k : ℕ) (i j : Fin n) :
    |threeBlock n k i j| = blockPairs n k i j ∧ threeBlock n k i j ^ 2 = blockPairs n k i j := by
  simp only [threeBlock, blockPairs, wedge, Pi.add_apply]
  rcases blockOf_cases n k i with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    rcases blockOf_cases n k j with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
    rw [a, b, c, a', b', c'] <;> norm_num

lemma sum_blockPairs {k : ℕ} (hk : 3 * k ≤ n) : ∑ i, ∑ j, blockPairs n k i j = 6 * (k : ℝ) ^ 2 := by
  have s0 := sum_blockOf (n := n) (k := k) (l := 0) (by omega)
  have s1 := sum_blockOf (n := n) (k := k) (l := 1) (by omega)
  have s2 := sum_blockOf (n := n) (k := k) (l := 2) (by omega)
  simp only [blockPairs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, s0, s1, s2]; ring

/-! ## The radius -/

lemma zero_mem_radius {U : Type*} (q : U → Vec n) (T : ℝ) : (0 : ℝ) ∈ {ρ : ℝ | 0 ≤ ρ ∧
    ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ρ → J ∈ currents q fun w => duration w = T} :=
  ⟨le_rfl, fun J _ h => absurd h (not_lt.2 (frobenius_nonneg J))⟩

/-- No ball of currents of normalized levels is larger. -/
lemma radius_upper (hn : 3 ≤ n) {U : Type*} {q : U → Vec n} (hq : ∀ u, IsProb (q u)) {P : Word U → Prop}
    {ρ : ℝ} (hρ : ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ρ → J ∈ currents q P) :
    ρ ≤ Real.sqrt 6 / (3 * (n / 3 : ℕ)) := by
  set k := n / 3 with hk
  have hk1 : 1 ≤ k := by omega
  have hk3 : 3 * k ≤ n := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  have h66 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hent : entryNorm (threeBlock n k) = 6 * (k : ℝ) ^ 2 := by
    rw [← sum_blockPairs hk3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (threeBlock_abs n k i j).1
  have hfro : frobenius (threeBlock n k) = Real.sqrt 6 * k := by
    unfold frobenius
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (threeBlock_abs n k i j).2,
      sum_blockPairs hk3, Real.sqrt_mul (by norm_num), Real.sqrt_sq hk0.le]
  by_contra hcon
  set R := Real.sqrt 6 / (3 * (k : ℝ)) with hR
  have hRρ : R < ρ := not_le.1 hcon
  have hR0 : 0 < R := by positivity
  set s := (ρ + R) / 2 / (Real.sqrt 6 * k) with hs
  have hs0 : 0 < s := by
    have : 0 < ρ + R := by linarith
    positivity
  have hsf : frobenius (s • threeBlock n k) = (ρ + R) / 2 := by
    have h1 : frobenius (s • threeBlock n k) = s * frobenius (threeBlock n k) := by
      unfold frobenius
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
    rw [h1, hfro, hs]; field_simp
  have h2 := entryNorm_currents hq (hρ _ (Submodule.smul_mem _ s (threeBlock_mem hk3)) (by rw [hsf]; linarith))
  rw [entryNorm_smul, abs_of_pos hs0, hent] at h2
  have h3 : s * (6 * (k : ℝ) ^ 2) = (ρ + R) / 2 * (Real.sqrt 6 * k) := by
    rw [hs]; field_simp; rw [h66]
  have h4 : R * (Real.sqrt 6 * k) = 2 := by
    rw [hR]; field_simp; rw [h66]; norm_num
  rw [h3] at h2
  have h5 : 0 < Real.sqrt 6 * k := by positivity
  nlinarith

lemma bddAbove_radius (hn : 3 ≤ n) {U : Type*} {q : U → Vec n} (hq : ∀ u, IsProb (q u)) (T : ℝ) :
    BddAbove {ρ : ℝ | 0 ≤ ρ ∧ ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ρ →
      J ∈ currents q fun w => duration w = T} :=
  ⟨_, fun _ h => radius_upper hn hq h.2⟩

lemma radius_le (hn : 3 ≤ n) {U : Type*} {q : U → Vec n} (hq : ∀ u, IsProb (q u)) (T : ℝ) :
    synthesisRadius q T ≤ Real.sqrt 6 / (3 * (n / 3 : ℕ)) :=
  csSup_le ⟨0, zero_mem_radius q T⟩ fun _ h => radius_upper hn hq h.2

lemma le_radius (hn : 3 ≤ n) {U : Type*} {q : U → Vec n} (hq : ∀ u, IsProb (q u)) {T ρ : ℝ} (h0 : 0 ≤ ρ)
    (h : ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < ρ →
      J ∈ currents q fun w => duration w = T) : ρ ≤ synthesisRadius q T :=
  le_csSup (bddAbove_radius hn hq T) ⟨h0, h⟩

/-- A word over levels `q ∘ f` is a word over the levels `q`. -/
lemma currents_comp {U V : Type*} (q : U → Vec n) (f : V → U) (T : ℝ) :
    currents (fun v => q (f v)) (fun w => duration w = T) ⊆ currents q fun w => duration w = T := by
  rintro J ⟨w, p, hw, hT, hp, hper, rfl⟩
  let g : Word V → Word U := fun w => w.map fun a => (f a.1, a.2)
  have hd : ∀ w : Word V, duration (g w) = duration w := fun w => by simp [g, duration, Function.comp_def]
  have hs : ∀ (w : Word V) (p : Vec n), finalState (fun u => destGen (q u)) (g w) p =
      finalState (fun v => destGen (q (f v))) w p := by
    intro w; induction w with
    | nil => intro p; rfl
    | cons a w ih => intro p; exact ih _
  have ho : ∀ (w : Word V) (p : Vec n), totalOutput (fun u => destGen (q u))
      (fun u => edgeCurrent (destGen (q u))) (g w) p =
      totalOutput (fun v => destGen (q (f v))) (fun v => edgeCurrent (destGen (q (f v)))) w p := by
    intro w; induction w with
    | nil => intro p; rfl
    | cons a w ih =>
      intro p
      change _ + totalOutput _ _ (g w) _ = _ + _
      rw [ih]
  exact ⟨g w, p, by simpa [g] using hw, (hd w).trans hT, hp, by rw [hs]; exact hper, by rw [hd, ho]⟩

lemma integerLevels_prob (hn : 1 ≤ n) (i : Fin n) : IsProb (integerLevels n i) := gaussian_prob hn _

theorem theorem_3_2_radius_proof (hn : 3 ≤ n) (T : ℝ) (hT : 0 < T) :
    (∀ i, IsProb (integerLevels n i) ∧
      ∑ j, |integerLevels n i j - if i = j then 1 else 0| ≤ 1 / 8) ∧
    (∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < synthesisRadius (integerLevels n) T →
      J ∈ currents (integerLevels n) fun w => duration w = T) ∧
    49 * blockGain n T / (128 * T) ≤ synthesisRadius (integerLevels n) T ∧
    synthesisRadius (integerLevels n) T ≤ synthesisRadius (gaussian n) T ∧
    synthesisRadius (gaussian n) T ≤ Real.sqrt 6 / (3 * (n / 3 : ℕ)) := by
  have hn1 : 1 ≤ n := by omega
  have hp := integerLevels_prob hn1
  refine ⟨fun i => ⟨hp i, integerLevels_near hn1 i⟩, fun J hJ h => ?_, ?_, ?_, radius_le hn (gaussian_prob hn1) T⟩
  · obtain ⟨ρ, hρ, hlt⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_radius (integerLevels n) T⟩ h
    exact hρ.2 J hJ hlt
  · have hc := blockGain_pos hn1 hT
    refine le_radius hn hp (by positivity) fun J hJ h => ?_
    exact outputs_mono _ _ (fun w hw => hw.1) (theorem_3_2_construction_proof hn (integerLevels n) hp
      (integerLevels_near hn1) T hT J hJ (Or.inr h))
  · refine csSup_le_csSup (bddAbove_radius hn (gaussian_prob hn1) T) ⟨0, zero_mem_radius _ T⟩ ?_
    rintro ρ ⟨h0, hρ⟩
    exact ⟨h0, fun J hJ h => currents_comp (gaussian n) (fun k : Fin n => (k : ℝ) + 1) T (hρ J hJ h)⟩

/-! ## The order `1/n` -/

/-- The gain of a block is bounded below as soon as `T ≥ n`. -/
lemma blockGain_ge (hn : 1 ≤ n) {T : ℝ} (hT : n ≤ T) :
    (1 - Real.exp (-(1 / 16))) ^ 2 / 3 ≤ blockGain n T := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 / 16 ≤ T / (16 * n) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h2 : Real.exp (-(T / (16 * n))) ≤ Real.exp (-(1 / 16)) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-(1 / 16) : ℝ) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have h4 := Real.exp_pos (-(T / (16 * (n : ℝ))))
  unfold blockGain
  set x := Real.exp (-(T / (16 * n)))
  refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) ?_
  nlinarith

theorem theorem_3_2_order_proof (β : ℝ) (hβ : 1 ≤ β) :
    ∃ c₁ c₂ m : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < m ∧ ∀ n : ℕ, 3 ≤ n →
      (∀ T : ℝ, n ≤ T → c₁ / n ≤ synthesisRadius (integerLevels n) T ∧
        synthesisRadius (integerLevels n) T ≤ c₂ / n ∧
        ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)), frobenius J < c₁ / n →
          J ∈ currents (integerLevels n) fun w => duration w = T ∧ (w.length : ℝ) ≤ m * n * T ∧
            (T ≤ β * n → w.length ≤ 16 * n * (2 * n - 1))) ∧
      c₁ / n ≤ sSup {r | ∃ T, 0 < T ∧ r = synthesisRadius (integerLevels n) T} ∧
      sSup {r | ∃ T, 0 < T ∧ r = synthesisRadius (integerLevels n) T} ≤ c₂ / n := by
  set g := (1 - Real.exp (-(1 / 16) : ℝ)) ^ 2 / 3 with hg
  have hg0 : 0 < g := by
    have : Real.exp (-(1 / 16) : ℝ) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    have : 0 < 1 - Real.exp (-(1 / 16) : ℝ) := by linarith
    positivity
  set β' := max β 2 with hβ'
  have hβ'0 : 0 < β' := lt_of_lt_of_le two_pos (le_max_right _ _)
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨49 * g / (128 * β'), 5 * Real.sqrt 6 / 3, 32, by positivity, by positivity, by norm_num,
    fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp := integerLevels_prob hn1
  have hupper : ∀ T, synthesisRadius (integerLevels n) T ≤ 5 * Real.sqrt 6 / 3 / n := fun T => by
    refine (radius_le hn hp T).trans ?_
    have hk : (0 : ℝ) < (n / 3 : ℕ) := by exact_mod_cast (by omega : 0 < n / 3)
    have hk5 : (n : ℝ) ≤ 5 * (n / 3 : ℕ) := by exact_mod_cast (by omega : n ≤ 5 * (n / 3))
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk5 h6.le]
  -- the construction for `n ≤ T ≤ β' n`
  have hdirect : ∀ T : ℝ, n ≤ T → T ≤ β' * n → ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)),
      frobenius J < 49 * g / (128 * β') / n → J ∈ currents (integerLevels n) fun w => duration w = T ∧
        w.length ≤ 16 * n * (2 * n - 1) := by
    intro T hnT hTβ J hJ hfro
    have hT : 0 < T := hn0.trans_le hnT
    refine theorem_3_2_construction_proof hn (integerLevels n) hp (integerLevels_near hn1) T hT J hJ
      (Or.inr (hfro.trans_le ?_))
    have h1 := blockGain_ge hn1 hnT
    rw [div_div]
    exact div_le_div₀ (mul_nonneg (by norm_num) (blockGain_pos hn1 hT).le) (by rw [hg]; linarith)
      (by positivity) (by nlinarith)
  have hlen : (16 * n * (2 * n - 1) : ℕ) ≤ 32 * (n : ℝ) * n := by
    have : 16 * n * (2 * n - 1) ≤ 32 * n * n := by
      calc 16 * n * (2 * n - 1) ≤ 16 * n * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 32 * n * n := by ring
    exact_mod_cast this
  have hall : ∀ T : ℝ, n ≤ T → ∀ J ∈ circulations (⊤ : SimpleGraph (Fin n)),
      frobenius J < 49 * g / (128 * β') / n → J ∈ currents (integerLevels n) fun w => duration w = T ∧
        (w.length : ℝ) ≤ 32 * n * T ∧ (T ≤ β * n → w.length ≤ 16 * n * (2 * n - 1)) := by
    intro T hnT J hJ hfro
    by_cases hTβ : T ≤ β * n
    · refine outputs_mono _ _ (fun w hw => ⟨hw.1, ?_, fun _ => hw.2⟩) (hdirect T hnT
        (hTβ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le)) J hJ hfro)
      have h1 : (w.length : ℝ) ≤ (16 * n * (2 * n - 1) : ℕ) := by exact_mod_cast hw.2
      refine h1.trans (hlen.trans ?_)
      exact mul_le_mul_of_nonneg_left hnT (by positivity)
    · -- repetition of a word of a period between `n` and `2 n`
      set k := ⌊T / n⌋₊ with hk
      have hTn : 1 ≤ T / n := by rw [le_div_iff₀ hn0, one_mul]; exact hnT
      have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hTn)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkle : (k : ℝ) * n ≤ T := by
        have := Nat.floor_le (zero_le_one.trans hTn)
        rwa [← hk, le_div_iff₀ hn0] at this
      have hklt : T < (k + 1) * n := by
        have := Nat.lt_floor_add_one (T / n)
        rwa [← hk, div_lt_iff₀ hn0] at this
      have hlow : (n : ℝ) ≤ T / k := by rw [le_div_iff₀ hk0]; linarith
      have hupp : T / k ≤ β' * n := by
        rw [div_le_iff₀ hk0]
        have h1 : 2 * (n : ℝ) * k ≤ β' * n * k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0.le) hk0.le
        nlinarith
      obtain ⟨w, p, hw, ⟨hd, hl⟩, hprob, hper, rfl⟩ := hdirect (T / k) hlow hupp J hJ hfro
      refine mem_outputs_rep _ _ hw hprob hper (m := k) (by omega) ⟨?_, ?_, fun h => absurd h hTβ⟩
      · rw [duration_rep, hd]; field_simp
      · rw [length_rep]; push_cast
        have h1 : (w.length : ℝ) ≤ 32 * n * n := le_trans (by exact_mod_cast hl) hlen
        calc (k : ℝ) * w.length ≤ k * (32 * n * n) := mul_le_mul_of_nonneg_left h1 hk0.le
          _ = 32 * n * (k * n) := by ring
          _ ≤ 32 * n * T := mul_le_mul_of_nonneg_left hkle (by positivity)
  have hlower : ∀ T : ℝ, n ≤ T → 49 * g / (128 * β') / n ≤ synthesisRadius (integerLevels n) T :=
    fun T hnT => le_radius hn hp (by positivity) fun J hJ h =>
      outputs_mono _ _ (fun w hw => hw.1) (hall T hnT J hJ h)
  refine ⟨fun T hnT => ⟨hlower T hnT, hupper T, hall T hnT⟩, ?_, ?_⟩
  · refine (hlower n le_rfl).trans (le_csSup ⟨5 * Real.sqrt 6 / 3 / n, ?_⟩ ⟨n, hn0, rfl⟩)
    rintro _ ⟨T, -, rfl⟩; exact hupper T
  · refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨T, -, rfl⟩; exact hupper T

end NoPumping
