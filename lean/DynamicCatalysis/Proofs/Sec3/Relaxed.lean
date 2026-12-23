-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec3.Span

/-! # Section 3.2: programs of relaxed holds, palindromes, purification and the four-hold block

A relaxed hold is a pair `(w, x)` of a weight vector and a factor `x = e^{-t}`. It moves `z` to
`x z + (1 - x) w` and carries the current `(1 - x) z ∧ w`. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

variable {n : ℕ}

/-- A finite list of relaxed holds. -/
abbrev Program (n : ℕ) := List (Vec n × ℝ)

/-- The state after a program. -/
def Program.state : Program n → Vec n → Vec n
  | [], z => z
  | a :: L, z => Program.state L (a.2 • z + (1 - a.2) • a.1)

/-- The current of a program. -/
def Program.current : Program n → Vec n → Fin n → Fin n → ℝ
  | [], _ => 0
  | a :: L, z => (1 - a.2) • wedge z a.1 + Program.current L (a.2 • z + (1 - a.2) • a.1)

lemma state_append (L M : Program n) (z : Vec n) : (L ++ M).state z = M.state (L.state z) := by
  induction L generalizing z with
  | nil => rfl
  | cons a L ih => exact ih _

lemma current_append (L M : Program n) (z : Vec n) :
    (L ++ M).current z = L.current z + M.current (L.state z) := by
  induction L generalizing z with
  | nil => simp [Program.current, Program.state]
  | cons a L ih => rw [List.cons_append, Program.current, ih, Program.current, add_assoc]; rfl

/-! ## Symmetric programs -/

/-- The state is `X z + m` and the current is `z ∧ m`, with the same `m`. -/
def IsSymmetric (L : Program n) (X : ℝ) (m : Vec n) : Prop :=
  ∀ z, L.state z = X • z + m ∧ L.current z = wedge z m

/-- **The palindrome lemma:** the same hold in front of and behind a symmetric program. -/
lemma IsSymmetric.wrap {L : Program n} {X : ℝ} {m : Vec n} (h : IsSymmetric L X m) (w : Vec n) (x : ℝ) :
    IsSymmetric ((w, x) :: (L ++ [(w, x)])) (x ^ 2 * X) (x • m + ((1 - x) * (1 + x * X)) • w) := by
  intro z
  obtain ⟨h1, h2⟩ := h (x • z + (1 - x) • w)
  constructor
  · rw [Program.state, state_append, h1]
    ext i; simp only [Program.state, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [Program.current, current_append, h1, h2]
    ext i j
    simp only [Program.current, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring

lemma isSymmetric_nil : IsSymmetric ([] : Program n) 1 0 := fun z => by
  constructor
  · simp [Program.state]
  · ext i j; simp [Program.current, wedge]

/-- A program followed by its reverse is symmetric. -/
lemma isSymmetric_palindrome (M : Program n) (hM : ∀ a ∈ M, 0 < a.2 ∧ a.2 < 1) :
    ∃ X m, IsSymmetric (M ++ M.reverse) X m ∧ 0 < X ∧ X ≤ 1 ∧ (M ≠ [] → X < 1) := by
  induction M with
  | nil => exact ⟨1, 0, isSymmetric_nil, one_pos, le_rfl, fun h => absurd rfl h⟩
  | cons a M ih =>
    obtain ⟨X, m, h, h0, h1, -⟩ := ih fun c hc => hM c (List.mem_cons_of_mem _ hc)
    obtain ⟨a0, a1⟩ := hM a List.mem_cons_self
    have hlt : a.2 ^ 2 * X < 1 := by
      have : a.2 ^ 2 < 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a.2)]
    refine ⟨a.2 ^ 2 * X, a.2 • m + ((1 - a.2) * (1 + a.2 * X)) • a.1, ?_, by positivity, hlt.le,
      fun _ => hlt⟩
    · have e : a :: M ++ (a :: M).reverse = (a.1, a.2) :: ((M ++ M.reverse) ++ [(a.1, a.2)]) := by simp
      rw [e]; exact h.wrap a.1 a.2

/-! ## Purification -/

/-- A word over the pure settings as a program. -/
noncomputable def pureProgram (W : Word (Fin n)) : Program n :=
  W.map fun a => ((Pi.single a.1 1 : Vec n), Real.exp (-(a.2 : ℝ)))

lemma pureProgram_append (V W : Word (Fin n)) : pureProgram (V ++ W) = pureProgram V ++ pureProgram W :=
  List.map_append

/-- The combination of unit vectors that belongs to a list of coefficients. -/
noncomputable def combine (cs : List (Fin n × ℝ)) : Vec n :=
  (cs.map fun q => q.2 • (Pi.single q.1 1 : Vec n)).sum

/-- **Purification.** Pure holds in palindromic order replace a relaxed hold with the factor `X`. -/
lemma exists_pure (cs : List (Fin n × ℝ)) (hne : cs ≠ []) (hcs : ∀ q ∈ cs, 0 ≤ q.2) :
    ∀ s X : ℝ, 0 < s → 0 < X → X ≤ 1 → s * (cs.map Prod.snd).sum = 1 - X →
      ∃ W : Word (Fin n), duration W = -Real.log X ∧ W.length ≤ 2 * cs.length - 1 ∧
        IsSymmetric (pureProgram W) X (s • combine cs) := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons q cs ih =>
    intro s X hs hX hX1 hsum
    rw [List.map_cons, List.sum_cons] at hsum
    have hq := hcs q List.mem_cons_self
    have hcs' : ∀ c ∈ cs, 0 ≤ c.2 := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    have hrest : 0 ≤ (cs.map Prod.snd).sum := List.sum_nonneg fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact hcs' c hc
    have hcomb : combine (q :: cs) = q.2 • (Pi.single q.1 1 : Vec n) + combine cs := by simp [combine]
    by_cases hcsn : cs = []
    · -- one pure hold is enough
      subst hcsn
      simp only [List.map_nil, List.sum_nil, add_zero] at hsum
      have hc0 : combine ([] : List (Fin n × ℝ)) = 0 := rfl
      rw [hcomb, hc0, add_zero, smul_smul, hsum]
      rcases eq_or_lt_of_le hX1 with h1 | h1
      · subst h1
        refine ⟨[], by simp, by simp, ?_⟩
        rw [sub_self, zero_smul]; exact isSymmetric_nil
      · have ht : 0 < -Real.log X := neg_pos.2 (Real.log_neg hX h1)
        refine ⟨[(q.1, ⟨-Real.log X, ht⟩)], by simp, by simp, fun z => ?_⟩
        have he : Real.exp (-(-Real.log X)) = X := by rw [neg_neg, Real.exp_log hX]
        simp only [pureProgram, List.map_cons, List.map_nil, Program.state, Program.current, he, add_zero]
        refine ⟨trivial, ?_⟩
        ext i j; simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring
    · -- the outer layer by the intermediate value theorem
      have hsq0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
      have hsq1 : Real.sqrt X ≤ 1 := Real.sqrt_le_one.2 hX1
      have hsq2 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
      have hcont : ContinuousOn (fun x : ℝ => 1 - x + X / x - X) (Icc (Real.sqrt X) 1) := by
        refine ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.div continuousOn_id
          fun x hx => (hsq0.trans_le hx.1).ne')).sub continuousOn_const
      have hmem : s * q.2 ∈ Icc (1 - (1 : ℝ) + X / 1 - X) (1 - Real.sqrt X + X / Real.sqrt X - X) := by
        have h1 : X / Real.sqrt X = Real.sqrt X := by rw [div_eq_iff hsq0.ne', hsq2]
        rw [h1]
        exact ⟨by have := mul_nonneg hs.le hq; linarith, by have := mul_nonneg hs.le hrest; linarith⟩
      obtain ⟨x, hx, hψ⟩ := intermediate_value_Icc' hsq1 hcont hmem
      have hx0 : 0 < x := hsq0.trans_le hx.1
      simp only at hψ
      have hXx : X / x ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [hx.1, hsq0]
      have hinner : s / x * (cs.map Prod.snd).sum = 1 - X / x ^ 2 := by
        have h1 : s * (cs.map Prod.snd).sum = x - X / x := by linarith
        rw [div_mul_eq_mul_div, h1]; field_simp
      obtain ⟨W, hd, hl, hsym⟩ := ih hcsn hcs' (s / x) (X / x ^ 2) (by positivity) (by positivity) hXx hinner
      have hlen : 0 < cs.length := List.length_pos_iff.2 hcsn
      rcases eq_or_lt_of_le hx.2 with h1 | h1
      · subst h1
        have h0 : s * q.2 = 0 := by rw [← hψ]; ring
        refine ⟨W, by rw [hd]; simp, by rw [List.length_cons]; omega, ?_⟩
        rw [hcomb, smul_add, smul_smul, h0, zero_smul, zero_add]
        simpa using hsym
      · have ht : 0 < -Real.log x := neg_pos.2 (Real.log_neg hx0 h1)
        have he : Real.exp (-(-Real.log x)) = x := by rw [neg_neg, Real.exp_log hx0]
        refine ⟨(q.1, ⟨-Real.log x, ht⟩) :: (W ++ [(q.1, ⟨-Real.log x, ht⟩)]), ?_, ?_, ?_⟩
        · rw [duration_cons, duration_append, hd, Real.log_div hX.ne' (by positivity), Real.log_pow]
          simp only [duration_cons, duration_nil]; push_cast; ring
        · simp only [List.length_cons, List.length_append, List.length_nil]; omega
        · have h2 := hsym.wrap (Pi.single q.1 1 : Vec n) x
          have e1 : x ^ 2 * (X / x ^ 2) = X := by field_simp
          have e2 : x • ((s / x) • combine cs) + ((1 - x) * (1 + x * (X / x ^ 2))) • (Pi.single q.1 1 : Vec n) =
              s • combine (q :: cs) := by
            have e3 : (1 - x) * (1 + x * (X / x ^ 2)) = s * q.2 := by rw [← hψ]; field_simp; ring
            rw [hcomb, e3, smul_smul, smul_add, smul_smul, mul_div_cancel₀ _ hx0.ne', add_comm]
          rw [e1, e2] at h2
          have e4 : pureProgram ((q.1, ⟨-Real.log x, ht⟩) :: (W ++ [(q.1, ⟨-Real.log x, ht⟩)])) =
              ((Pi.single q.1 1 : Vec n), x) :: (pureProgram W ++ [((Pi.single q.1 1 : Vec n), x)]) := by
            simp only [pureProgram, List.map_cons, List.map_append, List.map_nil, he]
          rw [e4]; exact h2

lemma combine_finRange (w : Vec n) (s : ℝ) :
    s • combine ((List.finRange n).map fun i => (i, w i)) = s • w := by
  congr 1
  unfold combine
  rw [List.map_map]
  have : ((List.finRange n).map ((fun q : Fin n × ℝ => q.2 • (Pi.single q.1 1 : Vec n)) ∘ fun i => (i, w i))).sum =
      ∑ i, w i • (Pi.single i 1 : Vec n) := by rw [Fin.sum_univ_def]; rfl
  rw [this]
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- A program of relaxed holds of the same duration is a word of pure holds. -/
lemma exists_pure_program (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (R : Program n)
    (hR : ∀ h ∈ R, IsProb h.1 ∧ h.2 = Real.exp (-a)) :
    ∃ W : Word (Fin n), duration W = R.length * a ∧ W.length ≤ R.length * (2 * n - 1) ∧
      ∀ z, (pureProgram W).state z = R.state z ∧ (pureProgram W).current z = R.current z := by
  induction R with
  | nil => exact ⟨[], by simp, by simp, fun z => ⟨rfl, rfl⟩⟩
  | cons h R ih =>
    obtain ⟨W, hd, hl, hW⟩ := ih fun c hc => hR c (List.mem_cons_of_mem _ hc)
    obtain ⟨hw, hx⟩ := hR h List.mem_cons_self
    have hlt : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hsum : (((List.finRange n).map fun i => (i, h.1 i)).map Prod.snd).sum = 1 := by
      rw [List.map_map, ← hw.2, Fin.sum_univ_def]; rfl
    obtain ⟨V, hVd, hVl, hV⟩ := exists_pure ((List.finRange n).map fun i => (i, h.1 i))
      (by simp; omega) (fun q hq => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq; exact hw.1 i)
      (1 - Real.exp (-a)) (Real.exp (-a)) (sub_pos.2 hlt) (Real.exp_pos _) hlt.le (by rw [hsum, mul_one])
    rw [combine_finRange] at hV
    rw [List.length_map, List.length_finRange] at hVl
    refine ⟨V ++ W, ?_, ?_, fun z => ?_⟩
    · rw [duration_append, hVd, hd, Real.log_exp, List.length_cons]; push_cast; ring
    · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
    · obtain ⟨h1, h2⟩ := hV z
      rw [pureProgram_append, state_append, current_append, h1, h2, (hW _).1, (hW _).2]
      constructor
      · rw [Program.state, hx]
      · rw [Program.current, hx]
        congr 1
        ext i j; simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring

/-! ## The four-hold block -/

/-- The perturbed block with the base weight `d`, the direction `v` and the perturbation `Y`. -/
noncomputable def block (lam : ℝ) (q : Vec n × Vec n × Vec n) : Program n :=
  [(q.1 + (1 / 2 : ℝ) • q.2.1 - (lam / (1 + lam + lam ^ 2)) • q.2.2, lam), (q.1 + q.2.2, lam),
    (q.1 - q.2.2, lam), (q.1 + (lam / (1 + lam + lam ^ 2)) • q.2.2, lam)]

/-- The block without the perturbation. -/
noncomputable def block₀ (lam : ℝ) (q : Vec n × Vec n × Vec n) : Program n :=
  [(q.1 + (1 / 2 : ℝ) • q.2.1, lam), (q.1, lam), (q.1, lam), (q.1, lam)]

/-- **The four-hold identity:** the exit state is unchanged, the current grows by `(c/2) v ∧ Y`. -/
lemma block_increment {lam : ℝ} (h0 : 0 < lam) (q : Vec n × Vec n × Vec n) (z : Vec n) :
    (block lam q).state z = (block₀ lam q).state z ∧
      (block lam q).current z = (block₀ lam q).current z +
        ((1 - lam) ^ 2 / (1 + lam + lam ^ 2) / 2) • wedge q.2.1 q.2.2 := by
  have hden : 1 + lam + lam ^ 2 ≠ 0 := by positivity
  constructor
  · ext i
    simp only [block, block₀, Program.state, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  · ext i j
    simp only [block, block₀, Program.current, wedge, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, add_zero]
    field_simp; ring

/-- The same for a list of blocks. -/
lemma blocks_increment {lam : ℝ} (h0 : 0 < lam) (B : List (Vec n × Vec n × Vec n)) :
    ∀ z : Vec n, Program.state (B.flatMap (block lam)) z = Program.state (B.flatMap (block₀ lam)) z ∧
      Program.current (B.flatMap (block lam)) z = Program.current (B.flatMap (block₀ lam)) z +
        ((1 - lam) ^ 2 / (1 + lam + lam ^ 2) / 2) • (B.map fun q => wedge q.2.1 q.2.2).sum := by
  induction B with
  | nil => intro z; simp [Program.state, Program.current]
  | cons q B ih =>
    intro z
    obtain ⟨h1, h2⟩ := block_increment h0 q z
    simp only [List.flatMap_cons, state_append, current_append, h1, h2]
    obtain ⟨h3, h4⟩ := ih ((block₀ lam q).state z)
    refine ⟨h3, ?_⟩
    rw [h4, List.map_cons, List.sum_cons, smul_add]; abel

end NoPumping
