-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Value
public import DynamicCatalysis.Proofs.Sec4.Outer

/-! # Section 4.2: a storage function on the grid

The value function `V` of the words is convex. Its envelope `φ(x) = min_z V(z) + |x - z|² / (2 ε)` is
semiconcave, and `q = (x - z) / ε` at the minimizer `z` is a subgradient of `V` at `z`. So `φ` satisfies
the inequality of the replica dual (4.3) up to an error of the order `ε + 1 / (ε N)`. -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {U : Type*}

/-! ## Algebra of generators and of vectors with a small oscillation -/

lemma IsGenerator.exit_sum {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (i : Fin n) :
    ∑ j, (if i = j then 0 else A j i) = -A i i := by
  have h1 := hA.column_sum i
  have h2 : ∀ j, A j i = (if i = j then 0 else A j i) + (if j = i then A i i else 0) := by
    intro j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
    ite_eq_left (Finset.mem_univ i)] at h1
  linarith

/-- The pairing `q · A x` as a sum over jumps. -/
lemma IsGenerator.pairing {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (q x : Vec n) :
    ∑ i, q i * (A *ᵥ x) i = ∑ i, ∑ j, if i = j then 0 else x i * A j i * (q j - q i) := by
  have h1 : ∀ i, ∑ j, (if i = j then 0 else x i * A j i * (q j - q i)) = ∑ j, q j * (A j i * x i) := by
    intro i
    have h2 : ∑ j, q j * (A j i * x i) = ∑ j, x i * A j i * (q j - q i) + (∑ j, A j i) * (x i * q i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, hA.column_sum i, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; ring
    · rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; rfl

lemma osc_signs (hn : 1 ≤ n) {q : Vec n} {a Λ : ℝ} (hq : ∀ i, a ≤ q i ∧ q i ≤ a + 2 * Λ)
    (hs : ∑ i, q i = 0) : a ≤ 0 ∧ 0 ≤ a + 2 * Λ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ _i : Fin n, a ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => (hq i).1
  have h2 : ∑ i, q i ≤ ∑ _i : Fin n, (a + 2 * Λ) := Finset.sum_le_sum fun i _ => (hq i).2
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

/-- A vector of sum zero with oscillation at most `2 Λ` has `‖q‖₁ ≤ n Λ`. -/
lemma l1_le_of_osc (hn : 1 ≤ n) {q : Vec n} {a Λ : ℝ} (hΛ : 0 ≤ Λ) (hq : ∀ i, a ≤ q i ∧ q i ≤ a + 2 * Λ)
    (hs : ∑ i, q i = 0) : l1 q ≤ n * Λ := by
  obtain ⟨ha, hb⟩ := osc_signs hn hq hs
  rcases eq_or_lt_of_le hΛ with h0 | h0
  · have : q = 0 := by
      ext i
      have h1 := hq i
      rw [← h0] at h1 hb
      exact le_antisymm (by simp only [Pi.zero_apply]; linarith [h1.2]) (by simp only [Pi.zero_apply]; linarith [h1.1])
    rw [this, l1_zero, ← h0, mul_zero]
  have h1 : ∀ i, 2 * Λ * |q i| ≤ (2 * a + 2 * Λ) * q i - 2 * a * (a + 2 * Λ) := by
    intro i
    obtain ⟨h2, h3⟩ := hq i
    rcases abs_cases (q i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 h3)]
    · nlinarith [mul_nonneg hb (sub_nonneg.2 h2)]
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  change 2 * Λ * l1 q ≤ _ at h2
  have h3 : -(a * (a + 2 * Λ)) ≤ Λ ^ 2 := by nlinarith [sq_nonneg (a + Λ)]
  have h4 : (n : ℝ) * -(a * (a + 2 * Λ)) ≤ n * Λ ^ 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
  have h5 : 2 * Λ * l1 q ≤ 2 * Λ * (n * Λ) := by nlinarith
  exact le_of_mul_le_mul_left h5 (by linarith)

lemma osc_product {s r a Λ : ℝ} (ha : a ≤ 0) (hb : 0 ≤ a + 2 * Λ) (hs : a ≤ s ∧ s ≤ a + 2 * Λ)
    (hr : a ≤ r ∧ r ≤ a + 2 * Λ) : s * (r - s) ≤ Λ ^ 2 := by
  rcases le_total 0 s with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.2 hr.2), mul_nonneg h (neg_nonneg.2 ha), sq_nonneg (Λ - s)]
  · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hr.1), mul_nonneg (neg_nonneg.2 h) hb,
      sq_nonneg (Λ + s)]

/-- The quadratic form of a generator on such a vector. -/
lemma IsGenerator.quad_le (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {R : ℝ}
    (hR : ∀ i, -A i i ≤ R) {q : Vec n} {a Λ : ℝ} (hq : ∀ i, a ≤ q i ∧ q i ≤ a + 2 * Λ)
    (hs : ∑ i, q i = 0) : ∑ i, q i * (A *ᵥ q) i ≤ n * (R * Λ ^ 2) := by
  obtain ⟨ha, hb⟩ := osc_signs hn hq hs
  rw [hA.pairing]
  have h1 : ∀ i, ∑ j, (if i = j then 0 else q i * A j i * (q j - q i)) ≤ R * Λ ^ 2 := by
    intro i
    calc _ ≤ ∑ j, (if i = j then 0 else A j i) * Λ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · simp
          · have h2 := mul_le_mul_of_nonneg_left (osc_product ha hb (hq i) (hq j)) (hA.rate_nonneg i j h)
            linarith
      _ = -A i i * Λ ^ 2 := by rw [← Finset.sum_mul, hA.exit_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hR i) (sq_nonneg Λ)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma nonpos_of_small {a d : ℝ} (h : ∀ t, 0 < t → t ≤ 1 → a ≤ t * d) : a ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hd : 0 < 2 * (|d| + 1) := by positivity
  have ht0 : 0 < min 1 (a / (2 * (|d| + 1))) := lt_min one_pos (by positivity)
  have h1 := h _ ht0 (min_le_left _ _)
  have h2 := (le_div_iff₀ hd).1 (min_le_right 1 (a / (2 * (|d| + 1))))
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self d) ht0.le
  nlinarith

/-! ## The envelope -/

/-- The squared Euclidean distance. -/
def sqDist (x z : Vec n) : ℝ := ∑ i, (x i - z i) ^ 2

/-- The function of `z` whose minimum is the envelope at `x`. -/
def envCost (Q : U → Matrix (Fin n) (Fin n) ℝ) (c : U → Vec n →ₗ[ℝ] ℝ) (H ε : ℝ) (x z : Vec n) : ℝ :=
  value Q c H z + sqDist x z / (2 * ε)

/-- `z` is a minimizer for `x`. -/
def IsNearest (Q : U → Matrix (Fin n) (Fin n) ℝ) (c : U → Vec n →ₗ[ℝ] ℝ) (H ε : ℝ) (x z : Vec n) : Prop :=
  IsProb z ∧ ∀ y, IsProb y → envCost Q c H ε x z ≤ envCost Q c H ε x y

variable {Q : U → Matrix (Fin n) (Fin n) ℝ} {c : U → Vec n →ₗ[ℝ] ℝ} {Λ H ε : ℝ}

lemma IsLevel.exists_nearest (h : IsLevel Q c Λ H) (hn : 1 ≤ n) (ε : ℝ) (x : Vec n) :
    ∃ z, IsNearest Q c H ε x z := by
  have hc : ContinuousOn (envCost Q c H ε x) {p | IsProb p} := by
    refine h.continuousOn_value.add (Continuous.continuousOn ?_)
    unfold sqDist; fun_prop
  obtain ⟨z, hz, hmin⟩ := isCompact_isProb.exists_isMinOn ⟨_, isProb_single ⟨0, hn⟩⟩ hc
  exact ⟨z, hz, fun y hy => hmin hy⟩

lemma isProb_segment {p q : Vec n} (hp : IsProb p) (hq : IsProb q) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsProb ((1 - t) • p + t • q) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (hp.1 i)) (mul_nonneg ht₀ (hq.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
    ring

/-- `(x - z) / ε` is a subgradient of the value function at the minimizer. -/
lemma IsLevel.subgradient (h : IsLevel Q c Λ H) (hε : 0 < ε) {x z y : Vec n} (hz : IsNearest Q c H ε x z)
    (hy : IsProb y) : value Q c H z + ∑ i, (x i - z i) / ε * (y i - z i) ≤ value Q c H y := by
  refine sub_nonpos.1 (nonpos_of_small (d := sqDist y z / (2 * ε)) fun t ht₀ ht₁ => ?_)
  have h1 := hz.2 _ (isProb_segment hz.1 hy ht₀.le ht₁)
  have h2 := h.value_convex hz.1 hy ht₀.le ht₁
  set G := ∑ i, (x i - z i) * (y i - z i) with hG
  have h3 : sqDist x ((1 - t) • z + t • y) = sqDist x z - 2 * t * G + t ^ 2 * sqDist y z := by
    unfold sqDist
    rw [hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h4 : ∑ i, (x i - z i) / ε * (y i - z i) = G / ε := by
    rw [hG, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  unfold envCost at h1
  rw [h3] at h1
  have h5 : (sqDist x z - 2 * t * G + t ^ 2 * sqDist y z) / (2 * ε) =
      sqDist x z / (2 * ε) - t * (G / ε) + t * (t * (sqDist y z / (2 * ε))) := by
    field_simp
  rw [h5] at h1
  rw [h4]
  refine le_of_mul_le_mul_left ?_ ht₀
  linarith

/-- The dynamic programming inequality at the minimizer, in the limit of a short hold. -/
lemma IsLevel.hamilton_jacobi (h : IsLevel Q c Λ H) (hε : 0 < ε) {x z : Vec n}
    (hz : IsNearest Q c H ε x z) (u : U) :
    ∑ i, (x i - z i) / ε * (Q u *ᵥ z) i + c u z ≤ H := by
  let g : ℝ → ℝ := fun t => ∑ i, (x i - z i) / ε * (flow (Q u) t z i - z i) +
    (∫ s in (0 : ℝ)..t, c u (flow (Q u) s z)) - H * t
  have hcont := continuous_comp_flow (Q u) (c u) z
  have hd : HasDerivAt g (∑ i, (x i - z i) / ε * (Q u *ᵥ z) i + c u z - H) 0 := by
    have h1 : HasDerivAt (fun t => ∑ i, (x i - z i) / ε * (flow (Q u) t z i - z i))
        (∑ i, (x i - z i) / ε * (Q u *ᵥ z) i) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have h2 := hasDerivAt_pi.1 (hasDerivAt_flow (Q u) z 0) i
      rw [flow_zero] at h2
      exact (h2.sub_const _).const_mul _
    have h2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, c u (flow (Q u) s z)) (c u z) 0 := by
      have := (hcont.integral_hasStrictDerivAt 0 0).hasDerivAt
      rwa [flow_zero] at this
    have h3 : HasDerivAt (fun t : ℝ => H * t) H 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul H
    exact (h1.add h2).sub h3
  have hg0 : g 0 = 0 := by simp [g, flow_zero]
  have hneg : ∀ t, 0 < t → g t ≤ 0 := fun t ht => by
    have h1 := h.value_step hz.1 u ht
    have h2 := h.subgradient hε hz ((h.generator u).flow_prob ht.le hz.1)
    simp only [g]; linarith
  have hlim := hd.tendsto_slope_zero_right
  have h4 := le_of_tendsto hlim (b := 0) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, hg0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt ht)) (hneg t ht))
  linarith

/-- The subgradient has oscillation at most `2 Λ`. -/
lemma IsLevel.oscillation (h : IsLevel Q c Λ H) (hn : 1 ≤ n) (hε : 0 < ε) {x z : Vec n} (hx : IsProb x)
    (hz : IsNearest Q c H ε x z) :
    ∃ a, ∀ i, a ≤ (x i - z i) / ε ∧ (x i - z i) / ε ≤ a + 2 * Λ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨o, ho⟩ := Finite.exists_min fun i => (x i - z i) / ε
  refine ⟨(x o - z o) / ε, fun j => ⟨ho j, ?_⟩⟩
  have hΛ := h.nonneg
  rcases eq_or_lt_of_le (hz.1.1 o) with h0 | h0
  · have h1 : 0 ≤ (x o - z o) / ε := by rw [← h0, sub_zero]; exact div_nonneg (hx.1 o) hε.le
    have h2 : ∑ i, (x i - z i) / ε = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hx.2, hz.1.2, sub_self, zero_div]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h1.trans (ho i)).1 h2 j (Finset.mem_univ j)
    rw [h3]; linarith
  · by_cases hj : j = o
    · subst hj; linarith
    let y : Vec n := z + z o • ((Pi.single j 1 : Vec n) - Pi.single o 1)
    have hyz : ∀ i, y i - z i = z o * ((Pi.single j 1 : Vec n) i - (Pi.single o 1 : Vec n) i) := fun i => by
      simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hy : IsProb y := by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 : y i = z i + z o * ((Pi.single j 1 : Vec n) i - (Pi.single o 1 : Vec n) i) := by
          rw [← hyz]; ring
        rw [h1]
        by_cases hi : i = o
        · subst hi; rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hj)]; linarith
        · rw [Pi.single_eq_of_ne hi, sub_zero]
          exact add_nonneg (hz.1.1 i) (mul_nonneg h0.le ((isProb_single j).1 i))
      · have h1 : ∑ i, (y i - z i) = 0 := by
          simp only [hyz]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, (isProb_single j).2, (isProb_single o).2, sub_self,
            mul_zero]
        rw [Finset.sum_sub_distrib, hz.1.2] at h1; linarith
    have h1 := h.subgradient hε hz hy
    have h2 := h.value_lipschitz hy hz.1
    have h3 : l1 (y - z) ≤ z o * 2 := by
      have : y - z = z o • ((Pi.single j 1 : Vec n) - Pi.single o 1) := by simp [y]
      rw [this, l1_smul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left ((isProb_single j).l1_sub_le (isProb_single o)) h0.le
    have h4 : ∑ i, (x i - z i) / ε * (y i - z i) = z o * ((x j - z j) / ε - (x o - z o) / ε) := by
      simp only [hyz]
      have h5 : ∀ i, (x i - z i) / ε * (z o * ((Pi.single j 1 : Vec n) i - (Pi.single o 1 : Vec n) i)) =
          (if i = j then z o * ((x i - z i) / ε) else 0) - (if i = o then z o * ((x i - z i) / ε) else 0) := by
        intro i
        simp only [Pi.single_apply]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j,
        Finset.sum_ite_eq' Finset.univ o, ite_eq_left (Finset.mem_univ j), ite_eq_left (Finset.mem_univ o)]
      ring
    rw [h4] at h1
    have h6 := mul_le_mul_of_nonneg_left h3 hΛ
    have h7 : z o * ((x j - z j) / ε - (x o - z o) / ε) ≤ z o * (2 * Λ) := by linarith
    have := le_of_mul_le_mul_left h7 h0
    linarith

/-! ## The jumps of one particle -/

lemma sqDist_jump {N : ℕ} (hN : 1 ≤ N) (k : Fin n → ℕ) (z : Vec n) {i j : Fin n} (hij : i ≠ j) :
    sqDist (fun l => ((k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l) / N) z =
      sqDist (frequency N k) z + 2 * ((frequency N k j - z j) - (frequency N k i - z i)) / N +
        2 / (N : ℝ) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold sqDist
  have h1 : ∀ l, (((k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l) / N - z l) ^ 2 =
      (frequency N k l - z l) ^ 2 +
        (if l = j then 2 * (frequency N k l - z l) / N + 1 / (N : ℝ) ^ 2 else 0) +
        (if l = i then -(2 * (frequency N k l - z l) / N) + 1 / (N : ℝ) ^ 2 else 0) := by
    intro l
    unfold frequency
    simp only [Pi.single_apply]
    by_cases hi : l = i
    · have hj : l ≠ j := fun h => hij (hi.symm.trans h)
      rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right hj, ite_eq_left hi]; field_simp; ring
    · rw [ite_eq_right hi, ite_eq_right hi]
      split_ifs
      · field_simp; ring
      · ring
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ j),
    ite_eq_left (Finset.mem_univ i)]
  ring

lemma isProb_frequency {N : ℕ} (hN : 1 ≤ N) {k : Fin n → ℕ} (hk : k ∈ grid n N) : IsProb (frequency N k) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine ⟨fun i => by unfold frequency; positivity, ?_⟩
  unfold frequency
  have h2 : ∑ i, (k i : ℝ) = N := by exact_mod_cast mem_grid.1 hk
  rw [← Finset.sum_div, h2, div_self hN0]

/-- The replica generator on the envelope: the envelope is semiconcave. -/
lemma replicaGen_envelope {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {R : ℝ}
    (hR : ∀ i, -A i i ≤ R) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) {k : Fin n → ℕ} (hk : k ∈ grid n N)
    {z : Vec n → Vec n} (hz : ∀ x, IsNearest Q c H ε x (z x)) :
    replicaGen A (fun k => envCost Q c H ε (frequency N k) (z (frequency N k))) k ≤
      ∑ i, (frequency N k i - z (frequency N k) i) / ε * (A *ᵥ frequency N k) i + R / (ε * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set x := frequency N k with hx
  let g : Vec n → ℝ := fun v => envCost Q c H ε (fun l => v l / N) (z fun l => v l / N)
  change replicaGen A (fun k => g fun l => (k l : ℝ)) k ≤ _
  rw [replicaGen_real, hA.pairing]
  have hxi : ∀ i, (k i : ℝ) = x i * N := fun i => by rw [hx]; unfold frequency; field_simp
  have hx0 : ∀ i, 0 ≤ x i := (isProb_frequency hN hk).1
  have hstep : ∀ i j, i ≠ j →
      g (fun l => (k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l) - g (fun l => (k l : ℝ)) ≤
        ((x j - z x j) / ε - (x i - z x i) / ε) / N + 1 / (ε * N ^ 2) := by
    intro i j hij
    have h1 := (hz fun l => ((k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l) / N).2 _
      (hz x).1
    have h2 : g (fun l => (k l : ℝ)) = envCost Q c H ε x (z x) := rfl
    rw [h2]
    refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
    unfold envCost
    rw [sqDist_jump hN k (z x) hij, ← hx]
    field_simp; ring
  have hterm : ∀ i j, (if i = j then 0 else (k i : ℝ) * A j i *
      (g (fun l => (k l : ℝ) - (Pi.single i 1 : Vec n) l + (Pi.single j 1 : Vec n) l) -
        g fun l => (k l : ℝ))) ≤
      (if i = j then 0 else x i * A j i * ((x j - z x j) / ε - (x i - z x i) / ε)) +
        x i * (if i = j then 0 else A j i) * (1 / (ε * N)) := by
    intro i j
    split_ifs with hij
    · simp
    · refine (mul_le_mul_of_nonneg_left (hstep i j hij)
        (mul_nonneg (Nat.cast_nonneg _) (hA.rate_nonneg i j hij))).trans (le_of_eq ?_)
      rw [hxi i]; field_simp
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have h3 : ∀ i, ∑ j, x i * (if i = j then 0 else A j i) * (1 / (ε * N)) = x i * -A i i * (1 / (ε * N)) := by
    intro i; rw [← Finset.sum_mul, ← Finset.mul_sum, hA.exit_sum]
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_mul]
  have h4 : ∑ i, x i * -A i i ≤ R := by
    calc _ ≤ ∑ i, x i * R := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (hx0 i)
      _ = R := by rw [← Finset.sum_mul, (isProb_frequency hN hk).2, one_mul]
  calc _ ≤ R * (1 / (ε * N)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [mul_one_div]

/-- **The storage function.** For every `ε > 0` the envelope certifies the level
`H + ε B + R / (ε N)` in the replica dual. -/
theorem IsLevel.exists_storage (h : IsLevel Q c Λ H) (hn : 1 ≤ n) {m R B : ℝ}
    (hm : ∀ u v, ‖c u v‖ ≤ m * l1 v) (hR : ∀ u i, -Q u i i ≤ R) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N)
    (hB : ∀ (u : U) (q : Vec n) (a : ℝ), ∑ i, q i = 0 → (∀ i, a ≤ q i ∧ q i ≤ a + 2 * Λ) →
      m * l1 q + ∑ i, q i * (Q u *ᵥ q) i ≤ B) :
    ∃ φ : (Fin n → ℕ) → ℝ, ∀ u, ∀ k ∈ grid n N,
      c u (frequency N k) + replicaGen (Q u) φ k ≤ H + ε * B + R / (ε * N) := by
  choose z hz using h.exists_nearest hn ε
  refine ⟨fun k => envCost Q c H ε (frequency N k) (z (frequency N k)), fun u k hk => ?_⟩
  have h1 := replicaGen_envelope (h.generator u) (hR u) hε hN hk hz
  set x := frequency N k with hx
  have hxp : IsProb x := isProb_frequency hN hk
  let q : Vec n := fun i => (x i - z x i) / ε
  have hxq : x = z x + ε • q := by
    ext i; simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have hs : ∑ i, q i = 0 := by
    simp only [q]; rw [← Finset.sum_div, Finset.sum_sub_distrib, hxp.2, (hz x).1.2, sub_self, zero_div]
  obtain ⟨a, ha⟩ := h.oscillation hn hε hxp (hz x)
  have h2 := hB u q a hs ha
  have h3 := h.hamilton_jacobi hε (hz x) u
  have h4 : c u x ≤ c u (z x) + ε * (m * l1 q) := by
    conv_lhs => rw [hxq]
    rw [map_add, map_smul, smul_eq_mul]
    have := (le_abs_self _).trans (hm u q)
    linarith [mul_le_mul_of_nonneg_left this hε.le]
  have h5 : ∑ i, q i * (Q u *ᵥ x) i = ∑ i, q i * (Q u *ᵥ z x) i + ε * ∑ i, q i * (Q u *ᵥ q) i := by
    conv_lhs => rw [hxq]
    rw [mulVec_add, mulVec_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  change _ ≤ ∑ i, q i * (Q u *ᵥ x) i + R / (ε * N) at h1
  change ∑ i, q i * (Q u *ᵥ z x) i + c u (z x) ≤ H at h3
  have h6 := mul_le_mul_of_nonneg_left h2 hε.le
  rw [mul_add] at h6
  linarith

end

end NoPumping
