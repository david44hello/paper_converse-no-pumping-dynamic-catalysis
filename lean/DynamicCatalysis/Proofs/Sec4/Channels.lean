-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec4.Outer
public import DynamicCatalysis.Proofs.Sec3.Basic
public import DynamicCatalysis.Proofs.Sec4.Binomial

/-! # Theorem 4.3 (2): two states with two parallel channels -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology

/-- The output of Theorem 4.3 (2): the net current through the measured channel. -/
noncomputable def channelOut (u : Fin 3) : Vec 2 →ₗ[ℝ] ℝ := scalarCurrent (channelGen u) (channelFraction u) 0 1

/-- The equilibrium probability of the first state. -/
noncomputable def channelEq : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 4]

/-! ## One hold -/

/-- The weights that turn the settings into destination-rate generators. -/
noncomputable def channelWeight : Fin 3 → Vec 2 := ![![1, 1], ![1, 1], ![1 / 2, 3 / 2]]

lemma channelGen_eq (u : Fin 3) : channelGen u = destGen (channelWeight u) := by
  ext i j
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
    simp [channelGen, destGen, channelWeight, Fin.sum_univ_two] <;> norm_num

lemma channelWeight_sum (u : Fin 3) : ∑ i, channelWeight u i = 2 := by
  fin_cases u <;> simp [channelWeight, Fin.sum_univ_two] <;> norm_num

lemma channelWeight_nonneg (u : Fin 3) (i : Fin 2) : 0 ≤ channelWeight u i := by
  fin_cases u <;> fin_cases i <;> simp [channelWeight] <;> norm_num

lemma isGenerator_channel (u : Fin 3) : IsGenerator (channelGen u) := by
  rw [channelGen_eq]; exact isGenerator_destGen (channelWeight_nonneg u)

lemma channel_flow (u : Fin 3) (t : ℝ) {p : Vec 2} (hp : ∑ i, p i = 1) :
    flow (channelGen u) t p 0 = Real.exp (-(2 * t)) * p 0 + (1 - Real.exp (-(2 * t))) * channelEq u := by
  have h2 : ∑ i, channelWeight u i ≠ 0 := by rw [channelWeight_sum]; norm_num
  rw [channelGen_eq, flow_destGen_prob h2 t hp, channelWeight_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, equilibrium, channelWeight_sum]
  congr 2
  fin_cases u <;> simp [channelWeight, channelEq] <;> norm_num

lemma channelOut_apply (u : Fin 3) (p : Vec 2) :
    channelOut u p = -(channelFraction u * (channelGen u *ᵥ p) 0) := by
  have h1 : channelOut u p = channelFraction u * (p 0 * channelGen u 1 0 - p 1 * channelGen u 0 1) := rfl
  have h2 : channelGen u 1 0 = -channelGen u 0 0 := by
    have := (isGenerator_channel u).column_sum 0
    rw [Fin.sum_univ_two] at this; linarith
  rw [h1, h2]
  simp only [mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- The output of one hold is the fraction times the loss of the first state. -/
lemma channel_hold (u : Fin 3) (t : ℝ) (p : Vec 2) :
    ∫ s in (0 : ℝ)..t, channelOut u (flow (channelGen u) s p) =
      channelFraction u * (p 0 - flow (channelGen u) t p 0) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => -(channelFraction u * flow (channelGen u) s p 0))
      (channelOut u (flow (channelGen u) s p)) s := fun s _ => by
    rw [channelOut_apply]
    exact ((hasDerivAt_pi.1 (hasDerivAt_flow (channelGen u) p s) 0).const_mul (channelFraction u)).neg
  have hc : Continuous fun s => channelOut u (flow (channelGen u) s p) :=
    continuous_comp_flow (channelGen u) (channelOut u) p
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), flow_zero]; ring

/-! ## The maximum of the region is zero -/

lemma exp_two_mem {t : ℝ} (ht : 0 ≤ t) : 0 < Real.exp (-(2 * t)) ∧ Real.exp (-(2 * t)) ≤ 1 :=
  ⟨Real.exp_pos _, by rw [Real.exp_le_one_iff]; linarith⟩

/-- The first state of a periodic trajectory has at most the probability `1/2`. -/
lemma channel_half (w : Word (Fin 3)) : ∀ {p : Vec 2}, IsProb p →
    Real.exp (-(2 * duration w)) * (1 / 2 - p 0) ≤ 1 / 2 - finalState channelGen w p 0 := by
  induction w with
  | nil => intro p _; simp [finalState]
  | cons a w ih =>
    intro p hp
    have ht : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    refine le_trans ?_ (ih ((isGenerator_channel a.1).flow_prob ht hp))
    rw [channel_flow a.1 a.2 hp.2, duration_cons]
    obtain ⟨h1, h2⟩ := exp_two_mem ht
    have h3 : Real.exp (-(2 * ((a.2 : ℝ) + duration w))) =
        Real.exp (-(2 * duration w)) * Real.exp (-(2 * a.2)) := by rw [← Real.exp_add]; congr 1; ring
    rw [h3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h4 : channelEq a.1 ≤ 1 / 2 := by
      rcases a with ⟨u, _⟩; fin_cases u <;> simp [channelEq] <;> norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4)]

lemma channel_output_le (w : Word (Fin 3)) : ∀ {p : Vec 2}, IsProb p → p 0 ≤ 1 / 2 →
    totalOutput channelGen channelOut w p ≤ 1 / 4 * (p 0 - finalState channelGen w p 0) := by
  induction w with
  | nil => intro p _ _; simp [totalOutput, finalState]
  | cons a w ih =>
    intro p hp hp0
    have ht : (0 : ℝ) ≤ a.2 := le_of_lt a.2.2
    have hq := (isGenerator_channel a.1).flow_prob ht hp
    have hhalf := channel_half [a] hp
    have hq0 : flow (channelGen a.1) a.2 p 0 ≤ 1 / 2 := by
      have h1 : 0 ≤ Real.exp (-(2 * duration [a])) * (1 / 2 - p 0) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      have h2 : finalState channelGen [a] p = flow (channelGen a.1) a.2 p := rfl
      rw [h2] at hhalf; linarith
    have h3 := ih hq hq0
    rw [totalOutput, finalState, channel_hold]
    have h4 : (channelFraction a.1 - 1 / 4) * (p 0 - flow (channelGen a.1) a.2 p 0) ≤ 0 := by
      rw [channel_flow a.1 a.2 hp.2]
      obtain ⟨h5, h6⟩ := exp_two_mem ht
      rcases a with ⟨u, τ⟩
      fin_cases u
      · simp [channelFraction]
      · simp only [channelFraction, channelEq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h5 h6 ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 hp0)]
      · simp [channelFraction]
    linarith

lemma channel_attainable_le {y : ℝ} (hy : y ∈ attainable channelGen channelOut) : y ≤ 0 := by
  obtain ⟨w, p, hw, -, hp, hper, rfl⟩ := hy
  have hT := duration_pos hw
  have h1 := channel_half w hp
  rw [hper] at h1
  have h2 : Real.exp (-(2 * duration w)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h3 : p 0 ≤ 1 / 2 := by nlinarith
  have h4 := channel_output_le w hp h3
  rw [hper, sub_self, mul_zero] at h4
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hT).le h4

/-- The state with equal probabilities. -/
noncomputable def half2 : Vec 2 := fun _ => 1 / 2

lemma half2_prob : IsProb half2 := ⟨fun _ => by norm_num [half2], by simp [half2]⟩

lemma channel_zero_mem : (0 : ℝ) ∈ attainable channelGen channelOut := by
  have h1 : channelGen 0 *ᵥ half2 = 0 := by
    ext i; fin_cases i <;> simp [channelGen, half2, mulVec, dotProduct, Fin.sum_univ_two]
  have hfix : ∀ t, flow (channelGen 0) t half2 = half2 := fun t =>
    (eq_flow_of_hasDerivAt _ (fun _ => half2) (fun t => by simpa [h1] using hasDerivAt_const t half2) t).symm
  refine ⟨[(0, ⟨1, one_pos⟩)], half2, by simp, trivial, half2_prob, hfix _, ?_⟩
  simp only [totalOutput, add_zero, channel_hold]
  rw [hfix]; simp

/-- Alternating settings 2 and 3 give a strictly negative current. -/
lemma channel_negative : ∃ y ∈ attainable channelGen channelOut, y < 0 := by
  set ex := Real.exp (-(2 * 1 : ℝ)) with hex
  have h0 : 0 < ex := Real.exp_pos _
  have h1 : ex < 1 := by rw [hex, Real.exp_lt_one_iff]; norm_num
  set a := (2 * ex + 1) / (4 * (1 + ex)) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a - 1 / 2 = -(1 / (4 * (1 + ex))) := by rw [ha]; field_simp; ring
  have ha2 : 0 < 1 / (4 * (1 + ex)) := by positivity
  let p : Vec 2 := ![a, 1 - a]
  have hp : IsProb p := by
    refine ⟨fun i => ?_, by simp [p, Fin.sum_univ_two]⟩
    fin_cases i
    · exact ha0
    · change 0 ≤ 1 - a; linarith
  have hp0 : p 0 = a := rfl
  let w : Word (Fin 3) := [(1, ⟨1, one_pos⟩), (2, ⟨1, one_pos⟩)]
  have hq : IsProb (flow (channelGen 1) 1 p) := (isGenerator_channel 1).flow_prob zero_le_one hp
  have hq0 : flow (channelGen 1) 1 p 0 = ex * a + (1 - ex) * (1 / 2) := by
    rw [channel_flow 1 1 hp.2, hp0, ← hex]; simp [channelEq]
  have hr : IsProb (flow (channelGen 2) 1 (flow (channelGen 1) 1 p)) :=
    (isGenerator_channel 2).flow_prob zero_le_one hq
  have hr0 : flow (channelGen 2) 1 (flow (channelGen 1) 1 p) 0 = a := by
    rw [channel_flow 2 1 hq.2, hq0, ← hex]
    simp only [channelEq, Matrix.cons_val]
    rw [ha]; field_simp; ring
  have hper : finalState channelGen w p = p := by
    change flow (channelGen 2) 1 (flow (channelGen 1) 1 p) = p
    have h2 := hr.2
    have h3 := hp.2
    rw [Fin.sum_univ_two] at h2 h3
    ext i
    fin_cases i
    · exact hr0
    · change flow (channelGen 2) 1 (flow (channelGen 1) 1 p) 1 = p 1
      rw [hr0] at h2; rw [hp0] at h3; linarith
  refine ⟨_, ⟨w, p, by simp [w], trivial, hp, hper, rfl⟩, ?_⟩
  have hdur : duration w = 2 := by simp [w]; norm_num
  have hout : totalOutput channelGen channelOut w p = (a - (ex * a + (1 - ex) * (1 / 2))) / 2 := by
    change (∫ s in (0 : ℝ)..1, channelOut 1 (flow (channelGen 1) s p)) +
      ((∫ s in (0 : ℝ)..1, channelOut 2 (flow (channelGen 2) s (flow (channelGen 1) 1 p))) + 0) = _
    rw [channel_hold, channel_hold, hr0, hq0, hp0]
    simp only [channelFraction, Matrix.cons_val]; ring
  rw [hdur, hout, smul_eq_mul]
  have h4 : a - (ex * a + (1 - ex) * (1 / 2)) = (1 - ex) * (a - 1 / 2) := by ring
  rw [h4, ha1]
  have := mul_pos (sub_pos.2 h1) ha2
  linarith

lemma channel_span : affineSpan ℝ (region channelGen channelOut) = ⊤ := by
  obtain ⟨y, hy, hneg⟩ := channel_negative
  refine eq_top_iff.2 fun z _ => ?_
  have h1 : (0 : ℝ) ∈ affineSpan ℝ (region channelGen channelOut) :=
    subset_affineSpan ℝ _ (subset_closure channel_zero_mem)
  have h2 : y ∈ affineSpan ℝ (region channelGen channelOut) :=
    subset_affineSpan ℝ _ (subset_closure hy)
  have h3 := AffineMap.lineMap_mem (z / y) h1 h2
  rwa [AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hneg.ne,
    vadd_eq_add, add_zero] at h3

lemma channel_greatest : IsGreatest (region channelGen channelOut) 0 :=
  ⟨subset_closure channel_zero_mem,
    fun _ hy => closure_minimal (fun _ h => channel_attainable_le h) isClosed_Iic hy⟩

/-! ## The binomial law -/

lemma grid2_weight {N : ℕ} {k : Fin 2 → ℕ} (hk : k ∈ grid 2 N) :
    bernsteinWeight half2 k = (N.choose (k 0) : ℝ) * (1 / 2) ^ N := by
  have hsum := mem_grid.1 hk
  have hk2 : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two] at hsum
  have h1 : Nat.multinomial Finset.univ k = N.choose (k 0) := by
    rw [hk2, Nat.multinomial_univ_two, ← hsum]
    simp only [Matrix.cons_val_zero]
    rw [Nat.choose_symm_add]; exact (Nat.add_choose (k 0) (k 1)).symm
  unfold bernsteinWeight half2
  rw [h1, Fin.prod_univ_two, ← pow_add, hsum]

/-- A sum over histograms of two states as a sum over a range. -/
lemma sum_grid2 (N : ℕ) (f : ℕ → ℝ) : ∑ k ∈ grid 2 N, f (k 0) = ∑ j ∈ Finset.range (N + 1), f j := by
  refine Finset.sum_nbij' (fun k => k 0) (fun j => ![j, N - j]) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_grid.1 hk
    rw [Fin.sum_univ_two] at this
    rw [Finset.mem_range]; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [mem_grid, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · intro k hk
    have := mem_grid.1 hk
    rw [Fin.sum_univ_two] at this
    ext i
    fin_cases i
    · rfl
    · change N - k 0 = k 1; omega
  · intro j _; rfl
  · intro k _; rfl

/-- The feedback: the measured channel is wide while the first state is the fuller one. -/
def channelFeedback (k : Fin 2 → ℕ) : Fin 3 := if k 1 ≤ k 0 then 1 else 0

theorem channel_lower (N : ℕ) (hN : 2 ≤ N) (hev : Even N) :
    ∃ J ∈ outerRegion channelGen channelOut N, (N.choose (N / 2) : ℝ) / (4 * 2 ^ N) ≤ J := by
  classical
  obtain ⟨m, hm⟩ := hev
  have hN2 : N = 2 * m := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsame : ∀ k, channelGen (channelFeedback k) = channelGen 0 := by
    intro k; unfold channelFeedback; split_ifs <;> rfl
  have hA0 : channelGen 0 *ᵥ half2 = 0 := by
    ext i; fin_cases i <;> simp [channelGen, half2, mulVec, dotProduct, Fin.sum_univ_two]
  have hP := fun φ => proposition_4_1_proof (channelGen 0) (isGenerator_channel 0).column_sum N (by omega) φ
    (channelOut 0)
  let ι := {k // k ∈ grid 2 N}
  have hsub : ∀ f : (Fin 2 → ℕ) → ℝ, ∑ k : ι, f k.1 = ∑ k ∈ grid 2 N, f k := fun f =>
    Finset.sum_coe_sort (grid 2 N) f
  have hbal : ∀ φ, ∑ k : ι, bernsteinWeight half2 k.1 *
      replicaGen (channelGen (channelFeedback k.1)) φ k.1 = 0 := by
    intro φ
    simp only [hsame]
    rw [hsub fun k => bernsteinWeight half2 k * replicaGen (channelGen 0) φ k, ← ((hP φ).1 half2).2, hA0,
      map_zero]
  have hw1 : ∑ k : ι, bernsteinWeight half2 k.1 = 1 := by
    rw [hsub fun k => bernsteinWeight half2 k]; exact ((hP 0).2.1 half2 half2_prob).2.1
  have hmem := mem_outer_of_finite (Q := channelGen) (C := channelOut)
    (fun k : ι => weight_nonneg half2_prob.1 k.1) hw1 (fun k : ι => k.2) (fun k => channelFeedback k.1) hbal
  refine ⟨_, hmem, le_of_eq ?_⟩
  have hcur : ∀ k : ι, bernsteinWeight half2 k.1 • channelOut (channelFeedback k.1) (frequency N k.1) =
      1 / 2 * (bernsteinWeight half2 k.1 * frequency N k.1 0 - bernsteinWeight half2 k.1 * frequency N k.1 1) +
        1 / 4 * ((N.choose (k.1 0) : ℝ) * (1 / 2) ^ N * (|2 * (k.1 0 : ℝ) - N| / N)) := by
    intro k
    have hk := mem_grid.1 k.2
    rw [Fin.sum_univ_two] at hk
    have hk' : (k.1 1 : ℝ) = N - k.1 0 := by
      have : (k.1 0 : ℝ) + k.1 1 = N := by exact_mod_cast hk
      linarith
    have h1 : channelOut (channelFeedback k.1) (frequency N k.1) =
        channelFraction (channelFeedback k.1) * (frequency N k.1 0 - frequency N k.1 1) := by
      rw [channelOut_apply, hsame]
      simp [channelGen, mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [h1, ← grid2_weight k.2, smul_eq_mul]
    unfold frequency channelFeedback
    rw [hk']
    split_ifs with h
    · have h2 : (0 : ℝ) ≤ 2 * (k.1 0 : ℝ) - N := by
        have : (k.1 1 : ℝ) ≤ k.1 0 := by exact_mod_cast h
        linarith
      rw [abs_of_nonneg h2]; simp only [channelFraction, Matrix.cons_val]; field_simp; ring
    · have h2 : 2 * (k.1 0 : ℝ) - N ≤ 0 := by
        have : (k.1 0 : ℝ) ≤ k.1 1 := by exact_mod_cast (not_le.1 h).le
        linarith
      rw [abs_of_nonpos h2]; simp only [channelFraction, Matrix.cons_val]; field_simp; ring
  rw [Finset.sum_congr rfl fun k _ => hcur k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hmean : ∀ i, ∑ k : ι, bernsteinWeight half2 k.1 * frequency N k.1 i = 1 / 2 := by
    intro i
    rw [hsub fun k => bernsteinWeight half2 k * frequency N k i, hM]
    exact sum_weight_frequency M half2_prob.2 i
  rw [hmean, hmean, sub_self, mul_zero, zero_add,
    hsub fun k => (N.choose (k 0) : ℝ) * (1 / 2) ^ N * (|2 * (k 0 : ℝ) - N| / N),
    sum_grid2 N fun j => (N.choose j : ℝ) * (1 / 2) ^ N * (|2 * (j : ℝ) - N| / N)]
  have hold := mean_abs_binomial m (by omega)
  simp only [← hN2] at hold
  rw [show N / 2 = m by omega, ← hold, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.one_div_pow]; field_simp

/-! ## The asymptotic form -/

lemma channel_asymptotic : Tendsto (fun m : ℕ => ((2 * m).choose m : ℝ) / (4 * 2 ^ (2 * m)) /
    (1 / (2 * Real.sqrt (2 * Real.pi * (2 * m : ℕ))))) atTop (𝓝 1) := by
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    h1.comp (tendsto_id.const_mul_atTop' two_pos)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h3 := (h2.const_mul (Real.sqrt Real.pi)).div (h1.pow 2) (pow_ne_zero 2 hpi.ne')
  rw [show Real.sqrt Real.pi * Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 by
    rw [sq]; exact div_self (mul_pos hpi hpi).ne'] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set s := Real.sqrt m with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hm0
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm0.le
  have hfac : ((2 * m).factorial : ℝ) = ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 := by
    have h4 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h4
    rw [← h4]; push_cast; ring
  have e1 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * s := by
    rw [show 2 * ((2 * m : ℕ) : ℝ) = 2 ^ 2 * m by push_cast; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have e2 : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * s ^ 2 := by rw [Real.sq_sqrt (by positivity), hs2]
  have e3 : Real.sqrt (2 * Real.pi * (2 * m : ℕ)) = 2 * (Real.sqrt Real.pi * s) := by
    rw [show 2 * Real.pi * ((2 * m : ℕ) : ℝ) = 2 ^ 2 * (Real.pi * m) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul Real.pi_pos.le]
  have hA : 0 < ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have e4 : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) = 2 ^ (2 * m) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [show ((2 * m : ℕ) : ℝ) / Real.exp 1 = 2 * (m / Real.exp 1) by push_cast; ring, mul_pow, ← pow_mul,
      mul_comm m 2]
  have hf0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  change Real.sqrt Real.pi * Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2 = _
  unfold Stirling.stirlingSeq
  rw [e1, e3, e4, hfac, div_pow (m.factorial : ℝ), mul_pow (Real.sqrt (2 * (m : ℝ))), e2]
  set A := ((m : ℝ) / Real.exp 1) ^ m
  have h2m : (0 : ℝ) < 2 ^ (2 * m) := by positivity
  field_simp
  ring

theorem theorem_4_3_channels_proof :
    let C := fun u => scalarCurrent (channelGen u) (channelFraction u) 0 1
    affineSpan ℝ (region channelGen C) = ⊤ ∧ IsGreatest (region channelGen C) 0 ∧
      (∀ N : ℕ, 2 ≤ N → Even N → ∃ J ∈ outerRegion channelGen C N,
        (N.choose (N / 2) : ℝ) / (4 * 2 ^ N) ≤ J) ∧
      Tendsto (fun m : ℕ => ((2 * m).choose m : ℝ) / (4 * 2 ^ (2 * m)) /
        (1 / (2 * Real.sqrt (2 * Real.pi * (2 * m : ℕ))))) atTop (𝓝 1) :=
  ⟨channel_span, channel_greatest, channel_lower, channel_asymptotic⟩

end NoPumping
