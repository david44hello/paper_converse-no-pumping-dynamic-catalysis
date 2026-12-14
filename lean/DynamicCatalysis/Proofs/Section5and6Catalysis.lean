/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import DynamicCatalysis.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sections 5 & 6 Proofs: Dynamic Catalysis Bellman Cap, BEP Sharpness, Foley-Razdan & Work Frontier

Proves the sharp fast-switching AM-GM cap, all-waveform Bellman kernel/envelope inequalities,
BEP sharpness and unbounded `Θ(K)` / `Θ(√K)` separation limits, Foley-Razdan fast-equals-static
Jensen & Lyapunov cap, and thermodynamic entropy-production / work frontier / CO-oxidation cap.
-/

@[expose] public section

namespace DynamicCatalysis

noncomputable section

open Finset Filter

/-! ### Theorem 5.1(1): Sharp Fast-Switching AM-GM Cap -/

theorem fast_switching_amgm_cap_proof
    {b K x y v d e f g J : ℝ}
    (hb : 0 ≤ b) (hK : 0 < K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hsum : x + y + v = 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hd : K * e ≤ d) (hg : 0 ≤ g) (hJ_pos : 0 < J)
    (hJ1 : J = e * y - b * v) (hJ2 : J = f * x - g * y) (hJ3 : J = v - d * x) :
    J ≤ catFastCap b K := by
  have _ := hf0
  -- Derive e > 0 from J > 0
  have he_pos : 0 < e := by
    rcases eq_or_lt_of_le he0 with rfl | hpos
    · have : J ≤ 0 := by nlinarith
      linarith
    · exact hpos
  have he_ne : e ≠ 0 := ne_of_gt he_pos
  -- Coverage lower bounds in terms of J
  have hx_ge : J ≤ x := by nlinarith
  have hv_ge : (1 + K * e) * J ≤ v := by
    have hdx : K * e * J ≤ d * x := by
      calc K * e * J ≤ K * e * x := mul_le_mul_of_nonneg_left hx_ge (mul_nonneg (le_of_lt hK) he0)
        _ ≤ d * x := mul_le_mul_of_nonneg_right hd hx
    linarith
  have hy_ge : ((1 + b) / e + b * K) * J ≤ y := by
    have hmul : ((1 + b) + b * K * e) * J ≤ y * e := by nlinarith
    have hdiv : ((1 + b) + b * K * e) * J / e ≤ y := (div_le_iff₀ he_pos).mpr hmul
    have halg : ((1 + b) + b * K * e) * J / e = ((1 + b) / e + b * K) * J := by
      field_simp [he_ne]
    linarith
  -- AM-GM: K * e + (1 + b) / e ≥ 2 * √((1 + b) * K)
  have hamgm : 2 * Real.sqrt ((1 + b) * K) ≤ K * e + (1 + b) / e := by
    have h1 : 0 ≤ K * e := mul_nonneg (le_of_lt hK) he0
    have h2 : 0 ≤ (1 + b) / e := div_nonneg (by linarith) (le_of_lt he_pos)
    have hsq : 0 ≤ (Real.sqrt (K * e) - Real.sqrt ((1 + b) / e)) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt (K * e) * Real.sqrt ((1 + b) / e) = Real.sqrt ((1 + b) * K) := by
      rw [← Real.sqrt_mul h1]
      congr 1
      field_simp [he_ne]
    have hexp :
        (Real.sqrt (K * e) - Real.sqrt ((1 + b) / e)) ^ 2 =
          K * e + (1 + b) / e - 2 * Real.sqrt ((1 + b) * K) := by
      calc (Real.sqrt (K * e) - Real.sqrt ((1 + b) / e)) ^ 2
          = (Real.sqrt (K * e)) ^ 2 + (Real.sqrt ((1 + b) / e)) ^ 2 -
              2 * (Real.sqrt (K * e) * Real.sqrt ((1 + b) / e)) := by ring
        _ = K * e + (1 + b) / e - 2 * Real.sqrt ((1 + b) * K) := by
            rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hprod]
    linarith
  have hden_pos : 0 < 2 + b * K + 2 * Real.sqrt ((1 + b) * K) := by positivity
  have hcomb : (2 + b * K + 2 * Real.sqrt ((1 + b) * K)) * J ≤ 1 := by
    have hsum_le : (2 + b * K + (K * e + (1 + b) / e)) * J ≤ x + y + v := by linarith
    have hstep : (2 + b * K + 2 * Real.sqrt ((1 + b) * K)) * J ≤
        (2 + b * K + (K * e + (1 + b) / e)) * J :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hJ_pos)
    linarith
  unfold catFastCap
  rw [le_div_iff₀ hden_pos]
  linarith

/-! ### Theorem 5.1(2): All-Waveform Bellman Kernel & Envelope Inequalities -/

private lemma catL_pos_b_bounds {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    0 ≤ catL b t ∧ catL b t ≤ 1 - (1 + t) * Real.exp (-t) ∧ (1 + b) * catL b t ≤ catQ t := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have h1b_pos : 0 < 1 + b := by linarith
  have h1b_ne : 1 + b ≠ 0 := ne_of_gt h1b_pos
  let f : ℝ → ℝ := fun s =>
    (1 - Real.exp (-(1 + b) * s)) / (1 + b) - (Real.exp (-s) - Real.exp (-(1 + b) * s)) / b
  let g : ℝ → ℝ := fun s => 1 - (1 + s) * Real.exp (-s)
  have hf_eq : ∀ s, catL b s = f s := fun s => by simp [catL, hb_ne, f]
  have hderiv_f : ∀ s : ℝ, HasDerivAt f ((Real.exp (-s) - Real.exp (-(1 + b) * s)) / b) s := by
    intro s
    have h1 : HasDerivAt (fun x => Real.exp (-(1 + b) * x))
        (Real.exp (-(1 + b) * s) * (-(1 + b))) s := by
      have ha : HasDerivAt (fun x => -(1 + b) * x) (-(1 + b)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(1 + b))
      exact ha.exp
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-s) * (-1)) s := by
      simpa using (hasDerivAt_neg s).exp
    have hnum1 : HasDerivAt (fun x => (1 - Real.exp (-(1 + b) * x)) / (1 + b))
        ((0 - Real.exp (-(1 + b) * s) * (-(1 + b))) / (1 + b)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub h1).div_const (1 + b)
    have hnum2 : HasDerivAt (fun x => (Real.exp (-x) - Real.exp (-(1 + b) * x)) / b)
        ((Real.exp (-s) * (-1) - Real.exp (-(1 + b) * s) * (-(1 + b))) / b) s :=
      (h2.sub h1).div_const b
    convert hnum1.sub hnum2 using 1
    field_simp [hb_ne, h1b_ne]
    ring
  have hderiv_g : ∀ s : ℝ, HasDerivAt g (s * Real.exp (-s)) s := by
    intro s
    have h1 : HasDerivAt (fun x => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-s) * (-1)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h3 := (hasDerivAt_const s (1 : ℝ)).sub (h1.mul h2)
    convert h3 using 1
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g]
  -- 1. f(t) ≥ 0 via f'(s) ≥ 0 on [0, ∞)
  have hf_nonneg : 0 ≤ f t := by
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr
          fun s => (hderiv_f s).differentiableAt.continuousAt).continuousOn
      · exact fun s _ => (hderiv_f s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hderiv_f s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        apply div_nonneg _ (le_of_lt hb)
        have hle : -(1 + b) * s ≤ -s := by nlinarith
        linarith [Real.exp_le_exp.mpr hle]
    rw [← hf0]
    exact hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  -- 2. g(t) - f(t) ≥ 0 via g'(s) - f'(s) ≥ 0 on [0, ∞)
  have hf_le_g : f t ≤ g t := by
    have hmono : MonotoneOn (fun s => g s - f s) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr
          fun s => ((hderiv_g s).sub (hderiv_f s)).differentiableAt.continuousAt).continuousOn
      · exact fun s _ => ((hderiv_g s).sub (hderiv_f s)).differentiableAt.differentiableWithinAt
      · intro s hs
        change 0 ≤ deriv (g - f) s
        rw [((hderiv_g s).sub (hderiv_f s)).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        -- Need (exp(-s) - exp(-(1+b)s)) / b ≤ s * exp(-s)
        have hexp_bound : 1 - b * s ≤ Real.exp (-(b * s)) := by
          have h := Real.add_one_le_exp (-(b * s))
          linarith
        have hmul : Real.exp (-s) - Real.exp (-(1 + b) * s) ≤ b * s * Real.exp (-s) := by
          have hfact : Real.exp (-(1 + b) * s) = Real.exp (-s) * Real.exp (-(b * s)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hfact]
          have hpos := Real.exp_pos (-s)
          nlinarith
        have hdiv : (Real.exp (-s) - Real.exp (-(1 + b) * s)) / b ≤ s * Real.exp (-s) := by
          rw [div_le_iff₀ hb]
          linarith
        linarith
    have h0 : g 0 - f 0 = 0 := by rw [hg0, hf0, sub_self]
    have hge := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    dsimp only at hge
    linarith
  -- 3. (1 + b) * f(t) = catQ t - (exp(-t) - exp(-(1+b)t)) / b ≤ catQ t
  have h1bf_le : (1 + b) * f t ≤ catQ t := by
    have halg : (1 + b) * f t = catQ t - (Real.exp (-t) - Real.exp (-(1 + b) * t)) / b := by
      simp only [f, catQ]
      field_simp [hb_ne, h1b_ne]
      ring
    have hdiff_nn : 0 ≤ (Real.exp (-t) - Real.exp (-(1 + b) * t)) / b := by
      apply div_nonneg _ (le_of_lt hb)
      have hle : -(1 + b) * t ≤ -t := by nlinarith
      linarith [Real.exp_le_exp.mpr hle]
    linarith
  rw [hf_eq t]
  exact ⟨hf_nonneg, hf_le_g, h1bf_le⟩

private lemma catP_le_one {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) : catP b t ≤ 1 := by
  unfold catP catC
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_div, zero_mul, zero_add, catL, ↓reduceIte]
    have : 0 ≤ (1 + t) * Real.exp (-t) := mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    linarith
  · have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    have h1b_ne : 1 + b ≠ 0 := by linarith
    simp only [catL, hb_ne, ↓reduceIte]
    have halg :
        b / (1 + b) * (1 - Real.exp (-(1 + b) * t)) +
          ((1 - Real.exp (-(1 + b) * t)) / (1 + b) -
            (Real.exp (-t) - Real.exp (-(1 + b) * t)) / b) =
        1 - Real.exp (-(1 + b) * t) - (Real.exp (-t) - Real.exp (-(1 + b) * t)) / b := by
      field_simp [hb_ne, h1b_ne]
      ring
    rw [halg]
    have h1 : 0 < Real.exp (-(1 + b) * t) := Real.exp_pos _
    have h2 : 0 ≤ (Real.exp (-t) - Real.exp (-(1 + b) * t)) / b := by
      apply div_nonneg _ (le_of_lt hb_pos)
      have hle : -(1 + b) * t ≤ -t := by nlinarith
      linarith [Real.exp_le_exp.mpr hle]
    linarith

private lemma bellman_kernels (b t δ : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (_hδ : 0 ≤ δ) :
    0 ≤ catQ t ∧ catQ t ≤ 1 ∧ 0 ≤ catC b t ∧ 0 ≤ catL b t ∧
    catL b t ≤ min t 1 ∧ (1 + b) * catL b t ≤ catQ t ∧
    t * Real.exp (-t) ≤ catQ t - catL b t ∧
    catC b (δ + t) = catC b δ + Real.exp (-(1 + b) * δ) * catC b t := by
  have hQ0 : 0 ≤ catQ t := by
    unfold catQ
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hQ1 : catQ t ≤ 1 := by
    unfold catQ
    linarith [Real.exp_pos (-t)]
  have hQt : catQ t ≤ t := by
    unfold catQ
    have := Real.add_one_le_exp (-t)
    linarith
  have hC0 : 0 ≤ catC b t := by
    unfold catC
    apply mul_nonneg (div_nonneg hb (by linarith))
    have : Real.exp (-(1 + b) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hCadd : catC b (δ + t) = catC b δ + Real.exp (-(1 + b) * δ) * catC b t := by
    unfold catC
    have hexp : Real.exp (-(1 + b) * (δ + t)) =
        Real.exp (-(1 + b) * δ) * Real.exp (-(1 + b) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  have hL0_nn : 0 ≤ 1 - (1 + t) * Real.exp (-t) := by
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-t)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  have hL0_le1 : 1 - (1 + t) * Real.exp (-t) ≤ 1 := by
    have : 0 ≤ (1 + t) * Real.exp (-t) := mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    linarith
  have hL0_leQ : 1 - (1 + t) * Real.exp (-t) ≤ catQ t := by
    unfold catQ
    have : 0 ≤ t * Real.exp (-t) := mul_nonneg ht (le_of_lt (Real.exp_pos _))
    linarith
  have hL_all : 0 ≤ catL b t ∧ catL b t ≤ 1 - (1 + t) * Real.exp (-t) ∧
      (1 + b) * catL b t ≤ catQ t := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [catL, ↓reduceIte, add_zero, one_mul]
      exact ⟨hL0_nn, le_refl _, hL0_leQ⟩
    · exact catL_pos_b_bounds hb_pos ht
  have hL_min : catL b t ≤ min t 1 :=
    le_min (le_trans hL_all.2.1 (le_trans hL0_leQ hQt)) (le_trans hL_all.2.1 hL0_le1)
  have hQ_sub_L : t * Real.exp (-t) ≤ catQ t - catL b t := by
    have h1 : catQ t - (1 - (1 + t) * Real.exp (-t)) = t * Real.exp (-t) := by
      unfold catQ; ring
    linarith [hL_all.2.1]
  exact ⟨hQ0, hQ1, hC0, hL_all.1, hL_min, hL_all.2.2, hQ_sub_L, hCadd⟩

private lemma bellman_hprime (b rho y : ℝ) (_hb : 0 ≤ b) (hrho0 : 0 < rho) (_hrho1 : rho < 1)
    (_hy0 : 0 ≤ y) (_hy1 : y ≤ 1) :
    0 ≤ catHPrime b rho y ∧ catHPrime b rho y < 1 ∧
    catD b y * (1 - catHPrime b rho y) ≤ rho := by
  unfold catHPrime
  split_ifs with hD
  · exact ⟨le_refl _, by norm_num, by linarith⟩
  · have hDgt : rho < catD b y := lt_of_not_ge hD
    have hDpos : 0 < catD b y := lt_trans hrho0 hDgt
    have hdiv_lt : rho / catD b y < 1 := (div_lt_one hDpos).mpr hDgt
    have hdiv_pos : 0 < rho / catD b y := div_pos hrho0 hDpos
    have hmul : catD b y * (1 - (1 - rho / catD b y)) = rho := by
      field_simp [ne_of_gt hDpos]
      ring
    exact ⟨by linarith, by linarith, le_of_eq hmul⟩

private lemma bellman_partials (b t hz : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hhz0 : 0 ≤ hz) (hhz1 : hz ≤ 1) :
    let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
    let Y := hz * (1 - catP b t) + catC b t
    0 ≤ X ∧ Y - X = hz * Real.exp (-t) ∧ 0 ≤ Y - X ∧ Y - X ≤ 1 ∧
    Y ≤ 1 - catL b t ∧ Y ≤ 1 := by
  dsimp only
  rcases bellman_kernels b t 0 hb ht (le_refl 0) with ⟨_, _, hC0, hL0, _, _, hQL, _⟩
  have hP1 : catP b t ≤ 1 := catP_le_one hb ht
  have hX0 : 0 ≤ hz * (catQ t - catL b t) + (1 - hz) * catC b t := by
    have h1 : 0 ≤ catQ t - catL b t := le_trans (mul_nonneg ht (le_of_lt (Real.exp_pos _))) hQL
    nlinarith
  have hYX : hz * (1 - catP b t) + catC b t -
      (hz * (catQ t - catL b t) + (1 - hz) * catC b t) = hz * Real.exp (-t) := by
    unfold catP catQ
    ring
  have hYX0 : 0 ≤ hz * Real.exp (-t) := mul_nonneg hhz0 (le_of_lt (Real.exp_pos _))
  have hYX1 : hz * Real.exp (-t) ≤ 1 := by
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hY_le_L : hz * (1 - catP b t) + catC b t ≤ 1 - catL b t := by
    have halg : 1 - catL b t - (hz * (1 - catP b t) + catC b t) =
        (1 - hz) * (1 - catP b t) := by
      unfold catP; ring
    have hnn : 0 ≤ (1 - hz) * (1 - catP b t) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hY1 : hz * (1 - catP b t) + catC b t ≤ 1 := by linarith
  exact ⟨hX0, hYX, by linarith, by linarith, hY_le_L, hY1⟩

private lemma bellman_weak (b K rho t x y v hz : ℝ)
    (hb : 0 ≤ b) (hK : 0 < K) (hrho0 : 0 < rho) (hrho1 : rho < 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hsum : x + y + v = 1)
    (hhz0 : 0 ≤ hz) (hhz1 : hz ≤ 1)
    (hbranch : t = 0 ∨ (rho + max 1 b * (1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)) / K ≤
        (1 + t) * Real.exp (-t) ∧
      1 + (if b = 0 then 2 / rho else min (2 / rho) (1 / b)) ≤ K * x))
    (hDY : 0 < catD b y →
      catHPrime b rho y - (hz * (1 - catP b t) + catC b t) ≤ hz * catL b t) :
    let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
    let Y := hz * (1 - catP b t) + catC b t
    v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X ≤ rho + b * x := by
  dsimp only
  set X : ℝ := hz * (catQ t - catL b t) + (1 - hz) * catC b t
  set Y : ℝ := hz * (1 - catP b t) + catC b t
  set Cb : ℝ := 1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)
  set Lam : ℝ := rho + max 1 b * Cb / K
  rcases bellman_kernels b t 0 hb ht (le_refl 0) with ⟨_, _, hC0, hL0, hLmin, h1bL, hQL, _⟩
  rcases bellman_partials b t hz hb ht hhz0 hhz1 with ⟨hX0, _, hYX0, _, _, hY1⟩
  have hy1 : y ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hCb_ge1 : 1 ≤ Cb := by
    simp only [Cb]
    split_ifs with hb0
    · have : 0 ≤ 2 / rho := by positivity
      linarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : 0 ≤ 2 / rho := by positivity
      have h2 : 0 ≤ 1 / b := by positivity
      have : 0 ≤ min (2 / rho) (1 / b) := le_min h1 h2
      linarith
  have hLam_ge_rho : rho ≤ Lam := by
    have : 0 ≤ max 1 b * Cb / K := by
      have : 1 ≤ max 1 b := le_max_left 1 b
      positivity
    linarith
  have hWwk_decomp :
      v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X =
        (v - K * x) * X + catD b y * (1 - Y) + b * x * (1 - Y) := by
    simp only [catD]
    have hv_eq : v = 1 - x - y := by linarith
    rw [hv_eq]
    ring
  have hbx_term : b * x * (1 - Y) ≤ b * x := by
    have : 0 ≤ b * x * Y := mul_nonneg (mul_nonneg hb hx) hY0
    linarith
  rcases hbranch with ht0 | ⟨hLam_t, hCb_Kx⟩
  · have hQ0' : catQ t = 0 := by rw [ht0]; simp [catQ]
    have hC0' : catC b t = 0 := by rw [ht0]; simp [catC]
    have hL0' : catL b t = 0 := by rw [ht0]; simp [catL]
    have hX_zero : X = 0 := by simp [X, hQ0', hC0', hL0']
    have hDY_term : catD b y * (1 - Y) ≤ rho := by
      rcases le_or_gt (catD b y) 0 with hDle | hDpos
      · have : catD b y * (1 - Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hDle (by linarith)
        linarith
      · have hle : catHPrime b rho y - Y ≤ 0 := by
          have := hDY hDpos
          rw [hL0', mul_zero] at this
          exact this
        have hhp := (bellman_hprime b rho y hb hrho0 hrho1 hy hy1).2.2
        have : catD b y * (1 - Y) ≤ catD b y * (1 - catHPrime b rho y) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hDpos)
        linarith
    rw [hWwk_decomp, hX_zero, mul_zero, zero_add]
    linarith
  · have hLam_t' : Lam ≤ (1 + t) * Real.exp (-t) := hLam_t
    have hCb_Kx' : Cb ≤ K * x := hCb_Kx
    have hhzL_le : hz * catL b t ≤ (Cb - 1) * X := by
      have hX_ge : hz * (catQ t - catL b t) ≤ X := by
        have : 0 ≤ (1 - hz) * catC b t := mul_nonneg (by linarith) hC0
        have hXdef : X = hz * (catQ t - catL b t) + (1 - hz) * catC b t := rfl
        linarith
      have hratio_rho : catL b t ≤ (2 / rho) * (catQ t - catL b t) := by
        have hrho_t : rho ≤ (1 + t) * Real.exp (-t) := le_trans hLam_ge_rho hLam_t'
        have hmin_bound : rho * min t 1 ≤ 2 * (t * Real.exp (-t)) := by
          rcases le_total t 1 with ht1 | ht1
          · rw [min_eq_left ht1]
            have h1 : rho * t ≤ (1 + t) * Real.exp (-t) * t :=
              mul_le_mul_of_nonneg_right hrho_t ht
            have hte : 0 ≤ t * Real.exp (-t) := mul_nonneg ht (le_of_lt (Real.exp_pos (-t)))
            have h2 : (1 + t) * Real.exp (-t) * t ≤ 2 * (t * Real.exp (-t)) := by nlinarith
            linarith
          · rw [min_eq_right ht1, mul_one]
            have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos (-t))
            have h2 : (1 + t) * Real.exp (-t) ≤ 2 * (t * Real.exp (-t)) := by nlinarith
            linarith
        have hstep : catL b t ≤ (2 / rho) * (t * Real.exp (-t)) := by
          have h1 : rho * catL b t ≤ 2 * (t * Real.exp (-t)) :=
            le_trans (mul_le_mul_of_nonneg_left hLmin (le_of_lt hrho0)) hmin_bound
          have h2 : catL b t ≤ 2 * (t * Real.exp (-t)) / rho :=
            (le_div_iff₀ hrho0).mpr (by linarith)
          have halg : 2 * (t * Real.exp (-t)) / rho = (2 / rho) * (t * Real.exp (-t)) := by ring
          linarith
        exact le_trans hstep (mul_le_mul_of_nonneg_left hQL (by positivity))
      have hratio_Cb : catL b t ≤ (Cb - 1) * (catQ t - catL b t) := by
        have hCb_sub : Cb - 1 = if b = 0 then 2 / rho else min (2 / rho) (1 / b) := by
          simp only [Cb]; ring
        rw [hCb_sub]
        split_ifs with hb0
        · exact hratio_rho
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hratio_b : catL b t ≤ (1 / b) * (catQ t - catL b t) := by
            have h1 : b * catL b t ≤ catQ t - catL b t := by linarith
            have h2 : catL b t ≤ (catQ t - catL b t) / b := (le_div_iff₀ hb_pos).mpr (by linarith)
            have halg : (catQ t - catL b t) / b = (1 / b) * (catQ t - catL b t) := by ring
            linarith
          rcases min_cases (2 / rho) (1 / b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; exact hratio_rho
          · rw [hmin]; exact hratio_b
      have h1 : hz * catL b t ≤ (Cb - 1) * (hz * (catQ t - catL b t)) := by
        have := mul_le_mul_of_nonneg_left hratio_Cb hhz0
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hX_ge (by linarith))
    have hDY_term : catD b y * (1 - Y) ≤ rho + (Cb - 1) * X := by
      rcases le_or_gt (catD b y) 0 with hDle | hDpos
      · have h1 : catD b y * (1 - Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hDle (by linarith)
        have h2 : 0 ≤ (Cb - 1) * X := mul_nonneg (by linarith) hX0
        linarith
      · have hD1 : catD b y ≤ 1 := by simp only [catD]; nlinarith
        have hhp := (bellman_hprime b rho y hb hrho0 hrho1 hy hy1).2.2
        have hdiff : catHPrime b rho y - Y ≤ hz * catL b t := hDY hDpos
        have hsplit : catD b y * (1 - Y) =
            catD b y * (1 - catHPrime b rho y) + catD b y * (catHPrime b rho y - Y) := by ring
        have h2 : catD b y * (catHPrime b rho y - Y) ≤ hz * catL b t := by
          have hstep : catD b y * (catHPrime b rho y - Y) ≤ catD b y * (hz * catL b t) :=
            mul_le_mul_of_nonneg_left hdiff (le_of_lt hDpos)
          have hstep2 : catD b y * (hz * catL b t) ≤ 1 * (hz * catL b t) :=
            mul_le_mul_of_nonneg_right hD1 (mul_nonneg hhz0 hL0)
          linarith
        linarith
    have hX_kill : (v - K * x) * X + (Cb - 1) * X ≤ 0 := by
      have : (v - K * x) * X + (Cb - 1) * X = ((v - 1) + (Cb - K * x)) * X := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hX0
    rw [hWwk_decomp]
    linarith

private lemma bellman_comb {b K rho Lam x y v X Y d e f g : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX0 : 0 ≤ X) (hYX0 : 0 ≤ Y - X) (hYX1 : Y - X ≤ 1)
    (hrho_le : rho ≤ Lam) (hf1 : f ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hd : K * e ≤ d) (hg : 0 ≤ g)
    (hS : v * (X - b * (1 - Y)) + x * (Y - X) ≤ Lam)
    (hWwk : v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X ≤ rho + b * x) :
    e * y - b * v + X * (v - (d + f) * x + g * y) +
      Y * (b * v + f * x - (e + g) * y) ≤ Lam + (1 + b) * e * x := by
  let S : ℝ := v * (X - b * (1 - Y)) + x * (Y - X)
  let Wwk : ℝ := v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X
  have hcomb_id :
      e * y - b * v + X * (v - (d + f) * x + g * y) + Y * (b * v + f * x - (e + g) * y) =
        (1 - e) * S + e * Wwk + (f + e - 1) * x * (Y - X) - g * y * (Y - X) -
          (d - K * e) * x * X := by
    simp only [S, Wwk]; ring
  rw [hcomb_id]
  have h1 : (1 - e) * S ≤ (1 - e) * Lam := mul_le_mul_of_nonneg_left hS (by linarith)
  have h2 : e * Wwk ≤ e * (Lam + b * x) := mul_le_mul_of_nonneg_left (by linarith) he0
  have h3 : (f + e - 1) * x * (Y - X) ≤ e * x := by
    have ha : (f + e - 1) * x ≤ e * x := mul_le_mul_of_nonneg_right (by linarith) hx
    have hb1 : (f + e - 1) * x * (Y - X) ≤ e * x * (Y - X) := mul_le_mul_of_nonneg_right ha hYX0
    have hc : e * x * (Y - X) ≤ e * x * 1 := mul_le_mul_of_nonneg_left hYX1 (mul_nonneg he0 hx)
    linarith
  have h4 : 0 ≤ g * y * (Y - X) := mul_nonneg (mul_nonneg hg hy) hYX0
  have h5 : 0 ≤ (d - K * e) * x * X := mul_nonneg (mul_nonneg (by linarith) hx) hX0
  linarith

private lemma bellman_weak_and_comb (b K rho t x y v hz : ℝ)
    (hb : 0 ≤ b) (hK : 0 < K) (hrho0 : 0 < rho) (hrho1 : rho < 1) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hsum : x + y + v = 1)
    (hhz0 : 0 ≤ hz) (hhz1 : hz ≤ 1)
    (hbranch : t = 0 ∨ (rho + max 1 b * (1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)) / K ≤
        (1 + t) * Real.exp (-t) ∧
      1 + (if b = 0 then 2 / rho else min (2 / rho) (1 / b)) ≤ K * x))
    (hDY : 0 < catD b y →
      catHPrime b rho y - (hz * (1 - catP b t) + catC b t) ≤ hz * catL b t) :
    let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
    let Y := hz * (1 - catP b t) + catC b t
    let Cb := 1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)
    let Lam := rho + max 1 b * Cb / K
    let S := v * (X - b * (1 - Y)) + x * (Y - X)
    let Wwk := v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X
    Wwk ≤ rho + b * x ∧
    (∀ d e f g : ℝ,
      0 ≤ f → f ≤ 1 → 0 ≤ e → e ≤ 1 → K * e ≤ d → 0 ≤ g → S ≤ Lam →
      e * y - b * v + X * (v - (d + f) * x + g * y) +
        Y * (b * v + f * x - (e + g) * y) ≤ Lam + (1 + b) * e * x) := by
  have hWwk := bellman_weak b K rho t x y v hz hb hK hrho0 hrho1 ht hx hy hv hsum hhz0 hhz1 hbranch hDY
  rcases bellman_partials b t hz hb ht hhz0 hhz1 with ⟨hX0, _, hYX0, hYX1, _, _⟩
  have hCb_ge1 : (0 : ℝ) ≤ 1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b) := by
    split_ifs with hb0
    · positivity
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have : 0 ≤ min (2 / rho) (1 / b) := le_min (by positivity) (by positivity)
      linarith
  have hrho_le : rho ≤ rho + max 1 b * (1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)) / K := by
    have : 1 ≤ max 1 b := le_max_left 1 b
    have : 0 ≤ max 1 b * (1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)) / K := by positivity
    linarith
  refine ⟨hWwk, fun d e f g _ hf1 he0 he1 hd hg hS =>
    bellman_comb hx hy hX0 hYX0 hYX1 hrho_le hf1 he0 he1 hd hg hS hWwk⟩

theorem bellman_envelope_strong_weak_combination_proof :
    (∀ b t δ : ℝ, 0 ≤ b → 0 ≤ t → 0 ≤ δ →
      0 ≤ catQ t ∧ catQ t ≤ 1 ∧ 0 ≤ catC b t ∧ 0 ≤ catL b t ∧
      catL b t ≤ min t 1 ∧ (1 + b) * catL b t ≤ catQ t ∧
      t * Real.exp (-t) ≤ catQ t - catL b t ∧
      catC b (δ + t) = catC b δ + Real.exp (-(1 + b) * δ) * catC b t) ∧
    (∀ b rho y : ℝ, 0 ≤ b → 0 < rho → rho < 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ catHPrime b rho y ∧ catHPrime b rho y < 1 ∧
      catD b y * (1 - catHPrime b rho y) ≤ rho) ∧
    (∀ b t hz : ℝ, 0 ≤ b → 0 ≤ t → 0 ≤ hz → hz ≤ 1 →
      let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
      let Y := hz * (1 - catP b t) + catC b t
      0 ≤ X ∧ Y - X = hz * Real.exp (-t) ∧ 0 ≤ Y - X ∧ Y - X ≤ 1 ∧
      Y ≤ 1 - catL b t ∧ Y ≤ 1) ∧
    (∀ b K rho t x y v hz : ℝ,
      0 ≤ b → 0 < K → 0 < rho → rho < 1 → 0 ≤ t →
      0 ≤ x → 0 ≤ y → 0 ≤ v → x + y + v = 1 →
      0 ≤ hz → hz ≤ 1 →
      let X := hz * (catQ t - catL b t) + (1 - hz) * catC b t
      let Y := hz * (1 - catP b t) + catC b t
      let Cb := 1 + if b = 0 then 2 / rho else min (2 / rho) (1 / b)
      let Lam := rho + max 1 b * Cb / K
      (t = 0 ∨ (Lam ≤ (1 + t) * Real.exp (-t) ∧ Cb ≤ K * x)) →
      (0 < catD b y → catHPrime b rho y - Y ≤ hz * catL b t) →
      let S := v * (X - b * (1 - Y)) + x * (Y - X)
      let Wwk := v * (X - b * (1 - Y)) + y * (1 - Y) - K * x * X
      Wwk ≤ rho + b * x ∧
      (∀ d e f g : ℝ,
        0 ≤ f → f ≤ 1 → 0 ≤ e → e ≤ 1 → K * e ≤ d → 0 ≤ g → S ≤ Lam →
        e * y - b * v + X * (v - (d + f) * x + g * y) +
          Y * (b * v + f * x - (e + g) * y) ≤ Lam + (1 + b) * e * x)) :=
  ⟨bellman_kernels, bellman_hprime, bellman_partials, bellman_weak_and_comb⟩

/-! ### Theorem 5.2: BEP Sharpness and Unbounded Separation -/

private lemma tendsto_inv_add_one :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp h1

private lemma tendsto_inv_sqrt_add_one :
    Tendsto (fun k : ℕ => (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop] at h1 ⊢
    intro B
    rcases h1 (max 0 B ^ 2) with hB
    filter_upwards [hB] with k hk
    have hsq : Real.sqrt (max 0 B ^ 2) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt hk
    rw [Real.sqrt_sq (le_max_left 0 B)] at hsq
    exact le_trans (le_max_right 0 B) hsq
  exact tendsto_inv_atTop_zero.comp h2

theorem bep_sharpness_and_unbounded_separation_proof :
    (∀ K R q : ℝ, 0 < K → 0 < R → 0 < q →
      bepF R q * bepE q = bepD K q * bepG K R q) ∧
    (∀ b : ℝ, 0 ≤ b →
      let w : ℝ → ℝ := fun K => Real.sqrt ((1 + b) / K)
      let dbar : ℝ → ℝ := fun K => w K * bepD K 1 + (1 - w K) * bepD K K
      let ebar : ℝ → ℝ := fun K => w K * bepE 1 + (1 - w K) * bepE K
      let fbar : ℝ → ℝ := fun K => w K * bepF K 1 + (1 - w K) * bepF K K
      let gbar : ℝ → ℝ := fun K => w K * bepG K K 1 + (1 - w K) * bepG K K K
      Filter.Tendsto
        (fun k : ℕ =>
          catStatFlux 1 b (dbar ((k : ℝ) + 1)) (ebar ((k : ℝ) + 1))
            (fbar ((k : ℝ) + 1)) (gbar ((k : ℝ) + 1)) /
          catFastCap b ((k : ℝ) + 1))
        Filter.atTop (nhds 1)) ∧
    (∀ (b rho : ℝ) (J_dyn : ℕ → ℝ),
      0 ≤ b → 0 < rho →
      (∃ C0 : ℝ, ∀ k : ℕ, |J_dyn k - rho| ≤ C0 / ((k : ℝ) + 1)) →
      (0 < b →
        Filter.Tendsto
          (fun k : ℕ => J_dyn k / (catFastCap b ((k : ℝ) + 1) * ((k : ℝ) + 1)))
          Filter.atTop (nhds (b * rho))) ∧
      (b = 0 →
        Filter.Tendsto
          (fun k : ℕ => J_dyn k / (catFastCap 0 ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)))
          Filter.atTop (nhds (2 * rho)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: f * e = d * g
    intro K R q hK hR hq
    unfold bepF bepE bepD bepG
    field_simp [ne_of_gt hK, ne_of_gt hR, ne_of_gt hq]
  · -- Part 2: fast-switching sharpness ratio → 1
    intro b hb
    dsimp only
    let K : ℕ → ℝ := fun k => (k : ℝ) + 1
    let u : ℕ → ℝ := fun k => (K k)⁻¹
    let sq : ℕ → ℝ := fun k => (Real.sqrt (K k))⁻¹
    let c : ℝ := Real.sqrt (1 + b)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hc_sq : c ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
    have hu0 : Tendsto u atTop (nhds 0) := tendsto_inv_add_one
    have hsq0 : Tendsto sq atTop (nhds 0) := tendsto_inv_sqrt_add_one
    have hK_pos : ∀ k : ℕ, 0 < K k := fun k => by positivity
    have hK_ne : ∀ k : ℕ, K k ≠ 0 := fun k => ne_of_gt (hK_pos k)
    have hsq_pos : ∀ k : ℕ, 0 < Real.sqrt (K k) := fun k => Real.sqrt_pos.mpr (hK_pos k)
    have hsq_ne : ∀ k : ℕ, Real.sqrt (K k) ≠ 0 := fun k => ne_of_gt (hsq_pos k)
    -- Express w(K k) = c * sq k
    have hw_eq : ∀ k : ℕ, Real.sqrt ((1 + b) / K k) = c * sq k := fun k => by
      rw [Real.sqrt_div (by linarith), div_eq_mul_inv]
    let dbar : ℕ → ℝ := fun k => c * sq k * K k + (1 - c * sq k) * u k
    let ebar : ℕ → ℝ := fun k => c * sq k + (1 - c * sq k) * (u k) ^ 4
    let fbar : ℕ → ℝ := fun k => c * sq k * u k + (1 - c * sq k)
    let gbar : ℕ → ℝ := fun k => c * sq k * (u k) ^ 2 + (1 - c * sq k) * (u k) ^ 3
    let S : ℕ → ℝ := fun k =>
      c * sq k * (2 + b * K k + 2 * Real.sqrt ((1 + b) * K k))
    let Num : ℕ → ℝ := fun k =>
      (fbar k * ebar k - b * dbar k * gbar k) / (c * sq k)
    let Den : ℕ → ℝ := fun k =>
      (dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
        (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k)) / S k
    -- Show target equals Num k / Den k
    have hratio_eq : ∀ k : ℕ,
        catStatFlux 1 b
          (Real.sqrt ((1 + b) / K k) * bepD (K k) 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepD (K k) (K k))
          (Real.sqrt ((1 + b) / K k) * bepE 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepE (K k))
          (Real.sqrt ((1 + b) / K k) * bepF (K k) 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepF (K k) (K k))
          (Real.sqrt ((1 + b) / K k) * bepG (K k) (K k) 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepG (K k) (K k) (K k)) /
        catFastCap b (K k) = Num k / Den k := by
      intro k
      have hd_eq :
          Real.sqrt ((1 + b) / K k) * bepD (K k) 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepD (K k) (K k) = dbar k := by
        simp only [hw_eq, bepD, dbar, u]
        field_simp [hK_ne k]
      have he_eq :
          Real.sqrt ((1 + b) / K k) * bepE 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepE (K k) = ebar k := by
        simp only [hw_eq, bepE, ebar, u]
        field_simp [hK_ne k]
      have hf_eq :
          Real.sqrt ((1 + b) / K k) * bepF (K k) 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepF (K k) (K k) = fbar k := by
        simp only [hw_eq, bepF, fbar, u]
        field_simp [hK_ne k]
      have hg_eq :
          Real.sqrt ((1 + b) / K k) * bepG (K k) (K k) 1 +
            (1 - Real.sqrt ((1 + b) / K k)) * bepG (K k) (K k) (K k) = gbar k := by
        simp only [hw_eq, bepG, gbar, u]
        field_simp [hK_ne k]
      rw [hd_eq, he_eq, hf_eq, hg_eq]
      unfold catStatFlux catFastCap
      have hcsq_ne : c * sq k ≠ 0 := mul_ne_zero hc_ne (inv_ne_zero (hsq_ne k))
      have hcap_ne : 2 + b * K k + 2 * Real.sqrt ((1 + b) * K k) ≠ 0 := by positivity
      simp only [Num, Den, S, one_mul]
      set Dk : ℝ := dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
        (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k)
      by_cases hDk : Dk = 0
      · simp [hDk]
      · field_simp [hDk, hcsq_ne, hcap_ne]
        exact (mul_div_cancel_right₀ _ (inv_ne_zero (hsq_ne k))).symm
    -- Limit of Num k → 1
    have hNum : Tendsto Num atTop (nhds 1) := by
      have hNum_eq : ∀ k : ℕ,
          Num k = fbar k * (1 + (1 - c * sq k) * (u k) ^ 3 * (sq k / c)) -
            b * (K k * gbar k + (1 - c * sq k) / c * (u k * (Real.sqrt (K k) * gbar k))) := by
        intro k
        have hsq_inv_ne : sq k ≠ 0 := inv_ne_zero (hsq_ne k)
        have hcsq_ne : c * sq k ≠ 0 := mul_ne_zero hc_ne hsq_inv_ne
        have hsq_sq : (sq k) ^ 2 = u k := by
          simp only [sq, u, inv_pow, Real.sq_sqrt (le_of_lt (hK_pos k))]
        have h1_part : ebar k / (c * sq k) = 1 + (1 - c * sq k) * (u k) ^ 3 * (sq k / c) := by
          simp only [ebar]
          have hu4 : (u k) ^ 4 = (u k) ^ 3 * (sq k) ^ 2 := by rw [hsq_sq]; ring
          rw [hu4]
          field_simp [hcsq_ne, hc_ne, hsq_inv_ne]
        have h2_part : dbar k * gbar k / (c * sq k) =
            K k * gbar k + (1 - c * sq k) / c * (u k * (Real.sqrt (K k) * gbar k)) := by
          simp only [dbar]
          have hinv_sq : (sq k)⁻¹ = Real.sqrt (K k) := inv_inv (Real.sqrt (K k))
          calc (c * sq k * K k + (1 - c * sq k) * u k) * gbar k / (c * sq k)
              = (c * sq k) * (K k * gbar k) / (c * sq k) +
                (1 - c * sq k) / c * (u k * ((sq k)⁻¹ * gbar k)) := by
                field_simp [hcsq_ne, hc_ne, hsq_inv_ne]
            _ = K k * gbar k + (1 - c * sq k) / c * (u k * (Real.sqrt (K k) * gbar k)) := by
                rw [mul_div_cancel_left₀ _ hcsq_ne, hinv_sq]
        simp only [Num]
        rw [sub_div, mul_div_assoc, h1_part, mul_assoc b (dbar k) (gbar k), mul_div_assoc, h2_part]
      have h1m : Tendsto (fun k => 1 - c * sq k) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsq0.const_mul c)
      have hf_lim : Tendsto fbar atTop (nhds 1) := by
        have h := ((hsq0.const_mul c).mul hu0).add h1m
        simpa [fbar] using h
      have hKg_lim : Tendsto (fun k => K k * gbar k) atTop (nhds 0) := by
        have heq : ∀ k : ℕ, K k * gbar k = c * sq k * u k + (1 - c * sq k) * (u k) ^ 2 := fun k => by
          simp only [gbar, u]; field_simp [hK_ne k]
        simp_rw [heq]
        have h := ((hsq0.const_mul c).mul hu0).add (h1m.mul (hu0.pow 2))
        simpa using h
      have hsqg_lim : Tendsto (fun k => Real.sqrt (K k) * gbar k) atTop (nhds 0) := by
        have heq : ∀ k : ℕ, Real.sqrt (K k) * gbar k =
            c * (u k) ^ 2 + (1 - c * sq k) * ((u k) ^ 2 * sq k) := fun k => by
          have h1 : Real.sqrt (K k) * sq k = 1 := mul_inv_cancel₀ (hsq_ne k)
          have h2 : Real.sqrt (K k) * u k = sq k := by
            simp only [u, sq]
            rw [mul_inv_eq_iff_eq_mul₀ (hK_ne k)]
            symm
            rw [inv_mul_eq_iff_eq_mul₀ (hsq_ne k), Real.mul_self_sqrt (le_of_lt (hK_pos k))]
          simp only [gbar]
          calc Real.sqrt (K k) * (c * sq k * u k ^ 2 + (1 - c * sq k) * u k ^ 3)
              = c * (Real.sqrt (K k) * sq k) * u k ^ 2 +
                (1 - c * sq k) * (u k ^ 2 * (Real.sqrt (K k) * u k)) := by ring
            _ = c * u k ^ 2 + (1 - c * sq k) * (u k ^ 2 * sq k) := by rw [h1, h2, mul_one]
        simp_rw [heq]
        have h := ((hu0.pow 2).const_mul c).add (h1m.mul ((hu0.pow 2).mul hsq0))
        simpa using h
      have h1 : Tendsto (fun k => 1 + (1 - c * sq k) * (u k) ^ 3 * (sq k / c)) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((h1m.mul (hu0.pow 3)).mul (hsq0.div_const c))
        simpa using h
      have h2 : Tendsto
          (fun k => b * (K k * gbar k + (1 - c * sq k) / c * (u k * (Real.sqrt (K k) * gbar k))))
          atTop (nhds 0) := by
        have h := (hKg_lim.add ((h1m.div_const c).mul (hu0.mul hsqg_lim))).const_mul b
        simpa using h
      have hlim : Tendsto
          (fun k => fbar k * (1 + (1 - c * sq k) * (u k) ^ 3 * (sq k / c)) -
            b * (K k * gbar k + (1 - c * sq k) / c * (u k * (Real.sqrt (K k) * gbar k))))
          atTop (nhds 1) := by
        simpa using (hf_lim.mul h1).sub h2
      exact hlim.congr fun k => (hNum_eq k).symm
    -- Limit of Den k → 1 via D k - S k → 0 and S k ≥ 2
    have hDen : Tendsto Den atTop (nhds 1) := by
      have hS_eq : ∀ k : ℕ, S k = 2 * (c * sq k) + b * (c * sq k * K k) + 2 * (1 + b) := fun k => by
        simp only [S]
        have hrt : Real.sqrt ((1 + b) * K k) = c * Real.sqrt (K k) := Real.sqrt_mul (by linarith) _
        have hmul : sq k * Real.sqrt (K k) = 1 := inv_mul_cancel₀ (hsq_ne k)
        rw [hrt]
        calc c * sq k * (2 + b * K k + 2 * (c * Real.sqrt (K k)))
            = 2 * (c * sq k) + b * (c * sq k * K k) + 2 * (c ^ 2) * (sq k * Real.sqrt (K k)) := by
              ring
          _ = 2 * (c * sq k) + b * (c * sq k * K k) + 2 * (1 + b) := by
              rw [hc_sq, hmul, mul_one]
      have hS_ge2 : ∀ k : ℕ, 2 ≤ S k := fun k => by
        rw [hS_eq k]
        have h1 : 0 ≤ c * sq k := mul_nonneg (le_of_lt hc_pos) (inv_nonneg.mpr (le_of_lt (hsq_pos k)))
        have h2 : 0 ≤ b * (c * sq k * K k) := mul_nonneg hb (mul_nonneg h1 (le_of_lt (hK_pos k)))
        linarith
      have hdiff_lim : Tendsto
          (fun k => dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
            (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k) - S k)
          atTop (nhds 0) := by
        have hde_lim : Tendsto (fun k => dbar k * ebar k) atTop (nhds (1 + b)) := by
          have heq : ∀ k : ℕ, dbar k * ebar k =
              (1 + b) + c * (1 - c * sq k) * ((u k) ^ 3 * sq k) +
                (1 - c * sq k) * u k * ebar k := fun k => by
            have h1 : (c * sq k) ^ 2 * K k = 1 + b := by
              have hsq2 : (sq k) ^ 2 * K k = 1 := by
                simp only [sq, inv_pow, Real.sq_sqrt (le_of_lt (hK_pos k))]
                exact inv_mul_cancel₀ (hK_ne k)
              calc (c * sq k) ^ 2 * K k = c ^ 2 * ((sq k) ^ 2 * K k) := by ring
                _ = 1 + b := by rw [hc_sq, hsq2, mul_one]
            have h2 : K k * (u k) ^ 4 = (u k) ^ 3 := by simp only [u]; field_simp [hK_ne k]
            simp only [dbar, ebar]
            calc (c * sq k * K k + (1 - c * sq k) * u k) * (c * sq k + (1 - c * sq k) * u k ^ 4)
                = (c * sq k) ^ 2 * K k + c * (1 - c * sq k) * ((K k * u k ^ 4) * sq k) +
                  (1 - c * sq k) * u k * (c * sq k + (1 - c * sq k) * u k ^ 4) := by ring
              _ = (1 + b) + c * (1 - c * sq k) * (u k ^ 3 * sq k) +
                  (1 - c * sq k) * u k * (c * sq k + (1 - c * sq k) * u k ^ 4) := by rw [h1, h2]
          simp_rw [heq]
          have h1m : Tendsto (fun k => 1 - c * sq k) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsq0.const_mul c)
          have he_lim : Tendsto ebar atTop (nhds 0) := by
            have h := (hsq0.const_mul c).add (h1m.mul (hu0.pow 4))
            simpa [ebar] using h
          have h := ((tendsto_const_nhds (x := 1 + b)).add
            ((h1m.const_mul c).mul ((hu0.pow 3).mul hsq0))).add
            ((h1m.mul hu0).mul he_lim)
          simpa using h
        have h1m : Tendsto (fun k => 1 - c * sq k) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsq0.const_mul c)
        have hdg_lim : Tendsto (fun k => dbar k * gbar k) atTop (nhds 0) := by
          have heq : ∀ k : ℕ, dbar k * gbar k =
              c * sq k * (c * sq k * u k + (1 - c * sq k) * (u k) ^ 2) +
                (1 - c * sq k) * u k * gbar k := fun k => by
            simp only [dbar, gbar, u]; field_simp [hK_ne k]
          simp_rw [heq]
          have hg_lim : Tendsto gbar atTop (nhds 0) := by
            have h := ((hsq0.const_mul c).mul (hu0.pow 2)).add (h1m.mul (hu0.pow 3))
            simpa [gbar] using h
          have h := ((hsq0.const_mul c).mul
            (((hsq0.const_mul c).mul hu0).add (h1m.mul (hu0.pow 2)))).add
            ((h1m.mul hu0).mul hg_lim)
          simpa using h
        have he_lim : Tendsto ebar atTop (nhds 0) := by
          have h := (hsq0.const_mul c).add (h1m.mul (hu0.pow 4))
          simpa [ebar] using h
        have hf_lim : Tendsto fbar atTop (nhds 1) := by
          have h := ((hsq0.const_mul c).mul hu0).add h1m
          simpa [fbar] using h
        have hg_lim : Tendsto gbar atTop (nhds 0) := by
          have h := ((hsq0.const_mul c).mul (hu0.pow 2)).add (h1m.mul (hu0.pow 3))
          simpa [gbar] using h
        have hbd_diff : Tendsto (fun k => b * dbar k - b * (c * sq k * K k)) atTop (nhds 0) := by
          have heq : ∀ k : ℕ, b * dbar k - b * (c * sq k * K k) =
              b * ((1 - c * sq k) * u k) := fun k => by simp only [dbar]; ring
          simp_rw [heq]
          have h := (h1m.mul hu0).const_mul b
          simpa using h
        have hrew : ∀ k : ℕ,
            dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
              (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k) - S k =
            (dbar k * ebar k - (1 + b)) + dbar k * gbar k + fbar k * ebar k +
              gbar k + ebar k + (fbar k - 1) + (b * dbar k - b * (c * sq k * K k)) +
              b * (fbar k - 1) + b * gbar k - 2 * (c * sq k) := fun k => by
          rw [hS_eq k]; ring
        simp_rw [hrew]
        have h1 : Tendsto (fun k => dbar k * ebar k - (1 + b)) atTop (nhds 0) := by
          simpa using hde_lim.sub (tendsto_const_nhds (x := 1 + b))
        have h2 : Tendsto (fun k => fbar k - 1) atTop (nhds 0) := by
          simpa using hf_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
        have htot := ((((((((h1.add hdg_lim).add (hf_lim.mul he_lim)).add hg_lim).add he_lim).add
          h2).add hbd_diff).add (h2.const_mul b)).add (hg_lim.const_mul b)).sub
          ((hsq0.const_mul c).const_mul 2)
        simpa using htot
      -- Squeeze |Den k - 1| ≤ |D k - S k| / 2 → 0
      rw [Metric.tendsto_atTop] at hdiff_lim ⊢
      intro ε hε
      rcases hdiff_lim (2 * ε) (by linarith) with ⟨N0, hN0⟩
      refine ⟨N0, fun k hk => ?_⟩
      have hSk : 2 ≤ S k := hS_ge2 k
      have hSpos : 0 < S k := by linarith
      have hdist : |Den k - 1| =
          |dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
            (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k) - S k| / S k := by
        simp only [Den]
        rw [div_sub_one (ne_of_gt hSpos), abs_div, abs_of_pos hSpos]
      rw [Real.dist_eq, hdist]
      have hbd := hN0 k hk
      rw [Real.dist_eq, sub_zero] at hbd
      have hdiv : |dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
          (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k) - S k| / S k ≤
          |dbar k * ebar k + dbar k * gbar k + fbar k * ebar k +
          (gbar k + ebar k + fbar k) + b * (dbar k + fbar k + gbar k) - S k| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hSk
      linarith
    have hquot : Tendsto (fun k : ℕ => Num k / Den k) atTop (nhds 1) := by
      have h : Tendsto (fun k : ℕ => Num k / Den k) atTop (nhds (1 / 1)) :=
        hNum.div hDen one_ne_zero
      simpa only [div_one] using h
    exact hquot.congr fun k => (hratio_eq k).symm
  · -- Part 3: Θ(K) (b > 0) and Θ(√K) (b = 0) separation limits
    intro b rho J_dyn hb hrho ⟨C0, hJ⟩
    have hJ_lim : Tendsto J_dyn atTop (nhds rho) := by
      have h0 : Tendsto (fun k : ℕ => C0 * ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
        simpa using tendsto_inv_add_one.const_mul C0
      have hlo : Tendsto (fun k : ℕ => rho - C0 / ((k : ℝ) + 1)) atTop (nhds rho) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h0
      have hhi : Tendsto (fun k : ℕ => rho + C0 / ((k : ℝ) + 1)) atTop (nhds rho) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k => ?_) (fun k => ?_)
      · linarith [(abs_le.mp (hJ k)).1]
      · linarith [(abs_le.mp (hJ k)).2]
    refine ⟨?_, ?_⟩
    · intro hb_pos
      have hrew : ∀ k : ℕ,
          J_dyn k / (catFastCap b ((k : ℝ) + 1) * ((k : ℝ) + 1)) =
            J_dyn k * (2 * ((k : ℝ) + 1)⁻¹ + b +
              2 * Real.sqrt (1 + b) * (Real.sqrt ((k : ℝ) + 1))⁻¹) := by
        intro k
        have hKpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hKne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hKpos
        have hsqne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
        have hrt : Real.sqrt ((1 + b) * ((k : ℝ) + 1)) =
            Real.sqrt (1 + b) * Real.sqrt ((k : ℝ) + 1) := Real.sqrt_mul (by linarith) _
        unfold catFastCap
        rw [hrt]
        have hsq_eq : Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1) = (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
          rw [div_eq_mul_inv, mul_inv_eq_iff_eq_mul₀ hKne]
          symm
          rw [inv_mul_eq_iff_eq_mul₀ hsqne, Real.mul_self_sqrt (le_of_lt hKpos)]
        calc J_dyn k / (1 / (2 + b * ((k : ℝ) + 1) +
                2 * (Real.sqrt (1 + b) * Real.sqrt ((k : ℝ) + 1))) * ((k : ℝ) + 1))
            = J_dyn k * (2 / ((k : ℝ) + 1) + b +
                2 * Real.sqrt (1 + b) * (Real.sqrt ((k : ℝ) + 1) / ((k : ℝ) + 1))) := by
              field_simp [hKne]
          _ = J_dyn k * (2 * ((k : ℝ) + 1)⁻¹ + b +
                2 * Real.sqrt (1 + b) * (Real.sqrt ((k : ℝ) + 1))⁻¹) := by
              rw [hsq_eq, div_eq_mul_inv]
      simp_rw [hrew]
      have hfac : Tendsto
          (fun k : ℕ => 2 * ((k : ℝ) + 1)⁻¹ + b +
            2 * Real.sqrt (1 + b) * (Real.sqrt ((k : ℝ) + 1))⁻¹)
          atTop (nhds b) := by
        have h := ((tendsto_inv_add_one.const_mul 2).add (tendsto_const_nhds (x := b))).add
          (tendsto_inv_sqrt_add_one.const_mul (2 * Real.sqrt (1 + b)))
        simpa using h
      simpa [mul_comm] using hJ_lim.mul hfac
    · intro hb0
      subst hb0
      have hrew : ∀ k : ℕ,
          J_dyn k / (catFastCap 0 ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) =
            J_dyn k * (2 * (Real.sqrt ((k : ℝ) + 1))⁻¹ + 2) := by
        intro k
        have hKpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hsqne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
        unfold catFastCap
        simp only [zero_mul, add_zero, one_mul]
        field_simp [hsqne]
      simp_rw [hrew]
      have hfac : Tendsto (fun k : ℕ => 2 * (Real.sqrt ((k : ℝ) + 1))⁻¹ + 2) atTop (nhds 2) := by
        have h := (tendsto_inv_sqrt_add_one.const_mul 2).add (tendsto_const_nhds (x := (2 : ℝ)))
        simpa using h
      simpa [mul_comm] using hJ_lim.mul hfac

/-! ### Theorem 6.1: Foley-Razdan Fast-Equals-Static & One-Line Lyapunov Cap -/

private lemma convexOn_rpow_of_neg {r : ℝ} (hr : r < 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ r) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi (0 : ℝ))
  · exact fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    have h1 : (fun y : ℝ => deriv (fun t : ℝ => t ^ r) y) =ᶠ[nhds x]
        (fun y : ℝ => r * y ^ (r - 1)) := by
      filter_upwards [eventually_gt_nhds hx'] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
    have hd : HasDerivAt (fun y : ℝ => r * y ^ (r - 1)) (r * ((r - 1) * x ^ (r - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).const_mul r
    exact (hd.congr_of_eventuallyEq h1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    have h1 : (fun y : ℝ => deriv (fun t : ℝ => t ^ r) y) =ᶠ[nhds x]
        (fun y : ℝ => r * y ^ (r - 1)) := by
      filter_upwards [eventually_gt_nhds hx'] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
    have hd : HasDerivAt (fun y : ℝ => r * y ^ (r - 1)) (r * ((r - 1) * x ^ (r - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).const_mul r
    have h2 : deriv (deriv (fun t : ℝ => t ^ r)) x = r * ((r - 1) * x ^ (r - 1 - 1)) :=
      (hd.congr_of_eventuallyEq h1).deriv
    change 0 ≤ deriv (deriv (fun t : ℝ => t ^ r)) x
    rw [h2]
    have hpow : 0 ≤ x ^ (r - 1 - 1) := le_of_lt (Real.rpow_pos_of_pos hx' _)
    have hrr : 0 ≤ r * (r - 1) := by nlinarith
    nlinarith

private lemma concaveOn_rpow_of_unit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ r) := by
  apply concaveOn_of_deriv2_nonpos (convex_Ioi (0 : ℝ))
  · exact fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    have h1 : (fun y : ℝ => deriv (fun t : ℝ => t ^ r) y) =ᶠ[nhds x]
        (fun y : ℝ => r * y ^ (r - 1)) := by
      filter_upwards [eventually_gt_nhds hx'] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
    have hd : HasDerivAt (fun y : ℝ => r * y ^ (r - 1)) (r * ((r - 1) * x ^ (r - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).const_mul r
    exact (hd.congr_of_eventuallyEq h1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa [interior_Ioi] using hx
    have h1 : (fun y : ℝ => deriv (fun t : ℝ => t ^ r) y) =ᶠ[nhds x]
        (fun y : ℝ => r * y ^ (r - 1)) := by
      filter_upwards [eventually_gt_nhds hx'] with y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy))).deriv
    have hd : HasDerivAt (fun y : ℝ => r * y ^ (r - 1)) (r * ((r - 1) * x ^ (r - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).const_mul r
    have h2 : deriv (deriv (fun t : ℝ => t ^ r)) x = r * ((r - 1) * x ^ (r - 1 - 1)) :=
      (hd.congr_of_eventuallyEq h1).deriv
    change deriv (deriv (fun t : ℝ => t ^ r)) x ≤ 0
    rw [h2]
    have hpow : 0 ≤ x ^ (r - 1 - 1) := le_of_lt (Real.rpow_pos_of_pos hx' _)
    have hrr : r * (r - 1) ≤ 0 := by nlinarith
    nlinarith

theorem foley_fast_equals_static_and_lyapunov_cap_proof :
    (∀ {k : ℕ} (α D F0 G0 : ℝ) (w e : Fin k → ℝ),
      0 < α → α < 1 → 0 < D → 0 < F0 → 0 < G0 →
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, 0 < e i) →
      let z := ∑ i, w i * e i
      D * z ^ 2 ≤ ∑ i, w i * (D * (e i) ^ 2) ∧
      G0 * z ^ (α - 1) ≤ ∑ i, w i * (G0 * (e i) ^ (α - 1)) ∧
      ∑ i, w i * (F0 * (e i) ^ α) ≤ F0 * z ^ α) ∧
    (∀ a b d1 d2 e f1 f2 g1 g2 : ℝ,
      0 < a → 0 ≤ b → 0 < e →
      0 < d1 → d1 ≤ d2 → 0 < g1 → g1 ≤ g2 → 0 < f2 → f2 ≤ f1 →
      0 < catStatFlux a b d2 e f2 g2 →
      catStatFlux a b d2 e f2 g2 ≤ catStatFlux a b d1 e f1 g1) ∧
    (∀ a U x y v d f g : ℝ,
      0 < a → 0 < U → U ≤ a →
      0 ≤ x → 0 ≤ y → 0 ≤ v → x + y + v = 1 →
      0 ≤ d → 0 ≤ f → 0 ≤ g → foleyCapU a d f ≤ U →
      let p0 := U / a
      f * x - g * y + p0 * (a * v - (d + f) * x + g * y) =
        U + x * ((1 - p0) * f - p0 * (a + d)) - y * (U + (1 - p0) * g) ∧
      f * x - g * y + p0 * (a * v - (d + f) * x + g * y) ≤ U) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Jensen inequalities for power-law kinetics
    intro k α D F0 G0 w e hα0 hα1 hD hF0 hG0 hw0 hw1 he0
    dsimp only
    set z : ℝ := ∑ i, w i * e i
    have hz_sq : z ^ 2 ≤ ∑ i, w i * (e i) ^ 2 := by
      have hnn : 0 ≤ ∑ i, w i * (e i - z) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
      have hexp : ∑ i, w i * (e i - z) ^ 2 = (∑ i, w i * (e i) ^ 2) - z ^ 2 := by
        calc ∑ i, w i * (e i - z) ^ 2
            = ∑ i, (w i * (e i) ^ 2 - 2 * z * (w i * e i) + z ^ 2 * w i) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i, w i * (e i) ^ 2) - 2 * z * (∑ i, w i * e i) + z ^ 2 * (∑ i, w i) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = (∑ i, w i * (e i) ^ 2) - z ^ 2 := by rw [hw1]; ring
      linarith
    have hD_ineq : D * z ^ 2 ≤ ∑ i, w i * (D * (e i) ^ 2) := by
      have h1 : ∑ i, w i * (D * (e i) ^ 2) = D * ∑ i, w i * (e i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hz_sq (le_of_lt hD)
    have hG_ineq : G0 * z ^ (α - 1) ≤ ∑ i, w i * (G0 * (e i) ^ (α - 1)) := by
      have hj := (convexOn_rpow_of_neg (by linarith : α - 1 < 0)).map_sum_le
        (t := Finset.univ) (w := w) (p := e) (fun i _ => hw0 i) hw1 (fun i _ => he0 i)
      simp only [smul_eq_mul] at hj
      have h1 : ∑ i, w i * (G0 * (e i) ^ (α - 1)) = G0 * ∑ i, w i * (e i) ^ (α - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hj (le_of_lt hG0)
    have hF_ineq : ∑ i, w i * (F0 * (e i) ^ α) ≤ F0 * z ^ α := by
      have hj := (concaveOn_rpow_of_unit hα0 hα1).le_map_sum
        (t := Finset.univ) (w := w) (p := e) (fun i _ => hw0 i) hw1 (fun i _ => he0 i)
      simp only [smul_eq_mul] at hj
      have h1 : ∑ i, w i * (F0 * (e i) ^ α) = F0 * ∑ i, w i * (e i) ^ α := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hj (le_of_lt hF0)
    exact ⟨hD_ineq, hG_ineq, hF_ineq⟩
  · -- Part 2: monotonicity of catStatFlux in (d, g, f)
    intro a b d1 d2 e f1 f2 g1 g2 ha hb he hd1 hd12 hg1 hg12 hf2 hf21 hpos
    unfold catStatFlux at hpos ⊢
    set D2 : ℝ := d2 * e + d2 * g2 + f2 * e + a * (g2 + e + f2) + b * (d2 + f2 + g2)
    set D1 : ℝ := d1 * e + d1 * g1 + f1 * e + a * (g1 + e + f1) + b * (d1 + f1 + g1)
    set N2 : ℝ := a * f2 * e - b * d2 * g2
    set N1 : ℝ := a * f1 * e - b * d1 * g1
    have hd2 : 0 < d2 := lt_of_lt_of_le hd1 hd12
    have hg2 : 0 < g2 := lt_of_lt_of_le hg1 hg12
    have hf1 : 0 < f1 := lt_of_lt_of_le hf2 hf21
    have hD2_pos : 0 < D2 := by simp only [D2]; positivity
    have hD1_pos : 0 < D1 := by simp only [D1]; positivity
    have hN2_pos : 0 < N2 := by
      have h1 := (div_pos_iff_of_pos_right hD2_pos).mp hpos
      exact h1
    rw [div_le_div_iff₀ hD2_pos hD1_pos]
    -- Step 1: reduce (d2, g2) → (d1, g1) at fixed f2
    set D_mid : ℝ := d1 * e + d1 * g1 + f2 * e + a * (g1 + e + f2) + b * (d1 + f2 + g1)
    set N_mid : ℝ := a * f2 * e - b * d1 * g1
    have hD_mid_pos : 0 < D_mid := by simp only [D_mid]; positivity
    have hdg_le : d1 * g1 ≤ d2 * g2 := mul_le_mul hd12 hg12 (le_of_lt hg1) (le_of_lt hd2)
    have hN2_le_mid : N2 ≤ N_mid := by
      simp only [N2, N_mid]
      have : b * (d1 * g1) ≤ b * (d2 * g2) := mul_le_mul_of_nonneg_left hdg_le hb
      linarith
    have hDmid_le_D2 : D_mid ≤ D2 := by
      simp only [D_mid, D2]
      nlinarith
    have hstep1 : N2 * D_mid ≤ N_mid * D2 := by
      calc N2 * D_mid ≤ N2 * D2 := mul_le_mul_of_nonneg_left hDmid_le_D2 (le_of_lt hN2_pos)
        _ ≤ N_mid * D2 := mul_le_mul_of_nonneg_right hN2_le_mid (le_of_lt hD2_pos)
    -- Step 2: increase f2 → f1 at fixed (d1, g1)
    have hstep2 : N_mid * D1 ≤ N1 * D_mid := by
      have hdiff : N1 * D_mid - N_mid * D1 =
          (f1 - f2) * (a * e * (d1 * e + d1 * g1 + a * g1 + a * e + b * d1 + b * g1) +
            b * d1 * g1 * (e + a + b)) := by
        simp only [N1, N_mid, D1, D_mid]
        ring
      have hnn : 0 ≤ (f1 - f2) *
          (a * e * (d1 * e + d1 * g1 + a * g1 + a * e + b * d1 + b * g1) +
            b * d1 * g1 * (e + a + b)) := by positivity
      linarith
    -- Chain N2 / D2 ≤ N_mid / D_mid ≤ N1 / D1
    have hchain1 : N2 / D2 ≤ N_mid / D_mid := (div_le_div_iff₀ hD2_pos hD_mid_pos).mpr hstep1
    have hchain2 : N_mid / D_mid ≤ N1 / D1 := (div_le_div_iff₀ hD_mid_pos hD1_pos).mpr hstep2
    exact (div_le_div_iff₀ hD2_pos hD1_pos).mp (le_trans hchain1 hchain2)
  · -- Part 3: one-line Lyapunov cap
    intro a U x y v d f g ha hU hUa hx hy hv hsum hd hf hg hcap
    dsimp only
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hv_eq : v = 1 - x - y := by linarith
    have hid :
        f * x - g * y + U / a * (a * v - (d + f) * x + g * y) =
          U + x * ((1 - U / a) * f - U / a * (a + d)) - y * (U + (1 - U / a) * g) := by
      rw [hv_eq]
      field_simp [ha_ne]
      ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have h1p0 : 0 ≤ 1 - U / a := by
      have : U / a ≤ 1 := (div_le_one ha).mpr hUa
      linarith
    have hx_coef : (1 - U / a) * f - U / a * (a + d) ≤ 0 := by
      unfold foleyCapU at hcap
      have hden_pos : 0 < a + d + f := by linarith
      have hmul : a * f ≤ U * (a + d + f) := (div_le_iff₀ hden_pos).mp hcap
      have hmul2 : a * ((1 - U / a) * f - U / a * (a + d)) = a * f - U * (a + d + f) := by
        field_simp [ha_ne]
        ring
      nlinarith
    have hy_coef : 0 ≤ U + (1 - U / a) * g := by nlinarith
    nlinarith

/-! ### Section 6.2 & Appendix A: Entropy Production, Work Frontier & CO Static Cap -/

private lemma edge_ep_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ (u - v) * Real.log (u / v) := by
  rcases le_total u v with huv | hvu
  · have hdiv : u / v ≤ 1 := (div_le_one hv).mpr huv
    have hlog : Real.log (u / v) ≤ 0 := Real.log_nonpos (le_of_lt (div_pos hu hv)) hdiv
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog
  · have hdiv : 1 ≤ u / v := (one_le_div hv).mpr hvu
    have hlog : 0 ≤ Real.log (u / v) := Real.log_nonneg hdiv
    exact mul_nonneg (by linarith) hlog

theorem thermodynamic_work_second_law_frontier_and_co_static_cap_proof :
    (∀ b x y v d e f g : ℝ,
      0 < b → 0 < x → 0 < y → 0 < v →
      0 < d → 0 < e → 0 < f → 0 < g → f * e = d * g →
      let xp := v - (d + f) * x + g * y
      let yp := b * v + f * x - (e + g) * y
      let vp := -(xp + yp)
      let W_inst := -(Real.log d * xp + Real.log e * yp)
      let J_inst := e * y - b * v
      let S_dot := -(vp * Real.log v + xp * Real.log x + yp * Real.log y)
      let ep :=
        (v - d * x) * Real.log (v / (d * x)) +
        (f * x - g * y) * Real.log ((f * x) / (g * y)) +
        (e * y - b * v) * Real.log ((e * y) / (b * v))
      W_inst - J_inst * Real.log b + S_dot = ep ∧ 0 ≤ ep) ∧
    (∀ (K_JW : Set (ℝ × ℝ)) (w J W lam S_lam : ℝ),
      (J, W) ∈ K_JW → W ≤ w → 0 ≤ lam →
      (∀ p ∈ K_JW, p.1 - lam * p.2 ≤ S_lam) →
      J ≤ lam * w + S_lam) ∧
    (∀ y : ℝ, 0 < y → y < 1 → coStaticFlux y < (3 : ℝ) / 25) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: exact entropy-production identity and nonnegativity
    intro b x y v d e f g hb hx hy hv hd he hf hg hfedg
    dsimp only
    have hlog_fe : Real.log f + Real.log e = Real.log d + Real.log g := by
      rw [← Real.log_mul (ne_of_gt hf) (ne_of_gt he),
          ← Real.log_mul (ne_of_gt hd) (ne_of_gt hg), hfedg]
    have hlog1 : Real.log (v / (d * x)) = Real.log v - (Real.log d + Real.log x) := by
      rw [Real.log_div (ne_of_gt hv) (ne_of_gt (mul_pos hd hx)),
          Real.log_mul (ne_of_gt hd) (ne_of_gt hx)]
    have hlog2 : Real.log ((f * x) / (g * y)) =
        (Real.log f + Real.log x) - (Real.log g + Real.log y) := by
      rw [Real.log_div (ne_of_gt (mul_pos hf hx)) (ne_of_gt (mul_pos hg hy)),
          Real.log_mul (ne_of_gt hf) (ne_of_gt hx),
          Real.log_mul (ne_of_gt hg) (ne_of_gt hy)]
    have hlog3 : Real.log ((e * y) / (b * v)) =
        (Real.log e + Real.log y) - (Real.log b + Real.log v) := by
      rw [Real.log_div (ne_of_gt (mul_pos he hy)) (ne_of_gt (mul_pos hb hv)),
          Real.log_mul (ne_of_gt he) (ne_of_gt hy),
          Real.log_mul (ne_of_gt hb) (ne_of_gt hv)]
    refine ⟨?_, ?_⟩
    · rw [hlog1, hlog2, hlog3]
      linear_combination -(f * x - g * y) * hlog_fe
    · have h1 : 0 ≤ (v - d * x) * Real.log (v / (d * x)) :=
        edge_ep_nonneg hv (mul_pos hd hx)
      have h2 : 0 ≤ (f * x - g * y) * Real.log ((f * x) / (g * y)) :=
        edge_ep_nonneg (mul_pos hf hx) (mul_pos hg hy)
      have h3 : 0 ≤ (e * y - b * v) * Real.log ((e * y) / (b * v)) :=
        edge_ep_nonneg (mul_pos he hy) (mul_pos hb hv)
      linarith
  · -- Part 2: weak work-turnover frontier duality
    intro K_JW w J W lam S_lam hmem hWw hlam hsup
    have h1 : J - lam * W ≤ S_lam := hsup (J, W) hmem
    have h2 : lam * W ≤ lam * w := mul_le_mul_of_nonneg_left hWw hlam
    linarith
  · -- Part 3: bimolecular CO-oxidation static cap < 3/25 via global SOS
    intro y hy0 _
    unfold coStaticFlux
    set u : ℝ := y + (1 : ℝ) / 5
    have hu_def : u = y + (1 : ℝ) / 5 := rfl
    have hu_pos : 0 < u := by linarith
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hdiff :
        (3 : ℝ) / 25 - (y * (1 - y) / u - y ^ 2 / (2 * u ^ 3)) =
          (50 * u ^ 4 - 64 * u ^ 3 + 37 * u ^ 2 - 10 * u + 1) / (50 * u ^ 3) := by
      have hy_eq : y = u - (1 : ℝ) / 5 := by linarith
      rw [hy_eq]
      field_simp [hu_ne]
      ring
    have hsos :
        50 * u ^ 4 - 64 * u ^ 3 + 37 * u ^ 2 - 10 * u + 1 =
          50 * (u ^ 2 - (16 : ℝ) / 25 * u + (1 : ℝ) / 10) ^ 2 +
            (163 : ℝ) / 25 * (u - (45 : ℝ) / 163) ^ 2 + (1 : ℝ) / 326 := by
      ring
    have hnum_pos : 0 < 50 * u ^ 4 - 64 * u ^ 3 + 37 * u ^ 2 - 10 * u + 1 := by
      rw [hsos]
      positivity
    have hden_pos : 0 < 50 * u ^ 3 := by positivity
    have hpos : 0 < (3 : ℝ) / 25 - (y * (1 - y) / u - y ^ 2 / (2 * u ^ 3)) := by
      rw [hdiff]
      exact div_pos hnum_pos hden_pos
    linarith

end

end DynamicCatalysis
