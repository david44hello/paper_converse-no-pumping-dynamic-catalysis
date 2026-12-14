/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Converse no-pumping theorem for finite words with free period

The direction space of the affine hull of actual periodic mean outputs
is precisely the Poisson residual span. Words of at most r+1 holds suffice.
Irreducibility is expressed by strict entrywise positivity of the exponential
at every positive time. The fixed-period refinement is separate.
-/

@[expose] public section
noncomputable section
namespace Pump
open MeasureTheory

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Word (U : Type) := List (U × Set.Ioi (0 : ℝ))
variable {n m : ℕ} {U : Type}

/-- Column probability vectors. -/
def Prob (x : Vec n) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def flow (A : Vec n →L[ℝ] Vec n) (t : ℝ) := NormedSpace.exp (t • A)

/-- The head of the list acts last, so a final hold is prepended. -/
def run (Q : U → Vec n →L[ℝ] Vec n) (w : Word U) (x : Vec n) : Vec n :=
  w.foldr (fun a y => flow (Q a.1) a.2 y) x

/-- Final state and integrated vector output, starting at x. -/
def recordWord (Q : U → Vec n →L[ℝ] Vec n) (C : U → Vec n →L[ℝ] Vec m)
    (w : Word U) (x : Vec n) : Vec n × Vec m :=
  w.foldr (fun a p => (flow (Q a.1) a.2 p.1,
    p.2 + ∫ t in (0 : ℝ)..(a.2 : ℝ), C a.1 (flow (Q a.1) t p.1))) (x, 0)

def duration (w : Word U) : ℝ := (w.map (fun a => (a.2 : ℝ))).sum

/-- Directions from c to the means of nonempty closed words in a given class. -/
def directions (Q : U → Vec n →L[ℝ] Vec n) (C : U → Vec n →L[ℝ] Vec m)
    (c : Vec m) (allowed : Word U → Prop) : Submodule ℝ (Vec m) :=
  Submodule.span ℝ {y | ∃ (w : Word U) (x : Vec n), w ≠ [] ∧ allowed w ∧ Prob x ∧
    run Q w x = x ∧ y = (duration w)⁻¹ • (recordWord Q C w x).2 - c}

/-- The least common generator-invariant subspace containing the reference state. -/
def reachable (Q : U → Vec n →L[ℝ] Vec n) (p : Vec n) : Submodule ℝ (Vec n) :=
  sInf {V : Submodule ℝ (Vec n) | p ∈ V ∧ ∀ u x, x ∈ V → Q u x ∈ V}

end Pump
end
end

noncomputable section
namespace Pump
open Filter MeasureTheory NormedSpace
open scoped Topology
variable {n m : ℕ} {U : Type}

private abbrev EndV (n : ℕ) := Vec n →L[ℝ] Vec n
private abbrev Out (n m : ℕ) := Vec n →L[ℝ] Vec m

private def mass : Vec n →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i

private lemma mass_apply (x : Vec n) : mass x = ∑ i, x i := by
  simp [mass, sum_apply]

private lemma flow_zero (A : EndV n) (x : Vec n) : flow A 0 x = x := by
  simp [flow]

private lemma flow_deriv (A : EndV n) (x : Vec n) (t : ℝ) :
    HasDerivAt (fun s => flow A s x) (A (flow A t x)) t := by
  simpa only [flow, mul_apply_eq_comp, map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)

private lemma flow_cont (A : EndV n) (x : Vec n) :
    Continuous (fun t => flow A t x) :=
  continuous_iff_continuousAt.mpr fun t => (flow_deriv A x t).continuousAt

private lemma mass_flow {A : EndV n} (h : ∀ y, ∑ i, A y i = 0) (x : Vec n) (t : ℝ) :
    mass (flow A t x) = mass x := by
  have hd (s : ℝ) : HasDerivAt (fun u => mass (flow A u x)) 0 s := by
    simpa only [zero_apply, zero_add, mass_apply, h] using
      (hasDerivAt_const s (mass (n := n))).clm_apply (flow_deriv A x s)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => hd s) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, flow_zero, eq_comm, sub_eq_zero] at he
  exact he

private lemma flow_fixed {A : EndV n} {p : Vec n} (h : A p = 0) (t : ℝ) :
    flow A t p = p := by
  have hd (s : ℝ) : HasDerivAt (fun u => flow A u p) 0 s := by
    simpa only [flow, mul_apply_eq_comp, h, map_zero, add_zero] using
      (hasDerivAt_exp_smul_const A s).clm_apply (hasDerivAt_const s p)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => hd s) intervalIntegrable_const
  rw [intervalIntegral.integral_zero, flow_zero, eq_comm, sub_eq_zero] at he
  exact he

private lemma flow_add (A : EndV n) (s t : ℝ) (x : Vec n) :
    flow A (s+t) x = flow A s (flow A t x) := by
  rw [flow, add_smul, exp_add_of_commute_of_mem_ball
    (((Commute.refl A).smul_left s).smul_right t)
    ((expSeries_radius_eq_top ℝ (EndV n)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (EndV n)).symm ▸ edist_lt_top _ _)]
  rfl

private lemma expand (P : EndV n) (x : Vec n) (i : Fin n) :
    P x i = ∑ j, x j * P (Pi.single j 1) i := by
  have hx : x = ∑ j, x j • (Pi.single j 1 : Vec n) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [hx]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

private def variation (x : Vec n) := ∑ i, |x i|

private lemma variation_pos {x : Vec n} (hx : x ≠ 0) : 0 < variation x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i,Finset.mem_univ i,abs_pos.mpr hi⟩

private lemma variation_bound {x y : Vec n} (hx : Prob x) (hy : Prob y) :
    variation (x-y) ≤ 2 := by
  refine (Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => |(x-y) i|) (g := fun i => x i + y i) ?_).trans ?_
  · intro i _
    simpa [abs_of_nonneg (hx.1 i), abs_of_nonneg (hy.1 i)] using abs_sub (x i) (y i)
  · rw [Finset.sum_add_distrib,hx.2,hy.2]
    norm_num

private def Mixing (P : EndV n) : Prop :=
  (∀ x, mass (P x) = mass x) ∧ ∀ i j, 0 < P (Pi.single j 1) i

private lemma pure_prob (i : Fin n) : Prob (Pi.single i 1 : Vec n) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp [Pi.single_apply]; split <;> norm_num
  · simp [Pi.single_apply]

private lemma Mixing.pos {P : EndV n} (h : Mixing P) {x : Vec n} (hx : Prob x) (i : Fin n) :
    0 < P x i := by
  have he : ∃ j, 0 < x j := by
    by_contra! hn
    have := Finset.sum_nonpos (s := Finset.univ) fun j _ => hn j
    linarith [hx.2]
  obtain ⟨j,hj⟩ := he
  rw [expand]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hx.1 k) (h.2 i k).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (h.2 i j)⟩

private lemma Mixing.prob {P : EndV n} (h : Mixing P) {x : Vec n} (hx : Prob x) :
    Prob (P x) := by
  refine ⟨fun i => (h.pos hx i).le, ?_⟩
  rw [← mass_apply, h.1, mass_apply, hx.2]

/-- Subtract the same positive amount from row zero of every column.
The remainder has column sums ρ < 1 and acts unchanged on zero-mass vectors. -/
private lemma contract [NeZero n] {P : EndV n} (h : Mixing P) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, mass x = 0 → variation (P x) ≤ ρ * variation x := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin n => P (Pi.single j 1) 0) Finset.univ_nonempty
  let a := P (Pi.single k 1) 0
  let R (i j : Fin n) := P (Pi.single j 1) i - if i = 0 then a else 0
  have hr (i j : Fin n) : 0 ≤ R i j := by
    unfold R
    split
    · subst i; exact sub_nonneg.mpr (hk j (Finset.mem_univ _))
    · simpa using (h.2 i j).le
  have hcol (j : Fin n) : ∑ i, R i j = 1 - a := by
    unfold R
    rw [Finset.sum_sub_distrib, ← mass_apply, h.1, mass_apply, (pure_prob j).2]
    simp
  refine ⟨1-a, (hcol k) ▸ Finset.sum_nonneg (fun i _ => hr i k),
    sub_lt_self _ (h.2 0 k), ?_⟩
  intro x hx
  rw [mass_apply] at hx
  have eq (i : Fin n) : P x i = ∑ j, x j * R i j := by
    unfold R
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
    exact expand _ _ _
  calc
    variation (P x) ≤ ∑ i, ∑ j, |x j| * R i j := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => by rw [abs_mul, abs_of_nonneg (hr i j)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hcol, ← Finset.sum_mul, variation]
      exact mul_comm _ _

private lemma Mixing.zero [NeZero n] {P : EndV n} (h : Mixing P)
    {x : Vec n} (hx : mass x = 0) (hp : P x = x) : x = 0 := by
  obtain ⟨ρ,_,hr,hc⟩ := contract h
  by_contra hne
  have he := hc x hx
  rw [hp] at he
  exact (mul_lt_of_lt_one_left (variation_pos hne) hr).not_ge he

private lemma Mixing.unique [NeZero n] {P : EndV n} (h : Mixing P)
    {x y : Vec n} (hx : Prob x) (hy : Prob y) (h₁ : P x = x) (h₂ : P y = y) :
    x = y := by
  apply sub_eq_zero.mp
  apply h.zero
  · rw [map_sub, mass_apply, mass_apply, hx.2, hy.2, sub_self]
  · rw [map_sub, h₁, h₂]

/-- Minimize displacement on the invariant part of the simplex. -/
private lemma Mixing.fixed [NeZero n] {P : EndV n} (h : Mixing P)
    (V : Submodule ℝ (Vec n)) {p : Vec n} (hp : Prob p) (hv : p ∈ V)
    (hi : ∀ x ∈ V, P x ∈ V) : ∃ x ∈ V, Prob x ∧ P x = x := by
  have hc : IsCompact {x : Vec n | Prob x} := by
    refine (isCompact_Icc (a := (0 : Vec n)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    · intro x hx
      exact ⟨hx.1,fun i => (Finset.single_le_sum (fun j _ => hx.1 j)
        (Finset.mem_univ i)).trans_eq hx.2⟩
  have hs := hc.inter_right V.closed_of_finiteDimensional
  have hd : Continuous (fun x => variation (P x - x)) := by
    unfold variation
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp (P.continuous.sub continuous_id)).abs)
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn ⟨p,hp,hv⟩ hd.continuousOn
  have hx' : Prob x := hx.1
  refine ⟨x,hx.2,hx',?_⟩
  by_contra ne
  obtain ⟨ρ,_,hr,hc⟩ := contract h
  have hdec := hc (P x - x) (by rw [map_sub,h.1,sub_self])
  rw [map_sub] at hdec
  exact (mul_lt_of_lt_one_left (variation_pos (sub_ne_zero.mpr ne)) hr).not_ge
    ((hm (a := P x) ⟨h.prob hx', hi x hx.2⟩).trans hdec)

private def period (Q : U → EndV n) (w : Word U) : EndV n :=
  w.foldr (fun a P => (flow (Q a.1) a.2).comp P) (ContinuousLinearMap.id ℝ _)

private lemma period_run (Q : U → EndV n) (w : Word U) (x : Vec n) : period Q w x = run Q w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change flow (Q a.1) a.2 (period Q w x) = _
    rw [ih]
    rfl

variable {Q : U → EndV n}
private def Regular (Q : U → EndV n) : Prop :=
  (∀ u x, ∑ i, Q u x i = 0) ∧
    ∀ u t, 0 < t → ∀ i j : Fin n, 0 < flow (Q u) t (Pi.single j 1) i

private lemma Regular.step (h : Regular Q) (u : U) {t : ℝ} (ht : 0 < t) :
    Mixing (flow (Q u) t) := ⟨fun x => mass_flow (h.1 u) x t, h.2 u t ht⟩

private lemma Regular.run_prob (h : Regular Q) (w : Word U) {x : Vec n} (hx : Prob x) :
    Prob (run Q w x) := by
  induction w with
  | nil => exact hx
  | cons a _ ih => exact (h.step a.1 a.2.2).prob ih

private lemma Regular.mix (h : Regular Q) {w : Word U} (hw : w ≠ []) :
    Mixing (period Q w) := by
  constructor
  · intro x
    induction w with
    | nil => rfl
    | cons a w ih =>
      change mass (flow (Q a.1) a.2 (period Q w x)) = _
      rw [(h.step _ a.2.2).1]
      by_cases he : w = []
      · subst w; rfl
      exact ih he
  · intro i j
    cases w with
    | nil => exact (hw rfl).elim
    | cons a w =>
      rw [period_run]
      exact (h.step a.1 a.2.2).pos (h.run_prob w (pure_prob j)) i

private lemma Regular.periodic [NeZero n] (h : Regular Q) (w : Word U) (hw : w ≠ []) :
    ∃! x, Prob x ∧ run Q w x = x := by
  have hm := h.mix hw
  obtain ⟨x,_,hx,he⟩ := hm.fixed ⊤ (pure_prob 0) (Submodule.mem_top) (fun _ _ => Submodule.mem_top)
  simp only [← period_run]
  exact ⟨x,⟨hx,he⟩,fun y hy => hm.unique hy.1 hx hy.2 he⟩

private lemma deriv_mem (V : Submodule ℝ (Vec n)) {f : ℝ → Vec n} {y : Vec n}
    (hd : HasDerivAt f y 0) (h : ∀ t > 0, f t - f 0 ∈ V) : y ∈ V := by
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  apply V.closed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [zero_add]
  exact V.smul_mem _ (h t ht')

private lemma stationary [NeZero n] (h : Regular Q) (u : U) :
    ∃ p, Prob p ∧ Q u p = 0 := by
  have h₁ := h.step u zero_lt_one
  obtain ⟨p,_,hp,hfix⟩ := h₁.fixed ⊤ (pure_prob 0) Submodule.mem_top (fun _ _ => Submodule.mem_top)
  refine ⟨p,hp,(Submodule.mem_bot ℝ).mp ?_⟩
  have hd := flow_deriv (Q u) p 0
  rw [flow_zero] at hd
  apply deriv_mem _ hd
  intro t ht
  rw [flow_zero, Submodule.mem_bot, sub_eq_zero]
  apply h₁.unique ((h.step u ht).prob hp) hp _ hfix
  rw [← flow_add, add_comm, flow_add, hfix]

private lemma poisson [NeZero n] (h : Regular Q) (u : U) (C : Out n m)
    {p : Vec n} (hp : Prob p) (hq : Q u p = 0) :
    ∃ H : Out n m, H p = 0 ∧ ∀ x, H (Q u x) = C x - (∑ i, x i) • C p := by
  let A := Q u + mass.smulRight p
  have hm : mass p = 1 := (mass_apply p).trans hp.2
  have ha (x : Vec n) : A x = Q u x + mass x • p := rfl
  have inj : Function.Injective A := by
    suffices ∀ x, A x = 0 → x = 0 from
      LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot' (f := A.toLinearMap)).mpr this)
    intro x hx
    have h0 := congrArg mass hx
    rw [ha, map_add, map_smul, hm, smul_eq_mul, mul_one, map_zero,
        mass_apply (Q u x), h.1, zero_add] at h0
    rw [ha, h0, zero_smul, add_zero] at hx
    exact (h.step u zero_lt_one).zero h0 (flow_fixed hx _)
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv
  have he (x : Vec n) : e.symm (A x) = x := e.symm_apply_apply x
  have hep : e.symm p = p := by simpa only [ha, hq, hm, one_smul, zero_add] using he p
  let H := (C - mass.smulRight (C p)).comp e.symm.toContinuousLinearMap
  have hA (x : Vec n) : H (A x) = C x - (∑ i, x i) • C p := by
    change C (e.symm (A x)) - mass (e.symm (A x)) • C p = _
    rw [he, mass_apply]
  have hHp : H p = 0 := by
    change C (e.symm p) - mass (e.symm p) • C p = _
    rw [hep, hm, one_smul, sub_self]
  refine ⟨H,hHp,fun x => ?_⟩
  simpa only [ha, map_add, map_smul, hHp, smul_zero, add_zero] using hA x

private lemma initial (Q : U → EndV n) (p : Vec n) : p ∈ reachable Q p :=
  Submodule.mem_sInf.mpr fun _ h => h.1

private lemma invariant {x p : Vec n} (hx : x ∈ reachable Q p) (u : U) :
    Q u x ∈ reachable Q p :=
  Submodule.mem_sInf.mpr fun V h => h.2 u x (Submodule.mem_sInf.mp hx V h)

private lemma in_flow {x p : Vec n} (hx : x ∈ reachable Q p) (u : U) (t : ℝ) :
    flow (Q u) t x ∈ reachable Q p := by
  have hp (k : ℕ) : ((t • Q u) ^ k) x ∈ reachable Q p := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      exact (reachable Q p).smul_mem _ (invariant ih u)
  let ev : EndV n →L[ℝ] Vec n := ContinuousLinearMap.apply ℝ _ x
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) (t • Q u)).map ev ev.continuous
  apply (reachable Q p).closed_of_finiteDimensional.mem_of_tendsto h
  refine Eventually.of_forall fun s => (reachable Q p).sum_mem fun k _ => ?_
  change (expSeries ℝ (EndV n) k (fun _ => t • Q u)) x ∈ _
  rw [expSeries_apply_eq, smul_apply]
  exact (reachable Q p).smul_mem _ (hp k)

private lemma in_run {x p : Vec n} (hx : x ∈ reachable Q p) (w : Word U) :
    run Q w x ∈ reachable Q p := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact in_flow ih a.1 a.2

private lemma in_periodic [NeZero n] (h : Regular Q) {w : Word U} (hw : w ≠ [])
    {p x : Vec n} (hp : Prob p) (hx : Prob x) (he : run Q w x = x) :
    x ∈ reachable Q p := by
  have hm := h.mix hw
  obtain ⟨y,hy,hy',hfix⟩ := hm.fixed (reachable Q p) hp (initial Q p)
    (fun z hz => by rw [period_run]; exact in_run hz w)
  rw [hm.unique hx hy' ((period_run _ _ _).trans he) hfix]
  exact hy

private def stage (Q : U → EndV n) (p : Vec n) (k : ℕ) :=
  Submodule.span ℝ {x | ∃ w : Word U, w.length ≤ k ∧ run Q w p = x}

private lemma stage_init (Q : U → EndV n) (p : Vec n) (k : ℕ) : p ∈ stage Q p k :=
  Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩

private lemma stage_le (Q : U → EndV n) (p : Vec n) (k : ℕ) : stage Q p k ≤ reachable Q p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,_,rfl⟩
  exact in_run (initial Q p) w

private lemma stage_step (Q : U → EndV n) (p : Vec n) (k : ℕ) :
    stage Q p k ≤ stage Q p (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact Submodule.subset_span ⟨w,hw.trans k.le_succ,rfl⟩

private lemma stage_flow (u : U) {p x : Vec n} {k : ℕ} (hx : x ∈ stage Q p k)
    {t : ℝ} (ht : 0 < t) : flow (Q u) t x ∈ stage Q p (k+1) := by
  suffices stage Q p k ≤ (stage Q p (k+1)).comap (flow (Q u) t).toLinearMap from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact Submodule.subset_span ⟨(u,⟨t,ht⟩) :: w, Nat.succ_le_succ hw, rfl⟩

/-- Once two consecutive spaces of prefixes coincide, right differentiation
makes the smaller one generator invariant. -/
private lemma short_span (Q : U → EndV n) {p : Vec n} (hp : Prob p) :
    ∃ k : ℕ, k < Module.finrank ℝ (reachable Q p) ∧ reachable Q p ≤ stage Q p k := by
  let r := Module.finrank ℝ (reachable Q p)
  have hex : ∃ k < r, stage Q p k = stage Q p (k + 1) := by
    by_contra! hn
    have hd (k : ℕ) (hk : k ≤ r) : k < Module.finrank ℝ (stage Q p k) := by
      induction k with
      | zero =>
        have hs : (⊥ : Submodule ℝ (Vec n)) < stage Q p 0 := by
          refine bot_lt_iff_ne_bot.mpr fun he => ?_
          have h0 := stage_init Q p 0
          rw [he, Submodule.mem_bot] at h0
          have := hp.2
          simp [h0] at this
        simpa using Submodule.finrank_lt_finrank_of_lt hs
      | succ k ih =>
        exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih (by omega))) <|
          Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (stage_step _ _ _) (hn k (by omega)))
    exact (hd r le_rfl).not_ge (Submodule.finrank_mono (stage_le Q p r))
  obtain ⟨k,hk,he⟩ := hex
  refine ⟨k,hk,sInf_le ⟨stage_init _ _ _,fun u x hx => ?_⟩⟩
  have hd := flow_deriv (Q u) x 0
  rw [flow_zero] at hd
  refine deriv_mem _ hd fun t ht => ?_
  rw [flow_zero, he]
  exact (stage Q p _).sub_mem (stage_flow u hx ht) (stage_step Q p k hx)

private lemma record_fst (Q : U → EndV n) (C : U → Out n m) (w : Word U) (x : Vec n) :
    (recordWord Q C w x).1 = run Q w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change flow (Q a.1) a.2 (recordWord Q C w x).1 = _
    rw [ih]
    rfl

private lemma record_step (Q : U → EndV n) (C : U → Out n m) (a : U × Set.Ioi (0 : ℝ))
    (w : Word U) (x : Vec n) :
    (recordWord Q C (a :: w) x).2 = (recordWord Q C w x).2 +
      ∫ t in (0 : ℝ)..(a.2 : ℝ), C a.1 (flow (Q a.1) t (run Q w x)) := by
  rw [← record_fst Q C w x]
  rfl

private lemma duration_pos {w : Word U} (hw : w ≠ []) : 0 < duration w := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    change 0 < (a.2 : ℝ) + duration w
    apply add_pos_of_pos_of_nonneg a.2.2
    by_cases he : w = []
    · subst w; exact le_rfl
    exact (ih he).le

private lemma record_cont (Q : U → EndV n) (C : U → Out n m) (w : Word U) :
    Continuous (fun x => (recordWord Q C w x).2) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    simp only [record_step]
    refine ih.add ?_
    let f (t : ℝ) := (C a.1).comp (flow (Q a.1) t)
    have hf : Continuous f := continuous_const.clm_comp
      (differentiable_exp_smul_const ℝ (Q a.1)).continuous
    let L := ∫ t in (0 : ℝ)..(a.2 : ℝ), f t
    have eq (x : Vec n) : (∫ t in (0 : ℝ)..(a.2 : ℝ),
        C a.1 (flow (Q a.1) t (run Q w x))) = L (period Q w x) := by
      rw [period_run]
      exact (ContinuousLinearMap.apply ℝ (Vec m) (run Q w x)).intervalIntegral_comp_comm
        (hf.intervalIntegrable _ _)
    simp_rw [eq]
    exact L.continuous.comp (period Q w).continuous

private def residual (Q : U → EndV n) (C : U → Out n m) (c : Vec m) (H : Out n m)
    (u : U) : Out n m := C u - mass.smulRight c - H.comp (Q u)

private lemma integral_residual (h : Regular Q) (C : U → Out n m) (c : Vec m) (H : Out n m)
    (u : U) {x : Vec n} (hx : Prob x) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, residual Q C c H u (flow (Q u) t x)) =
    (∫ t in (0 : ℝ)..b, C u (flow (Q u) t x)) - b • c -
      (H (flow (Q u) b x) - H x) := by
  have he (t : ℝ) : residual Q C c H u (flow (Q u) t x) =
      C u (flow (Q u) t x) - c - H (Q u (flow (Q u) t x)) := by
    simp only [residual, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, mass_flow (h.1 u), mass_apply, hx.2, one_smul]
  have hd (t : ℝ) : HasDerivAt (fun s => H (flow (Q u) s x)) (H (Q u (flow (Q u) t x))) t := by
    simpa only [zero_apply, zero_add] using
      (hasDerivAt_const t H).clm_apply (flow_deriv (Q u) x t)
  have hc : IntervalIntegrable (fun t => C u (flow (Q u) t x)) volume 0 b :=
    ((C u).continuous.comp (flow_cont (Q u) x)).intervalIntegrable 0 b (μ := volume)
  have hi : IntervalIntegrable (fun t => H (Q u (flow (Q u) t x))) volume 0 b :=
    (H.continuous.comp ((Q u).continuous.comp
    (flow_cont (Q u) x))).intervalIntegrable 0 b (μ := volume)
  simp_rw [he]
  have hc' : IntervalIntegrable (fun t => C u (flow (Q u) t x) - c) volume 0 b :=
    hc.sub intervalIntegrable_const
  rw [intervalIntegral.integral_sub hc' hi,
    intervalIntegral.integral_sub hc intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi, flow_zero]

private lemma telescope (h : Regular Q) (C : U → Out n m) (c : Vec m) (H : Out n m)
    (w : Word U) {x : Vec n} (hx : Prob x) :
    (recordWord Q (residual Q C c H) w x).2 =
      (recordWord Q C w x).2 - duration w • c - (H (run Q w x) - H x) := by
  induction w with
  | nil =>
    change (0 : Vec m) = 0 - (0 : ℝ) • c - (H x - H x)
    simp
  | cons a w ih =>
    rw [record_step, record_step Q C, ih, integral_residual h C c H _ (h.run_prob w hx)]
    rw [show duration (a :: w) = (a.2 : ℝ) + duration w from rfl,
      show run Q (a :: w) x = flow (Q a.1) a.2 (run Q w x) from rfl, add_smul]
    abel

private def spread (Q : U → EndV n) (R : U → Out n m) (p : Vec n) : Submodule ℝ (Vec m) :=
  Submodule.span ℝ {y | ∃ u x, x ∈ reachable Q p ∧ y = R u x}

private lemma spread_mem (Q : U → EndV n) (R : U → Out n m) {p x : Vec n}
    (hx : x ∈ reachable Q p) (w : Word U) :
    (recordWord Q R w x).2 ∈ spread Q R p := by
  induction w with
  | nil => exact Submodule.zero_mem _
  | cons a w ih =>
    rw [record_step]
    apply Submodule.add_mem _ ih
    let W := spread Q R p
    let f := fun t => R a.1 (flow (Q a.1) t (run Q w x))
    have hf : Continuous f := (R a.1).continuous.comp (flow_cont _ _)
    have hW (t : ℝ) : f t ∈ W :=
      Submodule.subset_span ⟨a.1, _, in_flow (in_run hx w) a.1 t, rfl⟩
    let g : ℝ → W := fun t => ⟨f t, hW t⟩
    have hg : Continuous g := hf.subtype_mk hW
    have : CompleteSpace W := W.closed_of_finiteDimensional.completeSpace_coe
    have he : (∫ t in (0 : ℝ)..(a.2 : ℝ), f t) = W.subtypeL (∫ t in (0 : ℝ)..(a.2 : ℝ), g t) :=
      W.subtypeL.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)
    change (∫ t in (0 : ℝ)..(a.2 : ℝ), f t) ∈ W
    rw [he]
    exact Subtype.property _

private lemma centered_total (h : Regular Q) (C : U → Out n m) (c : Vec m) (H : Out n m)
    {w : Word U} (hw : w ≠ []) {x : Vec n} (hx : Prob x) (he : run Q w x = x) :
    (recordWord Q (residual Q C c H) w x).2 =
    duration w • ((duration w)⁻¹ • (recordWord Q C w x).2 - c) := by
  rw [telescope h C c H w hx, he, sub_self, sub_zero, smul_sub,
    smul_inv_smul₀ (duration_pos hw).ne']

private lemma forward [NeZero n] (h : Regular Q) (C : U → Out n m)
    (c : Vec m) (H : Out n m) {p : Vec n} (hp : Prob p) :
    directions Q C c (fun _ => True) ≤ spread Q (residual Q C c H) p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,x,hw,_,hx,he,rfl⟩
  have hm := spread_mem Q (residual Q C c H) (in_periodic h hw hp hx he) w
  rw [centered_total h C c H hw hx he] at hm
  simpa only [inv_smul_smul₀ (duration_pos hw).ne'] using!
    (spread Q (residual Q C c H) p).smul_mem (duration w)⁻¹ hm

private lemma reset [NeZero n] (h : Regular Q) (u : U) {p : Vec n} (hp : Prob p)
    (hq : Q u p = 0) (x : ℕ → Vec n) (hx : ∀ k, Prob (x k)) :
    Tendsto (fun k : ℕ => flow (Q u) ((k : ℝ)+1) (x k)) atTop (𝓝 p) := by
  obtain ⟨ρ,hρ,hr,hc⟩ := contract (h.step u zero_lt_one)
  have bound (k : ℕ) (y : Vec n) (hy : Prob y) :
      variation (flow (Q u) ((k : ℝ)+1) y - p) ≤ ρ ^ k * 2 := by
    induction k with
    | zero =>
      rw [pow_zero,one_mul]
      exact variation_bound ((h.step u (by positivity)).prob hy) hp
    | succ k ih =>
      push_cast
      rw [add_comm ((k : ℝ)+1), flow_add, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hρ)
      have ht := hc (flow (Q u) ((k : ℝ)+1) y - p) (by
        rw [map_sub,mass_flow (h.1 u),mass_apply,mass_apply,hy.2,hp.2,sub_self])
      rw [map_sub, flow_fixed hq] at ht
      exact ht
  have ht : Tendsto (fun k => ρ ^ k * 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hr).mul_const (2 : ℝ)
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with k hk
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((Finset.single_le_sum (fun j _ => abs_nonneg
    ((flow (Q u) ((k : ℝ)+1) (x k) - p) j)) (Finset.mem_univ i)).trans
      (bound k _ (hx k))) hk

/-- Close a prefix with a long reference hold. The hold has zero residual,
and the periodic starting states tend to the reference probability. -/
private lemma prefix_total [NeZero n] (h : Regular Q) (C : U → Out n m)
    (c : Vec m) (H : Out n m) (u : U) {p : Vec n} (hp : Prob p) (hq : Q u p = 0)
    (hz : ∀ x, residual Q C c H u x = 0)
    (w : Word U) {r : ℕ} (hw : w.length ≤ r) :
    (recordWord Q (residual Q C c H) w p).2 ∈
      directions Q C c (fun v => v.length ≤ r + 1) := by
  let D := directions Q C c (fun v => v.length ≤ r + 1)
  let a (k : ℕ) : U × Set.Ioi (0 : ℝ) := (u,⟨(k : ℝ)+1, by change (0 : ℝ) < _; positivity⟩)
  choose x hx using fun k => (h.periodic (a k :: w) (List.cons_ne_nil _ _)).exists
  have ht : Tendsto x atTop (𝓝 p) := by
    have hlim := reset h u hp hq (fun k => run Q w (x k)) (fun k => h.run_prob w (hx k).1)
    exact hlim.congr' (Eventually.of_forall fun k => (hx k).2)
  apply D.closed_of_finiteDimensional.mem_of_tendsto
    ((record_cont Q (residual Q C c H) w).continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro k
  let v := a k :: w
  have hv : v ≠ [] := List.cons_ne_nil _ _
  have hd : (duration v)⁻¹ • (recordWord Q C v (x k)).2 - c ∈ D :=
    Submodule.subset_span ⟨v,x k,hv,Nat.succ_le_succ hw,(hx k).1,(hx k).2,rfl⟩
  have hi := D.smul_mem (duration v) hd
  rw [← centered_total h C c H hv (hx k).1 (hx k).2] at hi
  unfold v at hi
  rw [record_step] at hi
  simp only [a, hz, intervalIntegral.integral_zero, add_zero] at hi
  exact hi

/-- Differentiate a final positive hold at zero, inside the closed
direction space. The preceding prefix can be any short word. -/
private lemma extract (Q : U → EndV n) (R : U → Out n m) (p : Vec n)
    (D : Submodule ℝ (Vec m)) (r : ℕ)
    (ht : ∀ w : Word U, w.length ≤ r → (recordWord Q R w p).2 ∈ D)
    (u : U) (w : Word U) (hw : w.length < r) : R u (run Q w p) ∈ D := by
  let f := fun t => R u (flow (Q u) t (run Q w p))
  have hc : Continuous f := (R u).continuous.comp (flow_cont _ _)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [show f 0 = R u (run Q w p) by unfold f; rw [flow_zero]] at hd
  refine deriv_mem D hd ?_
  intro t hpos
  rw [intervalIntegral.integral_same,sub_zero]
  have ha := ht ((u,⟨t,hpos⟩) :: w) hw
  rw [record_step] at ha
  exact (D.add_mem_iff_right (ht w hw.le)).mp ha

private lemma backward [NeZero n] (h : Regular Q) (C : U → Out n m)
    (c : Vec m) (H : Out n m) (ref : U) {p : Vec n} (hp : Prob p) (hq : Q ref p = 0)
    (hz : ∀ x, residual Q C c H ref x = 0) :
    spread Q (residual Q C c H) p ≤
      directions Q C c (fun w => w.length ≤ Module.finrank ℝ (reachable Q p) + 1) := by
  let r := Module.finrank ℝ (reachable Q p)
  let D := directions Q C c (fun w => w.length ≤ r + 1)
  let R := residual Q C c H
  have ht : ∀ w : Word U, w.length ≤ r → (recordWord Q R w p).2 ∈ D :=
    fun w hw => prefix_total h C c H ref hp hq hz w hw
  obtain ⟨k,hk,hs⟩ := short_span Q hp
  have hi (u : U) : stage Q p k ≤ D.comap (R u).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact extract Q R p D r ht u w (hw.trans_lt hk)
  apply Submodule.span_le.mpr
  rintro _ ⟨u,x,hx,rfl⟩
  exact hi u (hs hx)

end Pump
end

@[expose] public section
noncomputable section
namespace Pump
open MeasureTheory
variable {n m : ℕ} {U : Type}

/-- For conservative generators with strictly positive transition kernels,
each nonempty word has a unique periodic probability state. There is a
stationary reference probability p and a normalized Poisson potential H.
Based at the static output c, both the unrestricted periodic means and
those using at most dim(V)+1 holds span exactly the residual directions. -/
theorem free_period_converse [NeZero n] (Q : U → Vec n →L[ℝ] Vec n)
    (C : U → Vec n →L[ℝ] Vec m) (ref : U)
    (hcons : ∀ u x, ∑ i, Q u x i = 0)
    (hpos : ∀ u t, 0 < t → ∀ i j : Fin n, 0 < flow (Q u) t (Pi.single j 1) i) :
    (∀ w : Word U, w ≠ [] → ∃! x, Prob x ∧ run Q w x = x) ∧
    ∃ (p : Vec n) (H : Vec n →L[ℝ] Vec m), Prob p ∧ Q ref p = 0 ∧ H p = 0 ∧
      let c := C ref p
      let V := reachable Q p
      let W := Submodule.span ℝ {y | ∃ u x, x ∈ V ∧
        y = C u x - (∑ i, x i) • c - H (Q u x)}
      (∀ x, H (Q ref x) = C ref x - (∑ i, x i) • c) ∧
      directions Q C c (fun _ => True) = W ∧
      directions Q C c (fun w => w.length ≤ Module.finrank ℝ V + 1) = W := by
  have h : Regular Q := ⟨hcons,hpos⟩
  obtain ⟨p,hp,hq⟩ := stationary h ref
  obtain ⟨H,hH,he⟩ := poisson h ref (C ref) hp hq
  let c := C ref p
  have hz (x : Vec n) : residual Q C c H ref x = 0 := by
    change C ref x - mass x • C ref p - H (Q ref x) = 0
    rw [mass_apply,he,sub_self]
  have hi := forward h C c H hp
  have lo := backward h C c H ref hp hq hz
  have inc : directions Q C c (fun w => w.length ≤ Module.finrank ℝ (reachable Q p) + 1) ≤
      directions Q C c (fun _ => True) := by
    apply Submodule.span_mono
    rintro _ ⟨w,x,hw,_,hx,hfix,rfl⟩
    exact ⟨w,x,hw,trivial,hx,hfix,rfl⟩
  simp only [spread, residual, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, mass_apply] at hi lo
  exact ⟨h.periodic,p,H,hp,hq,hH,he,le_antisymm hi (lo.trans inc),
    le_antisymm (inc.trans hi) lo⟩

end Pump
