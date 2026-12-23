-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Defs.Model
public import Mathlib

/-! # Flows of generators, words, contraction and periodic states -/

@[expose] public section

namespace NoPumping

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-! ## The norm `‖·‖₁` -/

lemma l1_nonneg (v : Vec n) : 0 ≤ l1 v := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1_add_le (v w : Vec n) : l1 (v + w) ≤ l1 v + l1 w := by
  unfold l1; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma l1_neg (v : Vec n) : l1 (-v) = l1 v := by simp [l1]

lemma l1_sub_le (v w : Vec n) : l1 (v - w) ≤ l1 v + l1 w := by
  rw [sub_eq_add_neg]; exact (l1_add_le _ _).trans (by rw [l1_neg])

lemma l1_smul (c : ℝ) (v : Vec n) : l1 (c • v) = |c| * l1 v := by
  simp [l1, abs_mul, Finset.mul_sum]

lemma l1_zero : l1 (0 : Vec n) = 0 := by simp [l1]

lemma eq_zero_of_l1 {v : Vec n} (h : l1 v = 0) : v = 0 := by
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (v i)).1 h i (Finset.mem_univ i)
  simpa using this

lemma abs_le_l1 (v : Vec n) (i : Fin n) : |v i| ≤ l1 v :=
  Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma continuous_l1 : Continuous (l1 : Vec n → ℝ) := by unfold l1; fun_prop

lemma IsProb.l1 {p : Vec n} (hp : IsProb p) : l1 p = 1 := by
  rw [← hp.2]; exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hp.1 i)

lemma IsProb.sub_sum {p q : Vec n} (hp : IsProb p) (hq : IsProb q) : ∑ i, (p - q) i = 0 := by
  simp [hp.2, hq.2]

lemma IsProb.l1_sub_le {p q : Vec n} (hp : IsProb p) (hq : IsProb q) : NoPumping.l1 (p - q) ≤ 2 := by
  have := NoPumping.l1_sub_le p q; rw [hp.l1, hq.l1] at this; linarith

lemma isProb_single (i : Fin n) : IsProb (Pi.single i 1 : Vec n) := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma isClosed_isProb : IsClosed {p : Vec n | IsProb p} := by
  have : {p : Vec n | IsProb p} = stdSimplex ℝ (Fin n) := by ext p; rfl
  rw [this]; exact isClosed_stdSimplex ℝ (Fin n)

lemma isCompact_isProb : IsCompact {p : Vec n | IsProb p} := by
  have : {p : Vec n | IsProb p} = stdSimplex ℝ (Fin n) := by ext p; rfl
  rw [this]; exact isCompact_stdSimplex ℝ (Fin n)

/-! ## Flows -/

/-- `M ↦ M p` as a continuous linear map. -/
noncomputable def applyL (p : Vec n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ p
      map_add' := fun M N => Matrix.add_mulVec M N p
      map_smul' := fun c M => Matrix.smul_mulVec c M p }

lemma applyL_apply (p : Vec n) (M : Matrix (Fin n) (Fin n) ℝ) : applyL p M = M *ᵥ p := rfl

lemma flow_zero (A : Matrix (Fin n) (Fin n) ℝ) (p : Vec n) : flow A 0 p = p := by simp [flow]

lemma flow_add (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (p : Vec n) :
    flow A (s + t) p = flow A s (flow A t p) := by
  unfold flow
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t),
    mulVec_mulVec]

lemma flow_add_vec (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (p q : Vec n) :
    flow A t (p + q) = flow A t p + flow A t q := mulVec_add _ _ _

lemma flow_sub (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (p q : Vec n) :
    flow A t (p - q) = flow A t p - flow A t q := mulVec_sub _ _ _

lemma flow_smul (A : Matrix (Fin n) (Fin n) ℝ) (t c : ℝ) (p : Vec n) :
    flow A t (c • p) = c • flow A t p := mulVec_smul _ _ _

lemma hasDerivAt_exp_smul (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t

lemma hasDerivAt_flow (A : Matrix (Fin n) (Fin n) ℝ) (p : Vec n) (t : ℝ) :
    HasDerivAt (fun s => flow A s p) (A *ᵥ flow A t p) t := by
  have h : HasDerivAt (fun s => flow A s p) ((applyL p) (A * NormedSpace.exp (t • A))) t :=
    (applyL p).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul A t)
  have h2 : (applyL p) (A * NormedSpace.exp (t • A)) = A *ᵥ flow A t p := by
    rw [applyL_apply, flow, mulVec_mulVec]
  convert h using 1
  exact h2.symm

lemma continuous_flow (A : Matrix (Fin n) (Fin n) ℝ) (p : Vec n) : Continuous fun s => flow A s p :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_flow A p t).continuousAt

lemma continuous_exp_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ => NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul A t).continuousAt

lemma continuous_flow_prod (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun z : ℝ × Vec n => flow A z.1 z.2 :=
  ((continuous_exp_smul A).comp continuous_fst).matrix_mulVec continuous_snd

/-- A solution of `g' = A g` is the flow. -/
lemma eq_flow_of_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → Vec n)
    (hg : ∀ t, HasDerivAt g (A *ᵥ g t) t) (t : ℝ) : g t = flow A t (g 0) := by
  have hL : LipschitzWith ‖(Matrix.mulVecLin A).toContinuousLinearMap‖₊ fun x : Vec n => A *ᵥ x :=
    (Matrix.mulVecLin A).toContinuousLinearMap.lipschitz
  have := ODE_solution_unique_univ (v := fun _ x => A *ᵥ x) (s := fun _ => univ) (t₀ := 0)
    (K := ‖(Matrix.mulVecLin A).toContinuousLinearMap‖₊) (f := g) (g := fun t => flow A t (g 0))
    (fun _ => hL.lipschitzOnWith) (fun t => ⟨hg t, mem_univ _⟩)
    (fun t => ⟨hasDerivAt_flow A _ t, mem_univ _⟩) (by simp [flow_zero])
  exact congrFun this t

/-! ## Stochastic matrices -/

/-- Column-stochastic matrices. -/
def IsStoch (M : Matrix (Fin n) (Fin n) ℝ) : Prop := (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1

lemma sum_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (v : Vec n) :
    ∑ i, (M *ᵥ v) i = ∑ j, (∑ i, M i j) * v j := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

lemma IsStoch.sum {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) (v : Vec n) :
    ∑ i, (M *ᵥ v) i = ∑ i, v i := by
  rw [sum_mulVec]; exact Finset.sum_congr rfl fun j _ => by rw [hM.2 j, one_mul]

lemma IsStoch.nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {v : Vec n} (hv : ∀ i, 0 ≤ v i)
    (i : Fin n) : 0 ≤ (M *ᵥ v) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (hv j)

lemma IsStoch.prob {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {p : Vec n} (hp : IsProb p) :
    IsProb (M *ᵥ p) := ⟨hM.nonneg hp.1, by rw [hM.sum, hp.2]⟩

lemma isStoch_one : IsStoch (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j => ?_, fun j => by simp [Matrix.one_apply]⟩
  rw [Matrix.one_apply]; split_ifs <;> norm_num

lemma IsStoch.mul {M N : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) (hN : IsStoch N) :
    IsStoch (M * N) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hM.1 i k) (hN.1 k j)
  have := hM.sum (fun k => N k j)
  simpa [Matrix.mul_apply, mulVec, dotProduct, hN.2 j] using this

lemma IsStoch.l1_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) (v : Vec n) :
    l1 (M *ᵥ v) ≤ l1 v := by
  have h := hM.sum fun i => |v i|
  unfold l1
  rw [← h]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hM.1 i j)]

/-- Entries of at least `ε` give the contraction factor `1 - n ε` on vectors of sum zero. -/
lemma IsStoch.contract {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {ε : ℝ}
    (hε : ∀ i j, ε ≤ M i j) {v : Vec n} (hv : ∑ i, v i = 0) :
    l1 (M *ᵥ v) ≤ (1 - n * ε) * l1 v := by
  have h1 : ∀ i, |(M *ᵥ v) i| ≤ ∑ j, (M i j - ε) * |v j| := by
    intro i
    have : (M *ᵥ v) i = ∑ j, (M i j - ε) * v j := by
      simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hv, mul_zero, sub_zero]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hε i j))]
  calc l1 (M *ᵥ v) ≤ ∑ i, ∑ j, (M i j - ε) * |v j| := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ j, (∑ i, (M i j - ε)) * |v j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = (1 - n * ε) * l1 v := by
        unfold l1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_sub_distrib, hM.2 j]; simp

/-- A contraction factor `θ` of a matrix on the vectors of sum zero. -/
def Contracts (M : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : Prop :=
  ∀ v : Vec n, ∑ i, v i = 0 → l1 (M *ᵥ v) ≤ θ * l1 v

lemma Contracts.pow {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : Contracts M θ) (k : ℕ) : Contracts (M ^ k) (θ ^ k) := by
  induction k with
  | zero => intro v _; simp
  | succ k ih =>
    intro v hv
    rw [pow_succ', ← mulVec_mulVec]
    have hk : ∑ i, (M ^ k *ᵥ v) i = 0 := by
      have : IsStoch (M ^ k) := by
        clear ih
        induction k with
        | zero => simpa using isStoch_one
        | succ k ih => rw [pow_succ]; exact ih.mul hM
      rw [this.sum, hv]
    calc _ ≤ θ * l1 (M ^ k *ᵥ v) := h _ hk
      _ ≤ θ * (θ ^ k * l1 v) := mul_le_mul_of_nonneg_left (ih v hv) hθ
      _ = θ ^ (k + 1) * l1 v := by ring

lemma IsStoch.pow {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsStoch M) (k : ℕ) : IsStoch (M ^ k) := by
  induction k with
  | zero => simpa using isStoch_one
  | succ k ih => rw [pow_succ]; exact ih.mul hM

lemma Contracts.unique {M : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : θ < 1) (h : Contracts M θ)
    {p q : Vec n} (hpq : ∑ i, (p - q) i = 0) (hp : M *ᵥ p = p) (hq : M *ᵥ q = q) : p = q := by
  have h1 := h (p - q) hpq
  rw [mulVec_sub, hp, hq] at h1
  have h2 : l1 (p - q) = 0 := by nlinarith [l1_nonneg (p - q)]
  exact sub_eq_zero.1 (eq_zero_of_l1 h2)

/-- A stochastic matrix that contracts has exactly one fixed probability vector. -/
lemma IsStoch.existsUnique {M : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n) (hM : IsStoch M) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (h : Contracts M θ) : ∃! p, IsProb p ∧ M *ᵥ p = p := by
  let Z : Submodule ℝ (Vec n) := LinearMap.ker (∑ i, LinearMap.proj i : Vec n →ₗ[ℝ] ℝ)
  have hZ : ∀ v : Vec n, v ∈ Z ↔ ∑ i, v i = 0 := fun v => by simp [Z, LinearMap.mem_ker]
  let T : Z →ₗ[ℝ] Z := (LinearMap.id - Matrix.mulVecLin M).restrict fun v hv => by
    rw [hZ] at hv ⊢
    simp [Finset.sum_sub_distrib, hM.sum, hv]
  have hT : ∀ v : Z, ((T v : Z) : Vec n) = v - M *ᵥ (v : Vec n) := fun v => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : (v : Vec n) - M *ᵥ (v : Vec n) = 0 := by rw [← hT, hv]; rfl
    have h1 : M *ᵥ (v : Vec n) = v := (sub_eq_zero.1 h0).symm
    have h2 : (v : Vec n) = 0 := h.unique hθ₁ (by simpa using (hZ _).1 v.2) h1 (mulVec_zero M)
    exact Subtype.ext h2
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.1 hinj
  let e : Vec n := Pi.single ⟨0, hn⟩ 1
  have he : IsProb e := isProb_single _
  obtain ⟨z, hz⟩ := hsurj ⟨M *ᵥ e - e, by rw [hZ]; exact (hM.prob he).sub_sum he⟩
  have hz' : (z : Vec n) - M *ᵥ (z : Vec n) = M *ᵥ e - e := by rw [← hT, hz]
  have hzs : ∑ i, (z : Vec n) i = 0 := (hZ _).1 z.2
  let p : Vec n := e + z
  have hfix : M *ᵥ p = p := by
    simp only [p, mulVec_add]
    rw [sub_eq_sub_iff_add_eq_add] at hz'
    rw [← hz']; exact add_comm _ _
  have hsum : ∑ i, p i = 1 := by simp only [p, Pi.add_apply, Finset.sum_add_distrib, hzs, he.2, add_zero]
  have hpow : ∀ k, M ^ k *ᵥ p = p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, hfix]
  have hlim : Tendsto (fun k => M ^ k *ᵥ e) atTop (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const (l1 (z : Vec n)))
    have h3 : (M ^ k *ᵥ e) i - p i = -((M ^ k *ᵥ (z : Vec n)) i) := by
      conv_lhs => rw [← hpow k]
      simp [p, mulVec_add]
    rw [Real.dist_eq, h3, abs_neg]
    exact (abs_le_l1 _ i).trans (h.pow hM hθ₀ k _ hzs)
  have hprob : IsProb p := isClosed_isProb.mem_of_tendsto hlim
    (Eventually.of_forall fun k => (hM.pow k).prob he)
  exact ⟨p, ⟨hprob, hfix⟩, fun q hq => h.unique hθ₁ (hq.1.sub_sum hprob) hq.2 hfix⟩

/-! ## The exponential of a generator -/

lemma IsGenerator.sum_mulVec {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (v : Vec n) :
    ∑ i, (A *ᵥ v) i = 0 := by
  rw [NoPumping.sum_mulVec]; exact Finset.sum_eq_zero fun j _ => by rw [hA.column_sum j, zero_mul]

lemma hasSum_exp_entry (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹ * (B ^ k) i j) (NormedSpace.exp B i j) :=
  Pi.hasSum.1 (Pi.hasSum.1 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B) i) j

lemma exp_shift (A : Matrix (Fin n) (Fin n) ℝ) (c t : ℝ) :
    NormedSpace.exp (t • A) =
      Real.exp (-(t * c)) • NormedSpace.exp (t • (A + c • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have h1 : t • A = (-(t * c)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      t • (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [smul_add, smul_smul, neg_smul]; abel
  have h2 : NormedSpace.exp ((-(t * c)) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp (-(t * c)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
    congr 1
    ext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  conv_lhs => rw [h1]
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), h2, smul_mul_assoc, one_mul]

lemma pow_entry_nonneg {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : Fin n) :
    0 ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hB l j)

/-- The shift that makes all entries of a generator nonnegative, with a positive diagonal. -/
lemma IsGenerator.exists_shift {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) :
    ∃ c : ℝ, ∀ i j, 0 ≤ (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  refine ⟨∑ i, |A i i|, fun i j => ?_⟩
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    have : |A i i| ≤ ∑ i, |A i i| :=
      Finset.single_le_sum (f := fun i => |A i i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (A i i)
    simp only [ite_true, smul_eq_mul, mul_one]; linarith
  · simp only [ite_eq_right h, smul_zero, add_zero]; exact hA.rate_nonneg j i (Ne.symm h)

lemma sum_flow {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, ∑ j, A j i = 0) (t : ℝ) (p : Vec n) :
    ∑ i, flow A t p i = ∑ i, p i := by
  have hd : ∀ t, HasDerivAt (fun s => ∑ i, flow A s p i) 0 t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_pi.1 (hasDerivAt_flow A p t) i
    have h0 : ∑ i, (A *ᵥ flow A t p) i = 0 := by
      rw [NoPumping.sum_mulVec]; exact Finset.sum_eq_zero fun j _ => by rw [hA j, zero_mul]
    rwa [h0] at h
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simpa [flow_zero] using this

lemma IsGenerator.isStoch {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {t : ℝ} (ht : 0 ≤ t) :
    IsStoch (NormedSpace.exp (t • A)) := by
  constructor
  · intro i j
    obtain ⟨c, hc⟩ := hA.exists_shift
    rw [exp_shift A c t, Matrix.smul_apply]
    refine mul_nonneg (Real.exp_pos _).le ((hasSum_exp_entry _ i j).nonneg fun k => ?_)
    exact mul_nonneg (by positivity) (pow_entry_nonneg (fun a b => mul_nonneg ht (hc a b)) k i j)
  · intro j
    have := sum_flow hA.column_sum t (Pi.single j 1)
    simpa [flow, Matrix.mulVec_single_one] using this

lemma IsGenerator.exp_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (hirr : IsIrreducible A)
    {t : ℝ} (ht : 0 < t) (i j : Fin n) : 0 < NormedSpace.exp (t • A) i j := by
  obtain ⟨c, hc⟩ := hA.exists_shift
  set B := A + c • (1 : Matrix (Fin n) (Fin n) ℝ) with hB
  have key : ∃ k, 0 < (B ^ k) i j := by
    have := hirr j i
    induction this with
    | refl => exact ⟨0, by simp⟩
    | tail _ hab ih =>
      rename_i a b _
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_pos' (fun l _ => mul_nonneg (hc b l) (pow_entry_nonneg hc k l j))
        ⟨a, Finset.mem_univ a, mul_pos ?_ hk⟩
      rw [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right (Ne.symm hab.1)]
      simpa using hab.2
  obtain ⟨k, hk⟩ := key
  rw [exp_shift A c t, Matrix.smul_apply]
  refine mul_pos (Real.exp_pos _) ?_
  have hs := hasSum_exp_entry (t • B) i j
  have hnn : ∀ l, 0 ≤ ((l.factorial : ℝ))⁻¹ * ((t • B) ^ l) i j := fun l =>
    mul_nonneg (by positivity) (pow_entry_nonneg (fun a b => mul_nonneg ht.le (hc a b)) l i j)
  refine lt_of_lt_of_le ?_ (le_hasSum hs k fun l _ => hnn l)
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  positivity

lemma IsGenerator.flow_prob {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) {t : ℝ} (ht : 0 ≤ t)
    {p : Vec n} (hp : IsProb p) : IsProb (flow A t p) := (hA.isStoch ht).prob hp

end NoPumping
