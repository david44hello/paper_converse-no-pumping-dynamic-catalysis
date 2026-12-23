-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Section 6.2: the frontier of a compact convex set of pairs -/

@[expose] public section

namespace NoPumping

open Set

/-- The frontier of a compact convex set of pairs: separation from a quadrant. -/
lemma exists_frontier {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K) {w : ℝ}
    (hw : ∃ y ∈ K, y.2 ≤ w) : ∃ m, IsGreatest {J | ∃ W ≤ w, (J, W) ∈ K} m ∧
      IsGLB {v | ∃ lam s, 0 ≤ lam ∧ IsGreatest ((fun y => y.1 - lam * y.2) '' K) s ∧ v = lam * w + s} m := by
  have hset : {J | ∃ W ≤ w, (J, W) ∈ K} = Prod.fst '' (K ∩ {y | y.2 ≤ w}) := by
    ext J
    constructor
    · rintro ⟨W, hW, h⟩; exact ⟨(J, W), ⟨h, hW⟩, rfl⟩
    · rintro ⟨⟨J', W⟩, ⟨h, hW⟩, rfl⟩; exact ⟨W, hW, h⟩
  obtain ⟨y₀, hy₀, hy₀w⟩ := hw
  have hcomp : IsCompact (Prod.fst '' (K ∩ {y | y.2 ≤ w})) :=
    (hK.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst
  obtain ⟨m, hm⟩ := hcomp.exists_isGreatest ⟨_, y₀, ⟨hy₀, hy₀w⟩, rfl⟩
  rw [← hset] at hm
  refine ⟨m, hm, ?_, ?_⟩
  · rintro _ ⟨lam, s, hlam, hs, rfl⟩
    obtain ⟨W, hW, h⟩ := hm.1
    have h1 := hs.2 ⟨(m, W), h, rfl⟩
    simp only at h1
    nlinarith [mul_le_mul_of_nonneg_left hW hlam]
  · intro v hv
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hD : IsClosed {y : ℝ × ℝ | m + δ ≤ y.1 ∧ y.2 ≤ w} :=
      (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd continuous_const)
    have hDc : Convex ℝ {y : ℝ × ℝ | m + δ ≤ y.1 ∧ y.2 ≤ w} := by
      intro x hx y hy α β hα hβ hαβ
      simp only [mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
      have h1 : m + δ = α * (m + δ) + β * (m + δ) := by rw [← add_mul, hαβ, one_mul]
      have h2 : w = α * w + β * w := by rw [← add_mul, hαβ, one_mul]
      constructor
      · rw [h1]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.1 hα) (mul_le_mul_of_nonneg_left hy.1 hβ)
      · rw [h2]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hα) (mul_le_mul_of_nonneg_left hy.2 hβ)
    have hdisj : Disjoint K {y : ℝ × ℝ | m + δ ≤ y.1 ∧ y.2 ≤ w} := by
      rw [Set.disjoint_left]
      rintro ⟨J, W⟩ h ⟨h1, h2⟩
      have := hm.2 ⟨W, h2, h⟩
      simp only at h1; linarith
    obtain ⟨f, s₁, s₂, hf1, hs, hf2⟩ := geometric_hahn_banach_compact_closed hconv hK hDc hD hdisj
    have hexp : ∀ J W : ℝ, f (J, W) = f (1, 0) * J + f (0, 1) * W := by
      intro J W
      have : (J, W) = J • ((1 : ℝ), (0 : ℝ)) + W • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    set α := f (1, 0) with hα
    set β := f (0, 1) with hβ
    have hD1 : ∀ J W : ℝ, m + δ ≤ J → W ≤ w → s₂ < α * J + β * W := fun J W h1 h2 => by
      rw [← hexp]; exact hf2 (J, W) ⟨h1, h2⟩
    have hbase := hD1 (m + δ) w le_rfl le_rfl
    have hα0 : 0 ≤ α := by
      by_contra hcon
      push Not at hcon
      have h1 := hD1 (m + δ + (α * (m + δ) + β * w - s₂) / (-α)) w
        (by linarith [div_nonneg (sub_nonneg.2 hbase.le) (neg_nonneg.2 hcon.le)]) le_rfl
      have h2 : α * ((α * (m + δ) + β * w - s₂) / (-α)) = -(α * (m + δ) + β * w - s₂) := by
        rw [div_neg, mul_neg, mul_div_cancel₀ _ hcon.ne]
      nlinarith
    have hβ0 : β ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := hD1 (m + δ) (w - (α * (m + δ) + β * w - s₂) / β) le_rfl
        (by linarith [div_nonneg (sub_nonneg.2 hbase.le) hcon.le])
      have h2 : β * ((α * (m + δ) + β * w - s₂) / β) = α * (m + δ) + β * w - s₂ := by field_simp
      nlinarith
    have hK1 : ∀ y ∈ K, α * y.1 + β * y.2 < α * (m + δ) + β * w := fun y hy => by
      have h1 := hf1 y hy
      rw [show y = (y.1, y.2) from rfl, hexp] at h1; linarith
    have hα1 : 0 < α := by
      rcases eq_or_lt_of_le hα0 with h | h
      · exfalso
        have h1 := hK1 y₀ hy₀
        rw [← h] at h1
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hβ0 (sub_nonpos.2 hy₀w)]
      · exact h
    have hlam : 0 ≤ -β / α := div_nonneg (neg_nonneg.2 hβ0) hα0
    obtain ⟨s, hs'⟩ := (hK.image (f := fun y : ℝ × ℝ => y.1 - -β / α * y.2) (by fun_prop)).exists_isGreatest
      ⟨_, y₀, hy₀, rfl⟩
    have h1 := hv ⟨-β / α, s, hlam, hs', rfl⟩
    obtain ⟨y, hy, hys⟩ := hs'.1
    have h2 := hK1 y hy
    have h3 : -β / α * w + s ≤ m + δ := by
      rw [← hys, ← sub_nonneg]
      have h4 : m + δ - (-β / α * w + (y.1 - -β / α * y.2)) =
          (α * (m + δ) + β * w - (α * y.1 + β * y.2)) / α := by field_simp; ring
      rw [h4]; exact div_nonneg (by linarith) hα0
    linarith

end NoPumping
