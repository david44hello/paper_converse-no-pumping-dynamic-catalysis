-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # The mean absolute value of a centered binomial variable -/

@[expose] public section

namespace NoPumping

/-- `(2 k - N) C(N, k)` telescopes. -/
lemma binomial_telescoping_step (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ((2 * (k : ℝ)) - (N : ℝ)) * (Nat.choose N k : ℝ) =
      (N : ℝ) * ((Nat.choose (N - 1) (k - 1) : ℝ) - (Nat.choose (N - 1) k : ℝ)) := by
  have h1 : (k : ℝ) * (Nat.choose N k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
    have hnat : k * Nat.choose N k = N * Nat.choose (N - 1) (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      have hN1 : N - 1 + 1 = N := by omega
      have hk1' : k - 1 + 1 = k := by omega
      rw [hN1, hk1'] at h
      linarith
    exact_mod_cast hnat
  have h2 : ((N : ℝ) - (k : ℝ)) * (Nat.choose N k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) k : ℝ) := by
    have hnat : (N - k) * Nat.choose N k = N * Nat.choose (N - 1) k := by
      cases N with
      | zero => omega
      | succ M =>
          simp only [Nat.add_sub_cancel]
          have h1' := Nat.add_one_mul_choose_eq M k
          have h2' := Nat.choose_succ_right_eq (M + 1) k
          linarith
    have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
    rw [← hsub]
    exact_mod_cast hnat
  linarith

/-- The sum of `(N - 2 k) C(N, k)` over the first `r + 1` terms. -/
lemma sum_binomial_lower_half (N : ℕ) :
    ∀ r : ℕ, r ≤ N →
      ∑ k ∈ Finset.range (r + 1), ((N : ℝ) - 2 * (k : ℝ)) * (Nat.choose N k : ℝ) =
        (N : ℝ) * (Nat.choose (N - 1) r : ℝ) := by
  intro r
  induction r with
  | zero =>
      intro _
      simp
  | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      have hstep := binomial_telescoping_step N (r + 1) (by omega) hr
      simp only [Nat.add_sub_cancel] at hstep
      linarith

/-- For `N = 2 m` the mean of `|2 k - N| / N` over the weights `C(N, k)` is `C(N, m) / 2 ^ N`. -/
lemma mean_abs_binomial (m : ℕ) (hm : 1 ≤ m) :
    ((1 : ℝ) / (4 * (2 : ℝ) ^ (2 * m))) * ∑ k ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) k : ℝ) * (|(2 * (k : ℝ) - ((2 * m : ℕ) : ℝ))| / ((2 * m : ℕ) : ℝ)) =
      (Nat.choose (2 * m) m : ℝ) / (4 * (2 : ℝ) ^ (2 * m)) := by
  set N : ℕ := 2 * m
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_abs :
      ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
        (N : ℝ) * (Nat.choose N m : ℝ) := by
    have hsplit :
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
        (∑ k ∈ Finset.range (m + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)|) +
        (∑ k ∈ Finset.Ico (m + 1) (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)|) := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ N + 1)]
    rw [hsplit]
    have hleft :
        ∑ k ∈ Finset.range (m + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
          (N : ℝ) * (Nat.choose (N - 1) m : ℝ) := by
      have hcongr :
          ∑ k ∈ Finset.range (m + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
            ∑ k ∈ Finset.range (m + 1), ((N : ℝ) - 2 * (k : ℝ)) * (Nat.choose N k : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hle : 2 * (k : ℝ) - (N : ℝ) ≤ 0 := by
          have : (2 * k : ℕ) ≤ N := by omega
          have h' : ((2 * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          push_cast at h'
          linarith
        rw [abs_of_nonpos hle]
        ring
      rw [hcongr]
      exact sum_binomial_lower_half N m (by omega)
    have hright :
        ∑ k ∈ Finset.Ico (m + 1) (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
          (N : ℝ) * (Nat.choose (N - 1) (m - 1) : ℝ) := by
      have hbij :
          ∑ k ∈ Finset.Ico (m + 1) (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)| =
            ∑ j ∈ Finset.range m, ((N : ℝ) - 2 * (j : ℝ)) * (Nat.choose N j : ℝ) := by
        refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          rcases Finset.mem_Ico.mp hk₁ with ⟨_, h1⟩
          rcases Finset.mem_Ico.mp hk₂ with ⟨_, h2⟩
          omega
        · intro j hj
          have hjm : j < m := Finset.mem_range.mp hj
          refine ⟨N - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          have hsym : Nat.choose N k = Nat.choose N (N - k) :=
            (Nat.choose_symm (by omega : k ≤ N)).symm
          have hge : 0 ≤ 2 * (k : ℝ) - (N : ℝ) := by
            have : N ≤ 2 * k := by omega
            have h' : (N : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at h'
            linarith
          have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hsym, abs_of_nonneg hge, hcast]
          ring
      rw [hbij]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      exact sum_binomial_lower_half N (m - 1) (by omega)
    rw [hleft, hright, ← mul_add]
    congr 1
    have hpascal : Nat.choose (N - 1) (m - 1) + Nat.choose (N - 1) m = Nat.choose N m := by
      have h := Nat.choose_succ_succ (N - 1) (m - 1)
      simp only [Nat.succ_eq_add_one] at h
      have hN1 : N - 1 + 1 = N := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [hN1, hm1] at h
      omega
    have hcast : (Nat.choose (N - 1) (m - 1) : ℝ) + (Nat.choose (N - 1) m : ℝ) =
        (Nat.choose N m : ℝ) := by exact_mod_cast hpascal
    linarith
  have hdiv :
      ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * (|2 * (k : ℝ) - (N : ℝ)| / (N : ℝ)) =
        (Nat.choose N m : ℝ) := by
    have h1 :
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * (|2 * (k : ℝ) - (N : ℝ)| / (N : ℝ)) =
        (∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * |2 * (k : ℝ) - (N : ℝ)|) / (N : ℝ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hsum_abs]
    field_simp [hN_ne]
  rw [hdiv]
  ring

end NoPumping
