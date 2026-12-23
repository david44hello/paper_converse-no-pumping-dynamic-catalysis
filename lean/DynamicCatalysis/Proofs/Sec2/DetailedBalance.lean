-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DynamicCatalysis.Proofs.Sec2.Converse

/-! # Theorem 2.2: networks with detailed balance -/

@[expose] public section

namespace NoPumping

open Matrix Set

variable {n : ℕ} {U : Type*}

/-! ## Divergence and currents -/

/-- The divergence `J ↦ (-∑ⱼ Jᵢⱼ)ᵢ` (`B` in the paper). -/
def divergence (n : ℕ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] Vec n where
  toFun J i := -∑ j, J i j
  map_add' J K := by ext i; simp [Finset.sum_add_distrib]; ring
  map_smul' c J := by ext i; simp [Finset.mul_sum]

lemma edgeCurrent_def (A : Matrix (Fin n) (Fin n) ℝ) (p : Vec n) (i j : Fin n) :
    edgeCurrent A p i j = p i * A j i - p j * A i j := rfl

lemma divergence_edgeCurrent {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (p : Vec n) :
    divergence n (edgeCurrent A p) = A *ᵥ p := by
  ext i
  change -∑ j, (p i * A j i - p j * A i j) = ∑ j, A i j * p j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA.column_sum i, mul_zero, zero_sub, neg_neg]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Skew-symmetric functions that vanish off the edges. -/
def skewOn (G : SimpleGraph (Fin n)) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {J | (∀ i j, J j i = -J i j) ∧ ∀ i j, ¬ G.Adj i j → J i j = 0}
  add_mem' {J K} hJ hK := by
    refine ⟨fun i j => ?_, fun i j h => ?_⟩
    · simp only [Pi.add_apply, hJ.1 i j, hK.1 i j]; ring
    · simp only [Pi.add_apply, hJ.2 i j h, hK.2 i j h, add_zero]
  zero_mem' := by simp
  smul_mem' c J hJ := by
    refine ⟨fun i j => ?_, fun i j h => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hJ.1 i j]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hJ.2 i j h, mul_zero]

lemma mem_circulations_iff {G : SimpleGraph (Fin n)} {J : Fin n → Fin n → ℝ} :
    J ∈ circulations G ↔ J ∈ skewOn G ∧ divergence n J = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    ext i; change -∑ j, J i j = 0; rw [h3 i, neg_zero]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h4 : -∑ j, J i j = 0 := congrFun h3 i
    linarith

lemma edgeCurrent_mem_skewOn {G : SimpleGraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ} {π : Vec n}
    (hA : IsReversibleOn G A π) (p : Vec n) : edgeCurrent A p ∈ skewOn G := by
  refine ⟨fun i j => ?_, fun i j h => ?_⟩
  · simp only [edgeCurrent_def]; ring
  · rw [edgeCurrent_def]
    by_cases hij : i = j
    · subst hij; ring
    · rw [hA.rate_zero i j hij h, hA.rate_zero j i (Ne.symm hij) fun h' => h h'.symm]; ring

lemma edgeCurrent_stationary {G : SimpleGraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ} {π : Vec n}
    (hA : IsReversibleOn G A π) : edgeCurrent A π = 0 := by
  ext i j
  rw [edgeCurrent_def, hA.balance i j]; simp

lemma IsReversibleOn.stationary {G : SimpleGraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ} {π : Vec n}
    (hA : IsReversibleOn G A π) : A *ᵥ π = 0 := by
  rw [← divergence_edgeCurrent hA.generator, edgeCurrent_stationary hA, map_zero]

lemma IsReversibleOn.irreducible {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {A : Matrix (Fin n) (Fin n) ℝ} {π : Vec n} (hA : IsReversibleOn G A π) : IsIrreducible A := by
  intro i j
  obtain ⟨w⟩ := hG.preconnected i j
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih => exact Relation.ReflTransGen.head ⟨h.ne, hA.rate_pos _ _ h⟩ ih

lemma IsReversibleOn.pos {G : SimpleGraph (Fin n)} (hG : G.Connected) {A : Matrix (Fin n) (Fin n) ℝ}
    {π : Vec n} (hA : IsReversibleOn G A π) (i : Fin n) : 0 < π i := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.2)
  obtain ⟨p, hp, hs, hpos⟩ := stationary_exists hn hA.generator (hA.irreducible hG)
  have h1 : p - π = 0 := eq_zero_of_kernel hA.generator (hA.irreducible hG)
    (by rw [mulVec_sub, hs, hA.stationary, sub_zero]) (hp.sub_sum hA.prob)
  rw [← sub_eq_zero.1 h1]; exact hpos i

/-! ## Equation (2.4) -/

/-- `Q₀ V` is the set of all vectors of sum zero in `V`. -/
lemma exists_preimage {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsGenerator A) (hirr : IsIrreducible A)
    {V : Submodule ℝ (Vec n)} (hV : ∀ v ∈ V, A *ᵥ v ∈ V) {π₀ : Vec n} (hπ : IsProb π₀) (hs : A *ᵥ π₀ = 0)
    (hπV : π₀ ∈ V) {z : Vec n} (hz : z ∈ V) (hz0 : ∑ i, z i = 0) : ∃ w ∈ V, A *ᵥ w = z := by
  let S : Vec n →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hS : ∀ v, S v = ∑ i, v i := fun v => by simp [S]
  let G : V →ₗ[ℝ] V := (Matrix.mulVecLin A + S.smulRight π₀).restrict fun v hv =>
    V.add_mem (hV v hv) (V.smul_mem _ hπV)
  have hG : ∀ v : V, ((G v : V) : Vec n) = A *ᵥ (v : Vec n) + (∑ i, (v : Vec n) i) • π₀ := fun v => by
    rw [← hS]; rfl
  have hinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : A *ᵥ (v : Vec n) + (∑ i, (v : Vec n) i) • π₀ = 0 := by rw [← hG, hv]; rfl
    have h1 : ∑ i, (v : Vec n) i = 0 := by
      have := congrArg (fun x : Vec n => ∑ i, x i) h0
      simpa [Finset.sum_add_distrib, hA.sum_mulVec, ← Finset.mul_sum, hπ.2] using this
    rw [h1, zero_smul, add_zero] at h0
    exact Subtype.ext (eq_zero_of_kernel hA hirr h0 h1)
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨z, hz⟩
  have h1 : A *ᵥ (w : Vec n) + (∑ i, (w : Vec n) i) • π₀ = z := by rw [← hG, hw]
  have h2 : ∑ i, (w : Vec n) i = 0 := by
    have := congrArg (fun x : Vec n => ∑ i, x i) h1
    simpa [Finset.sum_add_distrib, hA.sum_mulVec, ← Finset.mul_sum, hπ.2, hz0] using this
  rw [h2, zero_smul, add_zero] at h1
  exact ⟨w, w.2, h1⟩

theorem theorem_2_2_proof (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (Q : U → Matrix (Fin n) (Fin n) ℝ) (π : U → Vec n) (hQ : ∀ u, IsReversibleOn G (Q u) (π u)) (o : U)
    (H : Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ)) (hH : IsPoisson (Q o) (edgeCurrent (Q o)) (π o) H) :
    edgeCurrent (Q o) (π o) = 0 ∧
      residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) =
        circulations G ⊓ ⨆ u, (reachable Q (π o)).map (edgeCurrent (Q u)) := by
  have hc := edgeCurrent_stationary (hQ o)
  refine ⟨hc, ?_⟩
  set V := reachable Q (π o) with hV
  have hinv : ∀ u, ∀ v ∈ V, Q u *ᵥ v ∈ V := fun u v hv => reachable_invariant Q hv u
  have hHo : ∀ v, H (Q o *ᵥ v) = edgeCurrent (Q o) v := fun v => by rw [hH.1, hc, smul_zero, sub_zero]
  have hsup : ∀ u, ∀ v ∈ V, edgeCurrent (Q u) v ∈ ⨆ u, V.map (edgeCurrent (Q u)) := fun u v hv =>
    Submodule.mem_iSup_of_mem u (Submodule.mem_map_of_mem hv)
  have hres : ∀ u, ∀ v ∈ V, ∃ w ∈ V, H (Q u *ᵥ v) = edgeCurrent (Q o) w ∧ Q o *ᵥ w = Q u *ᵥ v := by
    intro u v hv
    obtain ⟨w, hw, hwz⟩ := exists_preimage (hQ o).generator ((hQ o).irreducible hG) (hinv o)
      (hQ o).prob (hQ o).stationary (mem_reachable_self Q (π o)) (hinv u v hv)
      ((hQ u).generator.sum_mulVec v)
    exact ⟨w, hw, by rw [← hwz, hHo], hwz⟩
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨u, v, hv, rfl⟩
    obtain ⟨w, hw, h1, h2⟩ := hres u v hv
    rw [smul_zero, sub_zero, h1]
    refine ⟨?_, Submodule.sub_mem _ (hsup u v hv) (hsup o w hw)⟩
    rw [SetLike.mem_coe, mem_circulations_iff]
    refine ⟨Submodule.sub_mem _ (edgeCurrent_mem_skewOn (hQ u) v) (edgeCurrent_mem_skewOn (hQ o) w), ?_⟩
    rw [map_sub, divergence_edgeCurrent (hQ u).generator, divergence_edgeCurrent (hQ o).generator, h2,
      sub_self]
  · rintro z ⟨hz1, hz2⟩
    -- `z - H (div z)` lies in the residual span for every `z` in the sum of the spaces
    have key : (⨆ u, V.map (edgeCurrent (Q u))) ≤ (residualSpan Q (fun u => edgeCurrent (Q u)) 0 H V).comap
        (LinearMap.id - H ∘ₗ divergence n) := by
      refine iSup_le fun u => ?_
      rintro _ ⟨v, hv, rfl⟩
      refine Submodule.subset_span ⟨u, v, hv, ?_⟩
      simp [divergence_edgeCurrent (hQ u).generator]
    have h1 := key hz2
    have h2 := (mem_circulations_iff.1 hz1).2
    simpa [h2] using h1

/-! ## The graph criterion -/

section Cycles

variable {G : SimpleGraph (Fin n)}

lemma notMem_support_map {V' : Type*} {G' : SimpleGraph V'} (f : G' →g G) {x y : V'} (q : G'.Walk x y)
    {w : Fin n} (h : ∀ t, f t ≠ w) : w ∉ (q.map f).support := by
  rw [SimpleGraph.Walk.support_map, List.mem_map]
  rintro ⟨t, -, ht⟩
  exact h t ht

/-- The removal of a vertex of a cycle leaves a connected subgraph. -/
lemma cycle_twoConnected {v : Fin n} {z : G.Walk v v} (hz : z.IsCycle) :
    IsTwoConnected z.toSubgraph := by
  classical
  refine ⟨?_, z.toSubgraph_connected, fun w hw => ?_⟩
  · have h1 := hz.three_le_length
    have h2 : z.support.tail.toFinset.card = z.length := by
      rw [List.toFinset_card_of_nodup hz.support_nodup, List.length_tail, SimpleGraph.Walk.length_support,
        Nat.add_sub_cancel]
    have h3 : (z.support.tail.toFinset : Set (Fin n)) ⊆ z.toSubgraph.verts := by
      intro x hx
      rw [SimpleGraph.Walk.verts_toSubgraph]
      exact List.mem_of_mem_tail (List.mem_toFinset.1 (Finset.mem_coe.1 hx))
    have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
    rw [Set.ncard_coe_finset, h2] at h4
    omega
  · have hw' : w ∈ z.support := by rwa [SimpleGraph.Walk.verts_toSubgraph] at hw
    rw [← SimpleGraph.Walk.toSubgraph_rotate z hw']
    have hc := hz.rotate hw'
    generalize z.rotate w hw' = c at hc ⊢
    cases c with
    | nil => exact absurd hc SimpleGraph.Walk.IsCycle.not_of_nil
    | cons h p =>
      rename_i x
      rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
      obtain ⟨hp, -⟩ := hc
      obtain ⟨y, q, h', hq⟩ : ∃ (y : Fin n) (q : G.Walk x y) (h' : G.Adj y w), p = q.concat h' := by
        cases p with
        | nil => exact absurd h (G.irrefl)
        | cons h2 p2 =>
          obtain ⟨y, q, h', hq⟩ := SimpleGraph.Walk.exists_cons_eq_concat h2 p2
          exact ⟨y, q, h', hq⟩
      subst hq
      have hwq : w ∉ q.support := ((SimpleGraph.Walk.isPath_concat _).1 hp).2
      refine SimpleGraph.Subgraph.Connected.mono (H := q.toSubgraph) ⟨?_, ?_⟩ ?_ q.toSubgraph_connected
      · intro t ht
        rw [SimpleGraph.Walk.verts_toSubgraph] at ht
        rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Walk.verts_toSubgraph]
        refine ⟨?_, fun h3 => hwq (by rw [← Set.mem_singleton_iff.1 h3]; exact ht)⟩
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
          List.mem_cons, List.concat_eq_append, List.mem_append]
        exact Or.inr (Or.inl ht)
      · intro s t hst
        rw [SimpleGraph.Subgraph.deleteVerts_adj]
        have hs : s ∈ q.support := by
          have := hst.fst_mem; rwa [SimpleGraph.Walk.verts_toSubgraph] at this
        have ht : t ∈ q.support := by
          have := hst.snd_mem; rwa [SimpleGraph.Walk.verts_toSubgraph] at this
        have he : s(s, t) ∈ q.edges := by
          rw [← SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Subgraph.mem_edgeSet]; exact hst
        refine ⟨?_, fun h3 => hwq (by rw [← Set.mem_singleton_iff.1 h3]; exact hs), ?_,
          fun h3 => hwq (by rw [← Set.mem_singleton_iff.1 h3]; exact ht), ?_⟩
        · rw [SimpleGraph.Walk.verts_toSubgraph]
          simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
            List.mem_cons, List.concat_eq_append, List.mem_append]
          exact Or.inr (Or.inl hs)
        · rw [SimpleGraph.Walk.verts_toSubgraph]
          simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
            List.mem_cons, List.concat_eq_append, List.mem_append]
          exact Or.inr (Or.inl ht)
        · rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat, List.mem_cons,
            List.concat_eq_append, List.mem_append]
          exact Or.inr (Or.inl he)
      · ext t
        rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Walk.verts_toSubgraph,
          SimpleGraph.Walk.verts_toSubgraph]
        simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
          List.mem_cons, List.concat_eq_append, List.mem_append, Set.mem_diff, Set.mem_singleton_iff,
          List.not_mem_nil, or_false]
        constructor
        · intro h3; exact ⟨Or.inr (Or.inl h3), fun h4 => hwq (h4 ▸ h3)⟩
        · rintro ⟨h3 | h3 | h3, h4⟩
          · exact absurd h3 h4
          · exact h3
          · exact absurd h3 h4

/-- Two edges at `w` whose other ends are connected without `w` lie on a simple cycle. -/
lemma exists_cycle_of_walk {w x y : Fin n} (hx : G.Adj w x) (hy : G.Adj w y) (hxy : x ≠ y)
    (q : G.Walk x y) (hq : w ∉ q.support) :
    ∃ z : G.Walk w w, z.IsCycle ∧ s(w, x) ∈ z.edges ∧ s(w, y) ∈ z.edges := by
  classical
  let q' := q.bypass
  have hq' : q'.IsPath := q.bypass_isPath
  have hw : w ∉ q'.support := fun h => hq (q.support_bypass_subset_support h)
  have hp : (q'.concat hy.symm).IsPath := (SimpleGraph.Walk.isPath_concat _).2 ⟨hq', hw⟩
  refine ⟨SimpleGraph.Walk.cons hx (q'.concat hy.symm), ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hp, fun h => ?_⟩
    simp only [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | h
    · exact hw (q'.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact hy.ne h1
      · exact hxy h1
  · simp
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    exact Or.inr (Or.inr Sym2.eq_swap)

end Cycles

/-- `ρ J` for a circulation `J`, if `ρ` agrees on any two edges at a vertex `w` whose other ends are
connected without `w`: it is again free of divergence. -/
lemma scaled_divergence {G : SimpleGraph (Fin n)} {J : Fin n → Fin n → ℝ} (hJ : J ∈ circulations G)
    (ρ : Fin n → Fin n → ℝ)
    (hρ : ∀ w x y, G.Adj w x → G.Adj w y → (∃ q : G.Walk x y, w ∉ q.support) → ρ w x = ρ w y) (w : Fin n) :
    ∑ x, ρ w x * J w x = 0 := by
  classical
  let R : Fin n → Fin n → Prop := fun x y => ∃ q : G.Walk x y, w ∉ q.support
  -- the class of `x`
  have hclass : ∀ x, G.Adj w x → ∑ y ∈ Finset.univ.filter (R x), J w y = 0 := by
    intro x hx
    set S := Finset.univ.filter (R x) with hS
    have hwS : w ∉ S := by
      rw [hS, Finset.mem_filter]; rintro ⟨-, q, hq⟩; exact hq q.end_mem_support
    have h0 : ∑ a ∈ S, ∑ b, J a b = 0 := Finset.sum_eq_zero fun a _ => hJ.2.2 a
    have h1 : ∀ a ∈ S, ∑ b, J a b = ∑ b ∈ S, J a b + J a w := by
      intro a ha
      rw [← Finset.sum_subset (Finset.subset_univ (insert w S)), Finset.sum_insert hwS, add_comm]
      intro b _ hb
      rw [Finset.mem_insert, not_or] at hb
      refine hJ.2.1 a b fun hab => hb.2 ?_
      rw [hS, Finset.mem_filter] at ha ⊢
      obtain ⟨q, hq⟩ := ha.2
      refine ⟨Finset.mem_univ b, q.concat hab, ?_⟩
      simp only [SimpleGraph.Walk.support_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton, not_or]
      exact ⟨hq, fun h => hb.1 h.symm⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib] at h0
    have h2 : ∑ a ∈ S, ∑ b ∈ S, J a b = 0 := by
      have h3 : ∑ a ∈ S, ∑ b ∈ S, J a b = -∑ a ∈ S, ∑ b ∈ S, J a b := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => hJ.1 a b
      linarith
    rw [h2, zero_add] at h0
    have h4 : ∑ y ∈ S, J w y = -∑ y ∈ S, J y w := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ => hJ.1 y w
    rw [h4, h0, neg_zero]
  -- sum over the classes: an equivalence relation on the vertices other than `w`
  let R' : Setoid (Fin n) := ⟨fun x y => x = y ∨ R x y, fun x => Or.inl rfl, fun {x y} h => by
      rcases h with h | ⟨q, hq⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨q.reverse, by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]⟩,
    fun {x y z} h h' => by
      rcases h with h | ⟨q, hq⟩
      · subst h; exact h'
      · rcases h' with h' | ⟨q', hq'⟩
        · subst h'; exact Or.inr ⟨q, hq⟩
        · refine Or.inr ⟨q.append q', ?_⟩
          rw [SimpleGraph.Walk.mem_support_append_iff, not_or]; exact ⟨hq, hq'⟩⟩
  have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (g := fun x => (Quotient.mk R' x)) (f := fun x => ρ w x * J w x)
  rw [← hfib]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : ∃ x, Quotient.mk R' x = c ∧ G.Adj w x
  · obtain ⟨x, hx, hadj⟩ := hc
    have h5 : ∀ y ∈ Finset.univ.filter (fun y => Quotient.mk R' y = c), ρ w y * J w y = ρ w x * J w y := by
      intro y hy
      rw [Finset.mem_filter] at hy
      by_cases hay : G.Adj w y
      · have h6 : R' x y := Quotient.exact (hx.trans hy.2.symm)
        rcases h6 with h6 | h6
        · rw [h6]
        · rw [hρ w x y hadj hay h6]
      · rw [hJ.2.1 w y hay, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl h5, ← Finset.mul_sum]
    have h7 : Finset.univ.filter (fun y => Quotient.mk R' y = c) = Finset.univ.filter (R x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hx]
      constructor
      · intro h8
        have h9 : R' x y := Quotient.exact h8.symm
        rcases h9 with h9 | h9
        · subst h9
          exact ⟨SimpleGraph.Walk.nil, by simpa using hadj.ne⟩
        · exact h9
      · intro h8; exact (Quotient.sound (Or.inr h8 : R' x y)).symm
    rw [h7, hclass x hadj, mul_zero]
  · refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_filter] at hy
    rw [hJ.2.1 w y fun h => hc ⟨y, hy.2, h⟩, mul_zero]

theorem theorem_2_2_cycles_proof (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (Q : U → Matrix (Fin n) (Fin n) ℝ) (π : U → Vec n) (hQ : ∀ u, IsReversibleOn G (Q u) (π u)) (o : U)
    (H : Vec n →ₗ[ℝ] (Fin n → Fin n → ℝ)) (hH : IsPoisson (Q o) (edgeCurrent (Q o)) (π o) H)
    (hV : reachable Q (π o) = ⊤) :
    (residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) = ⊥ ↔
      ∀ (u : U) (v : Fin n) (z : G.Walk v v), z.IsCycle →
        ∃ r : ℝ, ∀ i j, s(i, j) ∈ z.edges → π u i * Q u j i = r * (π o i * Q o j i)) ∧
    (residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) = ⊥ ↔
      ∀ (u : U) (B : G.Subgraph), Maximal IsTwoConnected B →
        ∃ r : ℝ, ∀ i j, B.Adj i j → π u i * Q u j i = r * (π o i * Q o j i)) := by
  have hc := edgeCurrent_stationary (hQ o)
  have hHo : ∀ v, H (Q o *ᵥ v) = edgeCurrent (Q o) v := fun v => by rw [hH.1, hc, smul_zero, sub_zero]
  set g : U → Fin n → Fin n → ℝ := fun u i j => π u i * Q u j i with hg
  have hgpos : ∀ u i j, G.Adj i j → 0 < g u i j := fun u i j h =>
    mul_pos ((hQ u).pos hG i) ((hQ u).rate_pos i j h)
  have hgsymm : ∀ u i j, g u i j = g u j i := fun u i j => (hQ u).balance i j
  have hgzero : ∀ u i j, i ≠ j → ¬ G.Adj i j → g u i j = 0 := fun u i j h h' => by
    simp only [hg, (hQ u).rate_zero i j h h', mul_zero]
  set W := residualSpan Q (fun u => edgeCurrent (Q u)) 0 H (reachable Q (π o)) with hW
  let ρ : U → Fin n → Fin n → ℝ := fun u i j => g u i j / g o i j
  have hcur : ∀ u (φ : Vec n), ∀ i j, edgeCurrent (Q u) (fun i => π u i * φ i) i j = g u i j * (φ i - φ j) := by
    intro u φ i j
    have h := (hQ u).balance i j
    simp only [edgeCurrent_def, hg]
    linear_combination (φ j) * h
  -- `𝒲 = 0` makes the ratio agree on two edges at `w` whose ends are connected without `w`
  have step1 : W = ⊥ → ∀ u w x y, G.Adj w x → G.Adj w y → (∃ q : G.Walk x y, w ∉ q.support) →
      ρ u w x = ρ u w y := by
    intro h0 u w x y hx hy hq
    let φ : Vec n := Pi.single w 1
    let v : Vec n := fun i => π u i * φ i
    have h1 : edgeCurrent (Q u) v = H (Q u *ᵥ v) := by
      have h2 : edgeCurrent (Q u) v - (∑ i, v i) • (0 : Fin n → Fin n → ℝ) - H (Q u *ᵥ v) ∈ W :=
        Submodule.subset_span ⟨u, v, by rw [hV]; trivial, rfl⟩
      rw [h0, Submodule.mem_bot, smul_zero, sub_zero, sub_eq_zero] at h2
      exact h2
    obtain ⟨p, -, hp⟩ := exists_preimage (hQ o).generator ((hQ o).irreducible hG) (V := ⊤)
      (fun _ _ => trivial) (hQ o).prob (hQ o).stationary trivial (z := Q u *ᵥ v) trivial
      ((hQ u).generator.sum_mulVec v)
    rw [← hp, hHo] at h1
    let ψ : Vec n := fun i => p i / π o i
    have hpψ : (fun i => π o i * ψ i) = p := by
      ext i; have := ((hQ o).pos hG i).ne'; simp only [ψ]; field_simp
    have h3 : ∀ i j, g u i j * (φ i - φ j) = g o i j * (ψ i - ψ j) := by
      intro i j
      rw [← hcur u φ i j, ← hcur o ψ i j, hpψ]; exact congrFun (congrFun h1 i) j
    have h4 : ∀ i j, G.Adj i j → ρ u i j * (φ i - φ j) = ψ i - ψ j := by
      intro i j hij
      have := (hgpos o i j hij).ne'
      simp only [ρ]; rw [div_mul_eq_mul_div, h3]; field_simp
    obtain ⟨q, hq⟩ := hq
    have h5 : ψ x = ψ y := by
      clear hx hy
      induction q with
      | nil => rfl
      | cons h q ih =>
        rename_i a b c
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hq
        have h6 := h4 a b h
        have h7 : φ a = 0 := Pi.single_eq_of_ne (Ne.symm hq.1) _
        have h8 : φ b = 0 := Pi.single_eq_of_ne (fun h9 => hq.2 (by rw [← h9]; exact q.start_mem_support)) _
        rw [h7, h8, sub_zero, mul_zero] at h6
        rw [← ih hq.2]; linarith
    have h6 := h4 w x hx
    have h7 := h4 w y hy
    have h8 : φ w = 1 := Pi.single_eq_same _ _
    have h9 : φ x = 0 := Pi.single_eq_of_ne hx.ne' _
    have h10 : φ y = 0 := Pi.single_eq_of_ne hy.ne' _
    rw [h8, h9, sub_zero, mul_one] at h6
    rw [h8, h10, sub_zero, mul_one] at h7
    rw [h6, h7, h5]
  -- so it is constant on 2-connected subgraphs
  have step2 : W = ⊥ → ∀ (u : U) (B : G.Subgraph), IsTwoConnected B →
      ∃ r : ℝ, ∀ i j, B.Adj i j → g u i j = r * g o i j := by
    intro h0 u B hB
    have hloc : ∀ w x y, B.Adj w x → B.Adj w y → ρ u w x = ρ u w y := by
      intro w x y hx hy
      have hw : w ∈ B.verts := hx.fst_mem
      have hcon := hB.2.2 w hw
      have hx' : x ∈ (B.deleteVerts {w}).verts := ⟨hx.snd_mem, fun h => hx.ne (Set.mem_singleton_iff.1 h).symm⟩
      have hy' : y ∈ (B.deleteVerts {w}).verts := ⟨hy.snd_mem, fun h => hy.ne (Set.mem_singleton_iff.1 h).symm⟩
      obtain ⟨q⟩ := hcon.preconnected ⟨x, hx'⟩ ⟨y, hy'⟩
      exact step1 h0 u w x y hx.adj_sub hy.adj_sub ⟨q.map (B.deleteVerts {w}).hom,
        notMem_support_map _ q fun t ht => t.2.2 (Set.mem_singleton_iff.2 ht)⟩
    have hρsymm : ∀ i j, ρ u i j = ρ u j i := fun i j => by simp only [ρ, hgsymm u i j, hgsymm o i j]
    by_cases hE : ∃ a b, B.Adj a b
    · obtain ⟨a, b, hab⟩ := hE
      refine ⟨ρ u a b, fun i j hij => ?_⟩
      -- all vertices that a walk in `B` reaches from `a` have the same ratio
      have key : ∀ (i k : B.verts) (_ : B.coe.Walk k i) (c : Fin n), B.Adj k c → ρ u k c = ρ u a b →
          ∀ j, B.Adj i j → ρ u i j = ρ u a b := by
        intro i k q
        induction q with
        | nil => intro c hc h j hj; rw [← h]; exact hloc _ _ _ hj hc
        | cons h q ih =>
          rename_i s t r
          intro c hc h1
          have hst : B.Adj (s : Fin n) (t : Fin n) := h
          refine ih (s : Fin n) hst.symm ?_
          rw [← h1, hρsymm]; exact hloc _ _ _ hst hc
      obtain ⟨q⟩ := hB.2.1.preconnected ⟨a, hab.fst_mem⟩ ⟨i, hij.fst_mem⟩
      have h1 := key _ _ q b hab rfl j hij
      have h2 := (hgpos o i j hij.adj_sub).ne'
      rw [← h1]; simp only [ρ]; field_simp
    · exact ⟨0, fun i j hij => absurd ⟨i, j, hij⟩ hE⟩
  -- constancy around cycles gives `𝒲 = 0`
  have step3 : (∀ (u : U) (v : Fin n) (z : G.Walk v v), z.IsCycle →
      ∃ r : ℝ, ∀ i j, s(i, j) ∈ z.edges → g u i j = r * g o i j) → W = ⊥ := by
    intro hcyc
    have hloc : ∀ u w x y, G.Adj w x → G.Adj w y → (∃ q : G.Walk x y, w ∉ q.support) →
        ρ u w x = ρ u w y := by
      rintro u w x y hx hy ⟨q, hq⟩
      by_cases hxy : x = y
      · rw [hxy]
      obtain ⟨z, hz, h1, h2⟩ := exists_cycle_of_walk hx hy hxy q hq
      obtain ⟨r, hr⟩ := hcyc u w z hz
      have h3 := (hgpos o w x hx).ne'
      have h4 := (hgpos o w y hy).ne'
      simp only [ρ]
      rw [hr w x h1, hr w y h2, mul_div_cancel_right₀ _ h3, mul_div_cancel_right₀ _ h4]
    rw [hW, (theorem_2_2_proof G hG Q π hQ o H hH).2, Submodule.eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    -- the form `K ↦ ∑ z K / g₀` vanishes on every `C_u V`
    let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun K => ∑ i, ∑ j, z i j * K i j / g o i j
        map_add' := fun K K' => by
          simp only [Pi.add_apply, mul_add, add_div, Finset.sum_add_distrib]
        map_smul' := fun c K => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
    have hL : (⨆ u, (reachable Q (π o)).map (edgeCurrent (Q u))) ≤ LinearMap.ker L := by
      refine iSup_le fun u => ?_
      rintro _ ⟨p, -, rfl⟩
      rw [LinearMap.mem_ker]
      let φ : Vec n := fun i => p i / π u i
      have hpφ : p = fun i => π u i * φ i := by
        ext i; have := ((hQ u).pos hG i).ne'; simp only [φ]; field_simp
      have h1 : ∀ i j, z i j * edgeCurrent (Q u) p i j / g o i j =
          φ i * (ρ u i j * z i j) - φ j * (ρ u i j * z i j) := by
        intro i j
        rw [hpφ, hcur]; simp only [ρ]; ring
      have hsum : ∀ w, ∑ x, ρ u w x * z w x = 0 := scaled_divergence hz1 (ρ u) (hloc u)
      change ∑ i, ∑ j, z i j * edgeCurrent (Q u) p i j / g o i j = 0
      simp only [h1, Finset.sum_sub_distrib]
      have h2 : ∑ i, ∑ j, φ i * (ρ u i j * z i j) = 0 := by
        simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
      have h3 : ∑ i, ∑ j, φ j * (ρ u i j * z i j) = 0 := by
        rw [Finset.sum_comm]
        have h4 : ∀ j i, φ j * (ρ u i j * z i j) = -(φ j * (ρ u j i * z j i)) := fun j i => by
          have h5 : ρ u i j = ρ u j i := by simp only [ρ, hgsymm u i j, hgsymm o i j]
          rw [h5, hz1.1 j i]; ring
        simp only [h4, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero,
          neg_zero]
      rw [h2, h3, sub_zero]
    have h0 : ∑ i, ∑ j, z i j * z i j / g o i j = 0 := hL hz2
    have hnn : ∀ i j, 0 ≤ z i j * z i j / g o i j := by
      intro i j
      by_cases h : G.Adj i j
      · exact div_nonneg (mul_self_nonneg _) (hgpos o i j h).le
      · rw [hz1.2.1 i j h]; simp
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j).1 h0 i
      (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 h1 j (Finset.mem_univ j)
    by_cases h : G.Adj i j
    · rw [div_eq_zero_iff] at h2
      exact mul_self_eq_zero.1 (h2.resolve_right (hgpos o i j h).ne')
    · exact hz1.2.1 i j h
  have hcycB : (∀ (u : U) (B : G.Subgraph), Maximal IsTwoConnected B →
      ∃ r : ℝ, ∀ i j, B.Adj i j → g u i j = r * g o i j) → ∀ (u : U) (v : Fin n) (z : G.Walk v v),
      z.IsCycle → ∃ r : ℝ, ∀ i j, s(i, j) ∈ z.edges → g u i j = r * g o i j := by
    intro h u v z hz
    obtain ⟨B, hzB, hB⟩ := (Set.toFinite {B : G.Subgraph | IsTwoConnected B}).exists_le_maximal
      (cycle_twoConnected hz)
    obtain ⟨r, hr⟩ := h u B hB
    refine ⟨r, fun i j hij => hr i j (hzB.2 ?_)⟩
    rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]; exact hij
  exact ⟨⟨fun h => hcycB fun u B hB => step2 h u B hB.prop, step3⟩,
    ⟨fun h u B hB => step2 h u B hB.prop, fun h => step3 (hcycB h)⟩⟩

end NoPumping
