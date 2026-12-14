/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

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
  sorry

end Pump
