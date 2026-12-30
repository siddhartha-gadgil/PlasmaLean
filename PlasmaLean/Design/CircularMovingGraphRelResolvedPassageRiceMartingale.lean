/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePredict

/-! # Left observations have zero mean against martingale increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

def sampleInstant (a : Stamp) : I := ⟨instant a,a.property⟩

def increment (A : Set Space) (u : Jet Phase) (a b : Stamp) (z : Book) :=
  side A z (instant a) * (realCorrected u (sampleInstant b) z - realCorrected u (sampleInstant a) z)

def centered (A : Set Space) (u : Jet Phase) (n : ℕ) (z : Book) :=
  ∑ j ∈ Finset.range (10*(n+1)), increment A u (tick n j) (tick n (j+1)) z

theorem zero_step (m : MeasurableSet A) (p : Process D y i P) (h : u ∈ tests y i)
    {a b : Stamp} (o : a ≤ b) :
    Integrable (increment A u a b) P ∧ (∫ z, increment A u a b z ∂P) = 0 := by
  have := p.finite
  let V := {z | particlePosition z (instant a) ∈ A}
  have v : MeasurableSet[available (sampleInstant a)] V :=
    m.preimage (p.adapted (sampleInstant a)).measurable.snd.fst
  have w : MeasurableSet V := available.le (sampleInstant a) _ v
  have e : increment A u a b = V.indicator (realCorrected u (sampleInstant b) -
      realCorrected u (sampleInstant a)) := by
    funext z
    by_cases k : particlePosition z (instant a) ∈ A <;> simp [increment,side,V,k]
  have r := (p.equation u h).1
  have y := r.integrable (sampleInstant b)
  have x := r.integrable (sampleInstant a)
  have l : sampleInstant a ≤ sampleInstant b := instant_le.mpr o
  rw [e,integral_indicator w]
  simp only [Pi.sub_apply]
  rw [integral_sub y.integrableOn x.integrableOn,
    r.setIntegral_eq l v,sub_self]
  exact ⟨(y.sub x).indicator w,rfl⟩

theorem centered_eq (m : MeasurableSet A) (p : Process D y i P)
    (h : u ∈ tests y i) (n : ℕ) :
    Integrable (centered A u n) P ∧ (∫ z, centered A u n z ∂P) = 0 := by
  have s (j : ℕ) (l : j ∈ Finset.range (10*(n+1))) :=
    zero_step m p h (tick_step (j:=j) (Finset.mem_range.mp l)).1
  exact ⟨integrable_finsetSum _ (fun j l => (s j l).1),
    (integral_finsetSum _ (fun j l => (s j l).1)).trans
      (Finset.sum_eq_zero fun j l => (s j l).2)⟩

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
