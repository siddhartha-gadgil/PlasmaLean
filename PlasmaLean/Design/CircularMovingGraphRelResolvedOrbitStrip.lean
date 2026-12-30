/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitBudget

/-! # Mass estimate from the initial active marginals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {R : Measure Book}
variable {a b t r ℓ : ℝ} {B : Space → Space} {k : Collar B}

theorem Collar.strip_subset (k : Collar B) (w : r < k.δ) :
    k.strip r ⊆ k.Ω := by
  intro x i
  by_contra bad
  exact w.not_ge ((k.edge _ ⟨i.1,fun h => bad (interior_subset h)⟩).trans i.2)

theorem Collar.strip_measurable (k : Collar B) (r : ℝ) : MeasurableSet (k.strip r) :=
  by
    let V := (closure k.Ω).domRestrict (fun x => |k.h x|) ⁻¹' Iic r
    have m : MeasurableSet V := (continuousOn_iff_continuous_domRestrict.mp
      k.continuous.abs).measurable measurableSet_Iic
    have e : k.strip r = Subtype.val '' V := by
      ext x
      constructor
      · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
      rintro ⟨⟨y,i⟩,j,rfl⟩
      exact ⟨i,j⟩
    rw [e]
    exact (MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet).measurableSet_image' m

/-- The event concerns histories active at the specified time. They
may hit the surface at any later time during their individual lifetimes. -/
def targets (U : Set Space) (ℓ t : ℝ) :=
  {z : Book | t ∈ Icc (z first).1 (z last).1 ∧
    ∃ s ∈ Icc t (z last).1, trace ℓ z s ∈ U}

def Collar.sheet (k : Collar B) := {x | k.Zero x}


theorem count_le {U : Set Space} {P : ℝ} (f : Aligned k y ℓ) (l : 0 < ℓ)
    (p : ∀ᵐ z ∂R, Free y i z) (m : ∀ᵐ z ∂R, Cap k ℓ z P)
    (n : k.window ℓ i P < k.δ) (e : U ⊆ k.sheet) (t : ℝ) :
    R (targets U ℓ t) ≤ R (Crossing.residents
      (Dilation.back ℓ ⁻¹' k.strip (k.window ℓ i P)) t) := by
  apply measure_mono_ae
  filter_upwards [p,m] with z a b
  rintro ⟨j,s,u,h⟩
  have r : s ∈ Icc (z first).1 (z last).1 := ⟨j.1.trans u.1,u.2⟩
  exact ⟨j,a.before f l b n (e h) r ⟨j.1,u.1⟩⟩

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
