/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitAccrued

/-! # A finite-grid maximal estimate with a common terminal majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

section Finite
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι m} {G : Ω → ℝ}

/-- Charge the union to the same terminal measure by allocating each
trajectory to its earliest successful grid observation. -/
theorem grid {B : ι → Set Ω} (f : Integrable G μ)
    (a : ∀ t, MeasurableSet[ℱ t] (B t))
    (h : ∀ t S, MeasurableSet[ℱ t] S → S ⊆ B t →
      μ.real S * c ≤ ∫ x in S, G x ∂μ)
    (s : Finset ι) :
    μ.real (⋃ t ∈ s, B t) * c ≤ ∫ x in (⋃ t ∈ s, B t), G x ∂μ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert t s k ih =>
    let U := ⋃ r ∈ s, B r
    have e : MeasurableSet[ℱ t] U :=
      s.measurableSet_biUnion fun r j => ℱ.mono (k r j).le _ (a r)
    have b := (a t).diff e
    have m : MeasurableSet (B t \ U) := ℱ.le t _ b
    have d : Disjoint U (B t \ U) := disjoint_sdiff_right
    have z : (⋃ v ∈ insert t s, B v) = U ∪ (B t \ U) := by
      rw [Finset.set_biUnion_insert]
      change _ ∪ U = _
      tauto_set
    rw [z,measureReal_union d m (measure_ne_top μ _) (measure_ne_top μ _),add_mul,setIntegral_union d m f.integrableOn f.integrableOn]
    exact add_le_add ih (h t _ b sdiff_subset)

end Finite

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
