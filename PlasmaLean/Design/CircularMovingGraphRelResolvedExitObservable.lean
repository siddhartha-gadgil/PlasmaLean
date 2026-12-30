/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitRational

/-! # Measurable maximum exit energy for a thermal trajectory -/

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
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Cone

/-- An entrance observation and a later point in the open exterior.
The time segment is entirely in the specified measurement window. -/
def eligible (A : Set Space) (T : Set ℝ) (a b : ℝ) : Set Book :=
  {z | a ≤ b ∧ Icc a b ⊆ T ∧ (z first).1 ≤ a ∧ b ≤ (z last).1 ∧
    particlePosition z a ∈ A ∧ particlePosition z b ∉ closure A}

theorem eligible_meas (o : IsOpen A) : MeasurableSet (eligible A T a b) := by
  have l (t : ℝ) : Measurable (fun z => particlePosition z t) :=
    (recovered_meas.comp measurable_prodMk_right).snd.fst
  have u : MeasurableSet { _z : Book | a ≤ b } := by by_cases j : a ≤ b <;> simp [j]
  have v : MeasurableSet { _z : Book | Icc a b ⊆ T } := by
    by_cases j : Icc a b ⊆ T <;> simp [j]
  exact u.inter (v.inter ((measurableSet_le (measurable_pi_apply first).fst
    measurable_const).inter ((measurableSet_le measurable_const
      (measurable_pi_apply last).fst).inter ((o.measurableSet.preimage (l a)).inter
        (isClosed_closure.measurableSet.preimage (l b)).compl))))

theorem window (m : z ∈ eligible A T a b) :
    Icc a b ⊆ Icc (z first).1 (z last).1 ∩ T :=
  subset_inter (Icc_subset_Icc m.2.2.1 m.2.2.2.1) m.2.1

/-- Supremum of the kinetic energies in joules carried into strict
exterior passages. A history staying inside contributes zero. A
recrosser contributes only its supremum, not a sum over passages. -/
def carried (i : Fin 4) (A : Set Space) (T : Set ℝ) (z : Book) :=
  ⨆ (q : ℚ) (s : ℚ), (eligible A T q s).indicator (fun z => ENNReal.ofReal (particleEnergy i z q)) z

theorem carried_meas (o : IsOpen A) : Measurable (carried i A T) := by
  refine Measurable.iSup fun q => Measurable.iSup fun s => Measurable.indicator ?_ (eligible_meas o)
  exact ((SI.smooth i).continuous.measurable.comp
    (recovered_meas.comp measurable_prodMk_right).snd.snd).ennreal_ofReal

theorem carried_zero (j : z ∉ passages A T) : carried i A T z = 0 := by
  have e (q s : ℚ) : z ∉ eligible A T q s := fun m =>
    j ⟨q,s,m.1,window m,m.2.2.2.2⟩
  simp [carried,e]

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
