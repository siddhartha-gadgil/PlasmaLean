/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointContact

/-! # Counts on an arbitrary time window and space cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

/-- Event measured in an arbitrary spacetime rectangle. -/
def window (T : Set ℝ) (A : Set Space) : Set Mark :=
  {z | z.1 ∈ T ∧ z.2.1 ∈ A}

/-- The rectangle is measurable on the common event space. -/
theorem window_meas {T : Set ℝ} {A : Set Space} (ht : MeasurableSet T)
    (ha : MeasurableSet A) : MeasurableSet (window T A) :=
  (ht.preimage measurable_fst).inter (ha.preimage measurable_snd.fst)

/-- The rate integrates to the actual number of events, with the same
gate for each subregion and time interval. -/
theorem window_count (g : Operation.Cells P M L a) (h : Thermal y b P a)
    {T : Set ℝ} {A : Set Space} (ht : MeasurableSet T) (ha : MeasurableSet A)
    (t : T ⊆ Ioc (0:ℝ) 10) (w : A ⊆ D) :
    reactions D y b P a (window T A) =
      ∫⁻ s in T, ∫⁻ z in A, ENNReal.ofReal (10^20 * Operation.events b P
        (Operation.restore a s z)) := by
  rw [reactions_apply g h D (window_meas ht ha)]
  let f := fun s z => ENNReal.ofReal (10^20 * Operation.events b P
    (Operation.restore a s z))
  have e (s : ℝ) : (∫⁻ z in D, localDraw b P (a s (SI.light⁻¹ • z))
      ((fun q => (s,z,q)) ⁻¹' window T A)) =
      T.indicator (fun s => ∫⁻ z in A, f s z) s := by
    by_cases hs : s ∈ T
    · rw [indicator_of_mem hs,← Measure.restrict_restrict_of_subset w,
        ← lintegral_indicator ha]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        simp [Set.preimage,window,hs,hz,local_count (g.packed s (SI.light⁻¹ • z)) b,
          f,Operation.restore]
      simp [Set.preimage,window,hz]
    simp [Set.preimage,window,hs]
  simp_rw [e]
  rw [lintegral_indicator ht,Measure.restrict_restrict_of_subset t]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
