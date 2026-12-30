/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactDwell

/-! # Time spent in a spatial layer by the active ensemble -/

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
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

open SurfaceExit

def visits (A : Set Space) (s : Gross.Tree.Kinetic.State) :=
  if s.2.1 ∈ A then (1:ℝ≥0∞) else 0

theorem visits_meas (m : MeasurableSet A) : Measurable (visits A) :=
  measurable_const.ite (m.preimage measurable_snd.fst) measurable_const

def dwell (A : Set Space) := accrued (visits A) I

theorem dwell_meas (m : MeasurableSet A) : Measurable (dwell A) :=
  accrued_meas (visits_meas m)

theorem dwell_le (p : Gross.Tree.Kinetic.Process D y i P) (m : MeasurableSet A) :
    (∫⁻ z, dwell A z ∂P) ≤
      ∫⁻ t in I, ∫⁻ x in A, SI.phase (y.u i) t x univ := by
  rw [dwell,occupation p measurableSet_Icc Subset.rfl (visits_meas m)]
  apply lintegral_mono
  intro t
  dsimp only
  rw [Crossing.snapshot _ _ _ _ (visits_meas m),← lintegral_indicator m]
  refine lintegral_mono' Measure.restrict_le_self ?_
  intro x
  by_cases h : x ∈ A <;> simp [visits,h]

theorem dwell_lower (a : Along A) (p : Gross.Tree.Kinetic.Motion y i z) (l : z ∈ event A)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal δ ≤ dwell (thickening (ε*δ) (frontier A)) z := by
  filter_upwards [layer_interval a p l e] with δ k
  obtain ⟨t,g,m⟩ := k
  refine le_trans ?_ (lintegral_mono_set g
    (f:=fun s => visits (thickening (ε*δ) (frontier A)) (travel z s)))
  rw [show ENNReal.ofReal δ = ∫⁻ _ in Ioc (t-δ) t, (1:ℝ≥0∞) by simp [Real.volume_Ioc] ]
  apply setLIntegral_mono' measurableSet_Ioc
  intro s j
  rw [visits,← particlePosition,ite_eq_left (m s j)]

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
