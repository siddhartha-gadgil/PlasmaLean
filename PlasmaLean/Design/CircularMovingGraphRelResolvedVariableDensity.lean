/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableExposure

/-! # Exact spacetime density of the occupation measure on a spatial strip -/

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

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

def slab (D A : Set Space) : Measure (ℝ × Space) :=
  (volume.restrict I).prod (volume.restrict (A ∩ D))

def number (y : SI.System W) (i : Fin 4) := Function.uncurry (y.u i).number

def pull (A : Set Space) (F : ℝ × Space → ℝ) :=
  keep A (fun s => F (s.1,s.2.1))

theorem pull_meas (m : MeasurableSet A) (f : Measurable F) : Measurable (pull A F) :=
  (f.comp (measurable_fst.prodMk measurable_snd.fst)).indicator (m.preimage measurable_snd.fst)

theorem number_meas (y : SI.System W) (i : Fin 4) : Measurable (number y i) :=
  Gross.Action.number_meas _

theorem number_nonneg (y : SI.System W) (i : Fin 4) (z : ℝ × Space) : 0 ≤ number y i z := by
  rw [number,Function.uncurry_apply_pair,SI.phase_number]
  exact measureReal_nonneg

theorem phase_mass (y : SI.System W) (i : Fin 4) (t : ℝ) (x : Space) :
    SI.phase (y.u i) t x univ = ENNReal.ofReal (number y i (t,x)) := by
  have k : Integrable ((y.u i).f t x) (PhaseMoment.cap (y.u i).R) := by
    refine (((y.u i).parts (h:=fun _ => 1) contDiff_const).slice t x).congr
      (ae_of_all _ fun p => ?_)
    simp [Cuts.part]
  have n : 0 ≤ᵐ[PhaseMoment.cap (y.u i).R] (y.u i).f t x :=
    ((y.u i).bd t x).mono fun _ j => j.1.1
  rw [SI.phase,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal k n]
  simp [number,Capped.number,Capped.moment,PhaseMoment.mean,Cuts.part]

theorem finite_slab (reg : Cuts.Regular D) (A : Set Space) : IsFiniteMeasure (slab D A) := by
  have : IsFiniteMeasure (volume.restrict (A ∩ D)) := isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono inter_subset_right) reg.bd.measure_lt_top).ne
  unfold slab
  infer_instance

theorem number_lp (reg : Cuts.Regular D) (A : Set Space) (y : SI.System W) (i : Fin 4) :
    MemLp (number y i) 2 (slab D A) := by
  have := finite_slab reg A
  refine MemLp.of_bound (number_meas y i).aestronglyMeasurable (Capped.numberBound y.u)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (number_nonneg _ _ _)]
  exact Capped.number_le _ _ _ _

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
