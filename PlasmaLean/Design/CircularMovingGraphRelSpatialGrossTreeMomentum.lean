/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeBorel

/-! # Recovery of the microscopic momentum on the same trajectory for a fixed species -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}

theorem invertible (i : Fin 4) : MeasurableEmbedding (SI.speed i) :=
  (SI.speed_smooth i).continuous.measurable.measurableEmbedding (speed_injective i)

def invert (i : Fin 4) := (invertible i).invFun

theorem invert_meas (i : Fin 4) : Measurable (invert i) := (invertible i).measurable_invFun

theorem invert_speed (i : Fin 4) (v : Space) : invert i (SI.speed i v) = v :=
  (invertible i).leftInverse_invFun v

def recover (i : Fin 4) (z : Event × Space) : Event × Mark := (z.1,i,invert i z.2)

theorem recover_meas (i : Fin 4) : Measurable (recover i) :=
  measurable_fst.prodMk (measurable_const.prodMk ((invert_meas i).comp measurable_snd))

theorem recover_phase (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    (measuredVelocities D y i h).map (recover i) = phaseLaw D (cloud y i h) := by
  rw [measuredVelocities,Measure.map_map (recover_meas _) actual_meas]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [phase_supported m b] with z k
  rcases z with ⟨w,j,p⟩
  change j = i ∧ _ at k
  change (w,i,invert i (SI.speed j p)) = (w,j,p)
  rw [k.1,invert_speed]

/-- One jointly Borel momentum process, with an arbitrary extension on
the exceptional set of velocities outside the range of the speed map. -/
def momentum (i : Fin 4) (u : Tree.Path D) (t : ℝ) := invert i (deriv (walk u) t)

def marked (i : Fin 4) (z : ℝ × Tree.Path D) : Event × Mark :=
  ((z.1,walk z.2 z.1),i,momentum i z.2 z.1)

theorem marked_meas (i : Fin 4) : Measurable (marked (D:=D) i) :=
  (recover_meas _).comp observable.joint

theorem momentum_meas (i : Fin 4) :
    Measurable (fun z : ℝ × Tree.Path D => momentum i z.2 z.1) :=
  (marked_meas i).snd.snd

abbrev alive (R : Measure (Tree.Path D)) := Action.population R birth death

theorem marked_map (R : Measure (Tree.Path D)) (i : Fin 4) :
    (alive R).map (marked i) =
      (Splice.velocities R birth death walk).map (recover i) := by
  rw [Splice.velocities,Measure.map_map (recover_meas _) observable.joint]
  rfl

theorem Sequence.marked [L.NeBot] (p : Sequence a D y i h N L Q) :
    (alive (Tree.law D Q)).map (Tree.marked i) = phaseLaw D (cloud y i h) := by
  rw [marked_map,p.velocities]
  change (full Q).map (Tree.recover i) = _
  rw [p.borel,recover_phase (p.prepared 0).regular (p.prepared 0).positive]

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
