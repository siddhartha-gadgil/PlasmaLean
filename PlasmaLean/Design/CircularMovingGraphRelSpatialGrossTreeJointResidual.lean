/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointStopped

/-! # Physical momentum increments after compensating the actual drift -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {s v : I} {A : Set Piece} {p : Proposal} {B : Set Enlarged} {q : ℝ≥0∞}


variable {X : ℝ → Book → ℝ} {j : Fin 3} {u : Transition.Jet State}


/-- Time is capped at the end of this particular live segment. -/
def stopAt (s : I) (z : Piece) : I :=
  Set.projIcc 0 10 (by norm_num) (min s.val z.2.2)

theorem stop_value {z : Piece} (g : FlightSegment y i z) (s : I) :
    (stopAt s z).val = min s.val z.2.2 := by
  have j : min s.val z.2.2 ∈ I :=
    ⟨le_min s.property.1 g.life.2.2.1,(min_le_left ..).trans s.property.2⟩
  rw [stopAt,Set.projIcc_of_mem _ j]

/-- The same scalar martingale term as in the original stochastic
integral, stopped on this piece. -/
def stoppedNoise (y : SI.System W) (i : Fin 4) (j : Fin 3) (s v : I) (z : Piece) :=
  noise y i j (stopAt v z) z.1.1 - noise y i j (stopAt s z) z.1.1

/-- Measured momentum change minus the SI drift integral, including
the Lorentz and angular drift and no time after conversion. -/
def residualMotion (y : SI.System W) (i : Fin 4) (j : Fin 3) (s v : I) (z : Piece) :=
  (particleMomentum z.1.1 (min v.val z.2.2) - particleMomentum z.1.1 (min s.val z.2.2) -
    ∫ t in Ioc (min s.val z.2.2) (min v.val z.2.2), pathDrift y i z.1.1 t) j

theorem residual_noise {z : Piece} (g : FlightSegment y i z)
    (h : z.2.1 ≤ s.val) (k : s ≤ v) (j : Fin 3) :
    residualMotion y i j s v z = stoppedNoise y i j s v z := by
  have l : z.2.1 ≤ (stopAt s z).val := (stop_value g s).symm ▸ le_min h g.life.2.1.le
  have m : stopAt s z ≤ stopAt v z := by
    change (stopAt s z).val ≤ (stopAt v z).val
    rw [stop_value g,stop_value g]
    exact min_le_min_right _ k
  have r : (stopAt v z).val ≤ z.2.2 := (stop_value g v).symm ▸ min_le_right _ _
  have e := g.equation _ _ l m r
  rw [stop_value g v,stop_value g s] at e
  rw [residualMotion,e,add_sub_cancel_left]
  rfl

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
