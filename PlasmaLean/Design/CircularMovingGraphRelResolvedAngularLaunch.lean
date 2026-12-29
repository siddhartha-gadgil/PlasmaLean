/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularShape

/-! # The actual six-species matched launch lies in the four angular sectors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c : ℝ} (x : Zone a c 1) (q : ℝ) (D : Data)


theorem packets (i : Fin 6) : Invariant (Flight.Species.packets x i).f :=
  packet_invariant x i

theorem deuterium : Invariant (calibrated x).D.packet.f :=
  fun p q e => congrArg ((2:ℝ)*·) (packet_invariant x 0 p q e)

theorem tritium : Invariant (calibrated x).T.packet.f :=
  fun p q e => congrArg ((2:ℝ)*·) (packet_invariant x 1 p q e)

theorem electrons : Invariant (calibrated x).E.packet.f :=
  fun p q e => congrArg ((1:ℝ)*·) (packet_invariant x 2 p q e)

theorem launch_split (z : Space) (i : Fin 6) :
    Split (fun p => launch x q D (z,i,p)) := by
  fin_cases i <;> simp only [launch,Mixture.profile,Mixture.modulate,Densities.val]
  · exact split_density (calibrated x).D.packet (deuterium x) _ _ _ _ _ _
  · exact split_density (calibrated x).T.packet (tritium x) _ _ _ _ _ _
  · exact split_density (calibrated x).E.packet (electrons x) _ _ _ _ _ _
  all_goals exact split_zero

/-- The sector projections are expressed on the actual launch itself.
This formula is meaningful even where no gas is present. -/
def piece (k : Mode) (i : Fin 6) (z p : Space) :=
  part k (fun v => launch x q D (z,i,v)) p

theorem piece_pure (k : Mode) (i : Fin 6) (z : Space) :
    Pure k (piece x q D k i z) := (launch_split x q D z i) k

theorem launch_sum (i : Fin 6) (z p : Space) :
    ∑ k, piece x q D k i z p = launch x q D (z,i,p) := assemble _ _

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
