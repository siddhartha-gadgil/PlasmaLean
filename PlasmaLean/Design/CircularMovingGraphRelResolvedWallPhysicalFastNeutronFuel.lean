/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFixed

/-! # Independence of the plasma source from the neutron distribution -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

namespace Fast
open RelFiber Kernel.Local

/-- The two cells agree on every charged species. -/
def SameGas (u v : Cell) : Prop :=
  ∀ᵐ y ∂Species.μ, y.1 ≠ 5 → u y = v y

namespace SameGas
variable {u v : Cell} (h : SameGas u v)
include h

theorem clipped (M : ℝ) : SameGas (Mild.clip M u) (Mild.clip M v) := by
  unfold SameGas at *
  filter_upwards [h, Mild.clip_ae M u, Mild.clip_ae M v] with y e a b
  intro i
  rw [a, b, Function.comp_apply, Function.comp_apply,e i]

theorem single (M : ℝ) {i : Fin 6} (j : i ≠ 5) :
    ∀ᵐ p : Space, Mild.clip M u (i,p) = Mild.clip M v (i,p) :=
  (species_ae (h.clipped M) i).mono fun _ e => e j

theorem inputs (P : Parameters) {i : Fin 6} (j : i ≠ 5) :
    feed P u i =ᵐ[Kernel.Local.Reaction.cap] feed P v i :=
  ae_restrict_of_ae (h.single P.A j)

/-- Every fuel moment, with any measurable or formal weight, is unchanged. -/
theorem score_eq (P : Parameters) (w : Space × Space → ℝ) :
    score P w u = score P w v := by
  unfold score Kernel.Local.count
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.inputs P (by norm_num : (0:Fin 6) ≠ 5)),
    Measure.quasiMeasurePreserving_snd.ae (h.inputs P (by norm_num : (1:Fin 6) ≠ 5))]
    with y a b
  rw [Kernel.Local.pairDensity,Kernel.Local.pairDensity,a,b]

/-- The signed D--T reaction includes its neutron output. -/
theorem signed_reaction (P : Parameters) :
    raw P (p:=1) (Or.inl rfl) u = raw P (Or.inl rfl) v := by
  have m (o : Outcome) : Reaction.density P o u = Reaction.density P o v := by
    unfold Reaction.density
    rw [Reaction.law_eq o (h.inputs P (by norm_num : (0:Fin 6) ≠ 5))
      (h.inputs P (by norm_num : (1:Fin 6) ≠ 5)),
      Reaction.law_eq (u:=v) (P:=P) o Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl]
  apply Lp.ext
  filter_upwards [raw_ae P (Or.inl rfl) u,raw_ae P (Or.inl rfl) v] with z a b
  rw [a,b]
  simp only [Kernel.Local.Reaction.net,m]

end SameGas
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
