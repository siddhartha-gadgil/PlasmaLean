/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronStream

/-! # Projection onto the neutron phase space as an L² contraction -/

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

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

abbrev Cloud := Lp ℝ 2 (volume : Measure Point)

def neutron (X : RelJump.Square) : Cloud :=
  (slot_mem (Lp.memLp X) 5).toLp _

theorem neutron_ae (X : RelJump.Square) :
    ⇑(neutron X) =ᵐ[volume] Angular.slot X 5 :=
  (slot_mem (Lp.memLp X) 5).coeFn_toLp

theorem square_integral {E : Type*} [MeasurableSpace E] {m : Measure E} (X : Lp ℝ 2 m) :
    ‖X‖^2 = ∫ z, X z ^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,sq]

theorem neutron_norm (X : RelJump.Square) : ‖neutron X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [square_integral,square_integral,slot_square (Lp.memLp X)]
  have e := integral_congr_ae ((neutron_ae X).pow_const 2)
  refine e.trans_le ?_
  exact Finset.single_le_sum (f:=fun i => ∫ q, Angular.slot X i q ^2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ 5)

theorem neutron_sub (X Y : RelJump.Square) : neutron (X-Y) = neutron X - neutron Y := by
  have j := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod
    (slot_mp.quasiMeasurePreserving.ae (Lp.coeFn_sub X Y))) (5:Fin 6)
  apply Lp.ext
  filter_upwards [neutron_ae (X-Y),neutron_ae X,neutron_ae Y,
    Lp.coeFn_sub (neutron X) (neutron Y),j] with p e f g h k
  rw [h,e,Pi.sub_apply,f,g]
  exact k

theorem neutron_dist (X Y : RelJump.Square) :
    dist (neutron X) (neutron Y) ≤ dist X Y := by
  rw [dist_eq_norm,dist_eq_norm,← neutron_sub]
  exact neutron_norm _

theorem neutron_cont : Continuous neutron := by
  have h : LipschitzWith 1 neutron := LipschitzWith.of_dist_le_mul
    (fun x y => by simpa using neutron_dist x y)
  exact h.continuous

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
