/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronFlux

/-! # Ballistic crossing count in the actual physical source variables -/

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

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

def actual (r : Physical d L hi α K) (A : Set Space) (q : Space → ℝ)
    (o : Bool) (t : ℝ) :=
  ∫ s in Ioc (0:ℝ) t, ∫ z : Space, ∫ p : Space,
    rawLaw v.a.p b.P (r.cells s z) (5,p) *
      (if passed A o t s (z,p) then q p else 0)

theorem count_actual (r : Physical d L hi α K) (a : MeasurableSet A)
    (e : ⇑R =ᵐ[volume] screen A q) (o : Bool) (p : t ∈ Icc (0:ℝ) 10)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s)) :
    count (gate a R o t) Z t = actual r A q o t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  have j := (Lp.memLp (neutron (Z s))).integrable_mul (Lp.memLp (gate a R o t s))
  refine (integral_prod (fun z => neutron (Z s) z * gate a R o t s z) j).trans ?_
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (gate_ae a e o t s),
    Measure.ae_ae_of_ae_prod (neutron_ae (Z s)),src s ⟨h.1.le,h.2.trans p.2⟩] with z f g l
  apply integral_congr_ae
  filter_upwards [f,g,species_ae l (5:Fin 6)] with w u v a
  change neutron (Z s) (z,w) = Z s (z,5,w) at v
  rw [u,v,a]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
