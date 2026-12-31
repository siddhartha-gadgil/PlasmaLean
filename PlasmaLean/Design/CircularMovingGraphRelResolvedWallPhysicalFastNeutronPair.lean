/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronMotion

/-! # Physical slot observations equal Hilbert pairings after free flight -/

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

variable {Φ : Cloud} {X : RelJump.Square} {D : Space → Species.Momentum → ℝ}

theorem dual_shift (t : ℝ) (a : ⇑Φ =ᵐ[volume] φ) (Q : Cloud) :
    ⟪Φ,move t Q⟫ = ∫ z : Point, Q z * φ (shift t z) := by
  let Z := move t Q
  have m := (Lp.memLp Z).integrable_mul (Lp.memLp Φ)
  have h := integral_map (shift_mp t).measurable.aemeasurable
    (f:=fun q => Z q * Φ q) (by rw [(shift_mp t).map_eq]; exact m.aestronglyMeasurable)
  rw [(shift_mp t).map_eq] at h
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [(shift_mp t).quasiMeasurePreserving.ae (move_ae t Q),
    (shift_mp t).quasiMeasurePreserving.ae a] with z e q
  change move t Q (shift t z) = Q (shift (-t) (shift t z)) at e
  rw [show Z (shift t z) = _ from e,shift_add,neg_add_cancel,shift_zero,q]

theorem lab_eq (T : ℝ) (φ : Point → ℝ) (p : t ∈ Icc (0:ℝ) 10) (x : Space) :
    cellTest (probe T φ) (WithLp.toLp 2 (t,x)) =
      Rel.Kernel.Local.Reaction.place 5 (fun p => φ (shift (T-t) (x,p))) := by
  funext y
  change (if y.1 = 5 then Spatial.clock t * φ (shift (T-t) (x,y.2)) else 0) = _
  simp only [(clock_one p).eq_of_nhds,one_mul,Rel.Kernel.Local.Reaction.place]

theorem pair (a : ⇑Φ =ᵐ[volume] φ) (p : t ∈ Icc (0:ℝ) 10)
    (q : ∀ᵐ z : Space, ∀ᵐ w ∂Species.μ, X (z,w) = D z w) :
    (∫ x : Space, ∫ w, D x w * cellTest (probe T φ) (WithLp.toLp 2 (t,x)) w ∂Species.μ)
      = ⟪Φ,move (T-t) (neutron X)⟫ := by
  have m := (Lp.memLp Φ).comp_measurePreserving (shift_mp (T-t))
  have k := (Lp.memLp (neutron X)).integrable_mul
    (m.ae_eq ((shift_mp (T-t)).quasiMeasurePreserving.ae a))
  rw [dual_shift _ a]
  refine Eq.trans ?_ (integral_prod (fun z : Point => neutron X z * φ (shift (T-t) z)) k).symm
  apply integral_congr_ae
  filter_upwards [q,Measure.ae_ae_of_ae_prod (neutron_ae X)] with x i h
  rw [lab_eq _ _ p,Operation.slot]
  apply integral_congr_ae
  filter_upwards [species_ae i (5:Fin 6),h] with u w j
  change neutron X (x,u) = X (x,5,u) at j
  rw [j,w]

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
