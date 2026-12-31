/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceAverage

/-! # Time differentiation and compact support of the interpolant -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}
open Pulse.Exterior (value dt)

variable {P : Space → Pulse.Exterior.Profile} {B : Space → ℝ → Cell}
    {R h C : ℝ} {G : Space → Space → ℝ} {I : Finset Space}

theorem Mesh.finite_support (m : Mesh R h I G C) (j) (e : j ∈ I) :
    HasCompactSupport (G j) :=
  (isCompact_closedBall j h).of_isClosed_subset (isClosed_tsupport _)
    (fun z i => mem_closedBall.mpr (m.near j e z i).1)

theorem Mesh.as_trial (m : Mesh R h I G C)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z)) :
    RadialTrial (mix I G P) := by
  constructor
  · intro i
    simp only [mix,Finset.sum_fn]
    apply ContDiff.sum
    intro z hz
    exact ((m.smooth z hz).comp
        (show ContDiff ℝ 1 (fun x : ℝ × Space × Space => x.2.1) by fun_prop)).mul
      (((r z).smooth i).comp
        (show ContDiff ℝ 1 (fun x : ℝ × Space × Space => (x.1,x.2.2)) by fun_prop))
  · intro i
    exact HasCompactSupport.finset_sum fun z hz =>
      product_compact (m.finite_support z hz) ((r z).compact i)
  intro i t z p u k
  simp only [mix_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [(r j).radial i t p u k]

theorem snapshot (I G P t z) :
    (fun y => eval (mix I G P) t (z,y)) = ∑ j ∈ I, G j z • value (P j) t := by
  funext y
  rw [Finset.sum_apply]
  exact mix_apply _ _ _ _ _ _ _

theorem Mesh.time (m : Mesh R h I G C)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (t : ℝ) (z : Space) :
    (fun y => timeSlope (mix I G P) t (z,y)) = ∑ j ∈ I, G j z • dt (P j) t := by
  funext y
  rw [Finset.sum_apply]
  refine ((m.as_trial r).slope t (z,y)).unique ?_
  simp_rw [show ∀ s, eval (mix I G P) s (z,y) =
    ∑ j ∈ I, G j z * value (P j) s y from fun s => mix_apply _ _ _ _ _ _ _]
  simpa only [Finset.sum_fn,Pi.smul_apply,smul_eq_mul] using
    (HasDerivAt.sum (u:=I) fun j _ => (slope_cell (r j).smooth t y).const_mul (G j z))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
