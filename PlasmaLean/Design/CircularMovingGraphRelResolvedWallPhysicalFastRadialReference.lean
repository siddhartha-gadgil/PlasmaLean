/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialSeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaunch
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicCell

/-! # Exact angularly averaged initial cells for each position -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Mollifier
open Pulse.Exterior

variable {τ β e K₀ w Λ c L F : ℝ} {v : Device τ β} {u : Traces v}
    {J : Gaps u} {x : Zone v.a c 1} {b : Family J x e K₀ 10} {W : Set Space}
    {S : ℝ → Ray.MatrixField}

/-- The reference law is available independently at every spatial point,
with the initial angular average and the common physical support radius. -/
theorem reference (d : Loaded b W S w Λ) (ql : b.Q ≤ L)
    (hi : Rel.Collision.A+7000 ≤ F) (z : Space) :
    ∃ Y V, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Y V ∧
      (∀ y, value Y 0 y = radialSeed x e (J.state w Λ (S (w/Λ))) (z,y)) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 10 → ∀ p, b.Q < ‖p‖ → Y i (t,p) = 0 := by
  obtain ⟨f,h,sm,inv,cap,box⟩ := radial_seed d.profile.data z
  obtain ⟨u,l,_,_,_,p,_,m,_⟩ := b.compatible
  have r : b.Rₘ ≤ b.Q := l.trans m
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨Y,V,k,i,j⟩ := Isotropic.reference v.a f sm inv
    (fun y n => cap y fun t => n (closedBall_subset_closedBall r t))
    (fun y => (box y).trans u) (p.le.trans m) ql b.box hi a
  exact ⟨Y,V,k,fun y => (i y.1 y.2).trans (h _),j⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
