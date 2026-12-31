/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceResidual

/-! # Approximate local evolution with error proportional to the interpolation scale -/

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

theorem mesh_error (d : Loaded b W S w Λ) (a : Λ * b.R ≤ R)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (i : ∀ z y, value (P z) 0 y =
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ))) (z, y)) :
    ∃ T ≥ (0 : ℝ), ∀ {C h : ℝ} {I G}, h ∈ Ioc (0 : ℝ) 1 → Mesh R h I G C →
      LocalError d L hi (T * h) (mix I G P) := by
  obtain ⟨ρ,p,j⟩ := spatial_price d L hi
  obtain ⟨K,k,l⟩ := local_price b L hi
  let V := Real.sqrt (volume.real (closedBall (0:Space) (R+2)))
  have v : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨V*((K+1)*ρ),by positivity,?_⟩
  intro C h I G u m
  have e := j r i
  have z := u.1.le
  refine ⟨m.as_trial r,?_,fun t ht => m.truncated r ht,?_⟩
  · refine (initial_bound d a m r i p.le e z).mono ?_
    change V*(ρ*h) ≤ V*((K+1)*ρ)*h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left p.le (le_add_of_nonneg_left k)) v) z
  intro s t ht
  refine (space_residual d a m r i p.le e k l z s ht).mono ?_
  change V*((K+1)*(ρ*h)) ≤ V*((K+1)*ρ)*h
  exact le_of_eq (by ring)

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
