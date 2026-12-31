/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceDefect

/-! # Pointwise estimates for interpolating both the profile and its derivative -/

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

theorem interpolation
    (d : Loaded b W S w Λ) (a : Λ * b.R ≤ R) (m : Mesh R h I G C)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (i : ∀ z y, value (P z) 0 y =
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ))) (z, y))
    (p : 0 ≤ ρ) (j : ∀ z z' : Space, ∀ t ∈ Icc (0 : ℝ) 10,
      eLpNorm (value (P z) t - value (P z') t) 2 Species.μ ≤
        ENNReal.ofReal (ρ * dist z z') ∧
      (t ∈ Ioo 0 10 → eLpNorm (dt (P z) t - dt (P z') t) 2 Species.μ ≤
        ENNReal.ofReal (ρ * dist z z')))
    (ht : t ∈ Icc 0 10) (z : Space) :
    eLpNorm ((fun y => eval (mix I G P) t (z, y)) - value (P z) t) 2 Species.μ ≤
      ENNReal.ofReal ((closedBall 0 (R + 2)).indicator (fun _ => ρ * h) z) ∧
    (t ∈ Ioo 0 10 →
      eLpNorm ((fun y => timeSlope (mix I G P) t (z, y)) - dt (P z) t) 2 Species.μ ≤
        ENNReal.ofReal ((closedBall 0 (R + 2)).indicator (fun _ => ρ * h) z)) := by
  have v (y : Space) (q : R < ‖y‖) := flow_zero (r y)
    (fun w => (i y w).trans (seed_zero d (a.trans_lt q) w)) ht
  constructor
  · rw [snapshot]
    exact m.localized (fun j => value (P j) t) p
      (fun z z' => (j z z' t ht).1) (fun z q => (v z q).1) z
  intro w
  rw [m.time r]
  exact m.localized (fun j => dt (P j) t) p
    (fun z z' => (j z z' t ht).2 w) (fun z q => (v z q).2 w) z

theorem initial_bound
    (d : Loaded b W S w Λ) (a : Λ * b.R ≤ R) (m : Mesh R h I G C)
    (r : ∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z))
    (i : ∀ z y, value (P z) 0 y =
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ))) (z, y))
    (p : 0 ≤ ρ) (j : ∀ z z' : Space, ∀ t ∈ Icc (0 : ℝ) 10,
      eLpNorm (value (P z) t - value (P z') t) 2 Species.μ ≤
        ENNReal.ofReal (ρ * dist z z') ∧
      (t ∈ Ioo 0 10 → eLpNorm (dt (P z) t - dt (P z') t) 2 Species.μ ≤
        ENNReal.ofReal (ρ * dist z z')))
    (q : 0 ≤ h) :
    Bound (eval (mix I G P) 0 -
      radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ))))
      (Real.sqrt (volume.real (closedBall (0 : Space) (R + 2))) * (ρ * h)) := by
  have s := m.as_trial r
  have g : AEStronglyMeasurable
      (radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ)))) Species.ν :=
    (scalar_mem d.profile.data).aestronglyMeasurable
  refine section_bound ((s.test.eval_cont 0).aestronglyMeasurable.sub g)
    measurableSet_closedBall measure_closedBall_lt_top.ne (mul_nonneg p q) ?_
  filter_upwards with z
  have j := (interpolation d a m r i p j (show (0:ℝ) ∈ Icc 0 10 by norm_num) z).1
  rw [show value (P z) 0 = (fun y =>
    radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w / Λ))) (z,y)) from funext (i z)] at j
  exact j

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
