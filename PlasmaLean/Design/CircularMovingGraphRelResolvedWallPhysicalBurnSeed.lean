/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnCells
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureInitial

/-! # Exact relaxed initial densities away from the launch correction -/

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
open Stability (AtTime CellsClose homogeneous slabMeasure homogeneous_lp)
variable {Y : ℝ → RelJump.Square} {D : Set Space} {t B : ℝ}
    {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}
variable {A R n : ℝ} {z : Zone v.a c n} {s : ℝ} {U : Set Space}

theorem scalar_distribution (p : Species.Momentum) :
    part .scalar (fun q => distribution x n (p.1, q)) p.2 = distribution x n p := by
  have g : Pure .scalar (fun q => distribution x n (p.1, q)) := by
    have a := (pure_const n).weight (Angular.packets x p.1)
    convert a using 1
    funext q
    rw [Pi.mul_apply,distribution,mul_comm]
  rw [g.project,ite_eq_left rfl]

theorem seed_off (d : Loaded b W S w Λ)
    {m : Space} (h : m ∉ expand Λ W) (p : Species.Momentum) :
    radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (m, p) =
      distribution x (LaunchStress.step v (Λ⁻¹ • m)) p := by
  unfold radialSeed piece
  simp only [d.initial.exact_off m h]
  exact scalar_distribution p

theorem core_seed (d : Loaded b W S w Λ) (m : Space)
    (i : m ∈ scaledInner v.v Λ) (h : m ∉ expand Λ W) (p : Species.Momentum) :
    radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (m, p) =
      value (inventory x).profile 0 p := by
  rw [seed_off d h,radial_origin,LaunchStress.step,
    ite_eq_left (show Λ⁻¹ • m ∈ inside v from i)]

theorem shell_seed (d : Loaded b W S w Λ) (m : Space)
    (i : m ∈ scaledOuter v.v Λ \ scaledInner v.v Λ) (h : m ∉ expand Λ W)
    (p : Species.Momentum) :
    radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (m, p) =
      value (inventory y).profile 0 p := by
  rw [seed_off d h,radial_origin,LaunchStress.step,
    ite_eq_right (show Λ⁻¹ • m ∉ inside v from i.2),
    ite_eq_left (show Λ⁻¹ • m ∈ outsideRegion v from i.1),Stability.Peak.distribution_fixed x y]

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
