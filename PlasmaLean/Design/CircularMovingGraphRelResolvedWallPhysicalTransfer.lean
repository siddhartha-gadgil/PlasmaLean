/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeIdentify
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalInterval

/-! # Close the uniform phase error at every positive time including both endpoints -/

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

namespace Physical
variable (r : Physical d L hi α K)

theorem time_test (n : ∀ i, 0 ≤ α i) (φ : Weight)
    (a : Test φ) (c : ∀ i, ContDiff ℝ 2 (φ i)) :
    ContinuousOn (r.observations φ) (Icc (0 : ℝ) 10) := by
  have m : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  exact Every.rhs r.evolution.whole (by norm_num) b.box m.measurable
    ((m.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) masses_pos r.evolution.meas
    (SheetRun.cube_rates n rfl L).2.2 a c

/-- A fixed comparator and norm bound for all sufficiently fine runs
survive weak extraction at every time on a closed subinterval. The phase
representative is chosen jointly in position and momentum at that time. -/
theorem transfer (g : Fast.RadialTrial χ) (p : 0 < τ₀) (l : τ₀ < 10)
    (n : ∀ i, 0 ≤ α i)
    (bound : ∀ᶠ n in atTop, ∀ t ∈ Icc τ₀ (10 : ℝ),
      Bound (Angular.discrepancy (r.evolution.run n).f χ t) η) :
    ∀ t ∈ Icc τ₀ (10 : ℝ), ∃ f : Species.Phase → ℝ,
      Bound (f - eval χ t) η ∧ ∀ᵐ x, ∀ᵐ y ∂Species.μ, f (x, y) = r.cells t x y := by
  intro t ht
  have ih := memLp_one_iff_integrable.mp (Every.env_lp b.P b.box (Λ * b.R + 10) L 1)
  obtain ⟨f,j,k⟩ := Fast.closed_interval g.test p l ih
    (Every.env_lp _ b.box _ _ 2) (r.time_test n) (r.typical g p bound) ht
  refine ⟨f,k,?_⟩
  filter_upwards [r.identify (show t ∈ Icc (0 : ℝ) 10 from ⟨p.le.trans ht.1, ht.2⟩) j]
    with x y
  exact y.symm

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
