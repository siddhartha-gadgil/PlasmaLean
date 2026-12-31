/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceFlow

/-! # Vacuum cells remain at rest -/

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

theorem empty_reference (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L 0 0 := by
  obtain ⟨a⟩ := b.source F hi
  refine ⟨fun _ => contDiff_const,
    fun _ => HasCompactSupport.intro isCompact_empty (fun _ _ => rfl),
    fun _ _ _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro t _
    exact Lp.coeFn_zero ..
  · intro t _
    have z : gainFor b hi t 0 = 0 := a.zero t
    change ∀ᵐ y ∂Species.μ, dt 0 t y =
      gainFor b hi t 0 y - (b.P.loss+shift b.P)*(0 : Cell) y
    rw [z]
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y l
    simp [dt]
  · exact fun _ _ => (MemLp.zero ..).ae_eq (Lp.coeFn_zero ..).symm
  intro t _
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y l _
  exact l

theorem flow_zero (r : ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L Y U)
    (i : ∀ y, value Y 0 y = 0) (p : t ∈ Icc 0 10) :
    eLpNorm (value Y t) 2 Species.μ = 0 ∧
      (t ∈ Ioo 0 10 → eLpNorm (dt Y t) 2 Species.μ = 0) := by
  obtain ⟨K,_,e⟩ := costAt b L hi
  obtain ⟨a,c⟩ := flow_cost e r (empty_reference b L hi) p
  have q (t) : value 0 t = 0 := rfl
  have j : dt 0 t = 0 := by ext y; simp [dt]
  have g : value Y 0 = 0 := funext i
  simp only [q,g,sub_zero,eLpNorm_zero,zero_mul,nonpos_iff_eq_zero] at a
  refine ⟨a,fun h => ?_⟩
  simpa [j,q,a] using c h

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
