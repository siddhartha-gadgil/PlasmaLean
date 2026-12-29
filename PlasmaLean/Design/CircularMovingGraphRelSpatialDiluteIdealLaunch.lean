/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealStable

/-! # The recorded diluted pulse starts at a linearly stable ideal equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Bath.Burn.Rel.Einstein Grey Device Device.LaunchSI
open WallLinear WallClose

variable {τ b c a ρ H h δ e Bmax η minD Z F : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}

/-- The unforced linear ideal problem at this measured launch. The two
positive inertia coefficients and the adiabatic exponent are free. This
does not linearize the subsequent kinetic or controller equations. -/
structure LinearLaunch (w : Sample d x y a α draw) : Prop where
  scale : 0 < a
  length : 0 < LaunchSI.size a w.Λ
  electric : DiluteMaxwell.electric a w.run 0 = 0
  launch : d.DiluteLaunch a w.Λ (DiluteMaxwell.magnetic a w.run 0) length
  stress : ∀ᵐ z, ∀ X Y, physicalStress w.run 0 X Y z = d.launchPressure a w.Λ z * ⟪X,Y⟫
  core : ∀ X Y, tensor a x X Y = (512696.52288/a^2)*⟪X,Y⟫
  middle : ∀ X Y, tensor a y X Y = (461426.870592/a^2)*⟪X,Y⟫
  stable : ∀ γ r s : ℝ, 0 < γ → 0 < r → 0 < s →
    ∃ S : ShiftCompletion (WallLinear.mass d.i d.o d.Ψ d.v r s) (WallLinear.action d.wall γ) 1,
    ∃ m : WallLinear.Evolution d.wall S, Dilated.Physical.Stable m length a

theorem Whole.linear (q : Whole w ρ H h δ e Bmax η minD Z F) : LinearLaunch w := by
  have k := q.exterior.protected_pulse
  refine ⟨k.scale,LaunchSI.size_pos k.scale k.positive,k.electric,k.launch,k.stress,?_,?_,?_⟩
  · intro X Y
    rw [tensor_value,mul_one]
  · intro X Y
    rw [tensor_value]
    ring
  intro γ r s hg hr hs
  obtain ⟨S,m,_⟩ := d.ideal γ r s hg hr hs
  exact ⟨S,m,Dilated.Physical.stable m _ k.scale hr hs⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
