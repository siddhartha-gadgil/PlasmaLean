/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveIncrement
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockApprox

/-! # The release source on a fixed physical device -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

variable (r : Physical d L hi a K₀)

/-- The release source. Its value in phase space is independent of the chosen run. -/
def launchReaction : Species.Phase → ℝ :=
  collision (r.evolution.run 0).source 0 d.profile.data.total

/-- The first phase derivative after removing the singular angular orbit. -/
def driver : Species.Phase → ℝ :=
  launchReaction r - advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ)
    (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))))

theorem phase_at_zero (n : ℕ) :
    (r.evolution.run n).f 0 = d.profile.data.total :=
  (r.evolution.run n).full.evolution.equation.initial (Species.streaming ..) (by norm_num)

include r in
theorem initial_mem :
    MemLp (⇑d.profile.data.total) 2 Species.ν ∧ Truncated L d.profile.data.total := by
  rw [← phase_at_zero r 0]
  exact ⟨Sample.initial_square ((r.evolution.run 0).full.evolution.box 0 (by norm_num)),
    (r.evolution.run 0).support 0 ⟨le_rfl,(r.evolution.run 0).pos.le⟩⟩

theorem launchReaction_mem : MemLp (launchReaction r) 2 Species.ν := by
  apply collision_mem _ (by norm_num)
  rw [← phase_at_zero r 0]
  exact (r.evolution.run 0).full.evolution.box 0 (by norm_num)

theorem magnet_cont (d : Loaded b W S w Λ) :
    Continuous (LaunchStress.magnetic v w Λ) :=
  d.initial.field.continuous.add <|
    v.field_continuous.comp (show Continuous (fun x : Space => Λ⁻¹ • x) by fun_prop)

theorem driver_mem : MemLp (driver r) 2 Species.ν :=
  (launchReaction_mem r).sub ((launch_test d.profile.data).advect_mem _
    continuous_zero (magnet_cont d))

include r in
theorem sensor_box :
    let s := Sensors.radial _ b.box F hi
    ∀ᵐ z, Box s.v.M (atPoint d.profile.data.total z) ∧
      Ceiling fuels b.P.A (atPoint d.profile.data.total z) := by
  intro s
  rw [← phase_at_zero r 0]
  exact ((r.evolution.run 0).sensors 0 ⟨le_rfl,(r.evolution.run 0).pos.le⟩).mono
    fun _ a => ⟨a.1,a.2.1⟩

theorem launchReaction_law :
    let s := Sensors.radial _ b.box F hi
    ∀ᵐ z, ∀ᵐ y ∂Species.μ, launchReaction r (z,y) =
      s.law v.a.p b.P (atPoint d.profile.data.total z) y :=
  collision_law _ (sensor_box r) 0

theorem launchReaction_fixed (r' : Physical d L hi α K) (n : ℕ) (t : ℝ) :
    collision (r'.evolution.run n).source t d.profile.data.total =ᵐ[Species.ν]
      launchReaction r := collision_fixed _ (sensor_box r) _ _ _

theorem initial_truncated :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) 1, Truncated L ((r.evolution.run n).f s) := by
  filter_upwards [r.evolution.reach 1 (by norm_num)] with n j s hs
  exact (r.evolution.run n).support s (Icc_subset_Icc_right j hs)

theorem driver_fixed (r' : Physical d L hi α K) :
    driver r' =ᵐ[Species.ν] driver r :=
  (launchReaction_fixed r r' 0 0).sub EventuallyEq.rfl

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
