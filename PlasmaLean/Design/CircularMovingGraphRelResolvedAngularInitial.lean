/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSequence
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetComparison
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetForce

/-! # The collision source and regular first derivative on the actual matched pulse -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable (d : BalancedPulse b W S w Λ L F hi rate)


def reaction₀ : Species.Phase → ℝ :=
  collision (d.evolution.run 0).source 0 d.profile.data.total

/-- The first phase derivative after removing the singular angular orbit. -/
def regularSlope : Species.Phase → ℝ :=
  reaction₀ d - advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ)
    (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))))

theorem phase_at_zero (n : ℕ) :
    (d.evolution.run n).f 0 = d.profile.data.total :=
  (d.evolution.run n).full.evolution.equation.initial (Species.streaming ..) (by norm_num)

theorem initial_mem :
    MemLp (⇑d.profile.data.total) 2 Species.ν ∧ Truncated L d.profile.data.total := by
  rw [← phase_at_zero d 0]
  exact ⟨Sample.initial_square ((d.evolution.run 0).full.evolution.box 0 (by norm_num)),
    (d.evolution.run 0).support 0 ⟨le_rfl,(d.evolution.run 0).pos.le⟩⟩

theorem reaction₀_mem : MemLp (reaction₀ d) 2 Species.ν := by
  apply collision_mem _ (by norm_num)
  rw [← phase_at_zero d 0]
  exact (d.evolution.run 0).full.evolution.box 0 (by norm_num)

theorem magnetic_cont (d : BalancedPulse b W S w Λ L F hi rate) :
    Continuous (LaunchStress.magnetic v w Λ) :=
  d.initial.field.continuous.add <|
    v.field_continuous.comp (show Continuous (fun x : Space => Λ⁻¹ • x) by fun_prop)

theorem regularSlope_mem : MemLp (regularSlope d) 2 Species.ν :=
  (reaction₀_mem d).sub ((launch_test d.profile.data).advect_mem _
    continuous_zero (magnetic_cont d))

theorem sensor_box :
    let s := Sensors.radial _ b.box F hi
    ∀ᵐ z, Box s.v.M (atPoint d.profile.data.total z) ∧
      Ceiling fuels b.P.A (atPoint d.profile.data.total z) := by
  intro s
  rw [← phase_at_zero d 0]
  exact ((d.evolution.run 0).sensors 0 ⟨le_rfl,(d.evolution.run 0).pos.le⟩).mono
    fun _ a => ⟨a.1,a.2.1⟩

theorem reaction₀_law :
    let s := Sensors.radial _ b.box F hi
    ∀ᵐ z, ∀ᵐ y ∂Species.μ, reaction₀ d (z,y) =
      s.law v.a.p b.P (atPoint d.profile.data.total z) y :=
  collision_law _ (sensor_box d) 0

theorem reaction₀_fixed (n : ℕ) (t : ℝ) :
    collision (d.evolution.run n).source t d.profile.data.total =ᵐ[Species.ν]
      reaction₀ d := collision_fixed _ (sensor_box d) _ _ _

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
