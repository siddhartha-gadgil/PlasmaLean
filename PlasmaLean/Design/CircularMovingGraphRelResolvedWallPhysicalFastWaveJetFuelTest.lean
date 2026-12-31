/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelOrbit

/-! # Commutation with the release Lorentz drift -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

variable (d : Loaded b W S w Λ) (hL : b.Q ≤ L)

include hL in
theorem orbit_input (h : 0 ≤ s) : Input L (orbit d s) := by
  refine ⟨orbit_test d h,?_⟩
  obtain ⟨A,_,a⟩ := angular_cylinder d.profile.data
  intro z m
  have p : z ∈ Angular.cylinder A b.Rₘ := by
    by_contra n
    exact m (a _ _ z n).1
  exact (mem_closedBall_zero_iff.mp p.2.2).trans (margin hL)

include hL in
theorem resting_input : Input L (resting d) := by
  refine ⟨resting_test d,?_⟩
  obtain ⟨A,_,h⟩ := piece_ball d.profile.data
  rintro ⟨z,i,p⟩ m
  by_cases l : i = 1
  · subst i
    exact (h .scalar 1 z p m).2.trans (margin hL)
  simp only [resting,ite_eq_right l,← orbit_zero d] at m
  exact (orbit_input d hL le_rfl).cap _ m

theorem transport_eq (h : 0 ≤ s) (z : Species.Phase) :
    transport d (orbit d s) z =
      transport d (resting d) z + Real.exp (-(6/‖z.2.2‖^3)*s) *
        (transport d (orbit d 0) z - transport d (resting d) z) := by
  let D := Angular.drift (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) z
  have i := line_derivative z D (resting_test d)
  have y := line_derivative z D (orbit_test d le_rfl)
  have a := along_drift s z (chargeUnit ε) (LaunchStress.magnetic v w Λ)
  have l := i.add (a.mul (y.sub i))
  have k := line_derivative z D (orbit_test d h)
  simp only [Pi.add_def,Pi.mul_def,Pi.sub_def,zero_mul,zero_add] at l
  rw [show (fun r : ℝ => orbit d s (line z D r)) = _
    from funext fun r => orbit_eq d s (line z D r)] at k
  rw [show line z (Angular.drift (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) z) 0 = z by
    simp [Exposure.line] ] at l
  exact k.unique l

theorem outside {f : Species.Phase → ℝ} (h : Input L f)
    {z : Species.Phase} (k : ¬ ‖z.2.2‖ ≤ L) :
    f z = 0 ∧ transport d f z = 0 := by
  have i : IsClosed {z : Species.Phase | ‖z.2.2‖ ≤ L} :=
    isClosed_le continuous_snd.snd.norm continuous_const
  have a (y : Species.Phase) (v : ¬ ‖y.2.2‖ ≤ L) : f y = 0 :=
    Classical.byContradiction fun p => v (h.cap y p)
  refine ⟨a _ k,?_⟩
  rw [transport,Angular.advect,derivative_outside i a k]
  rfl

include hL in
theorem tritium_only (z : Species.Phase) (g : ¬(z.2.1 = 1 ∧ 0 < ‖z.2.2‖ ∧ ‖z.2.2‖ ≤ L)) :
    orbit d 0 z = resting d z ∧
      transport d (orbit d 0) z = transport d (resting d) z := by
  by_cases n : z.2.1 = 1
  · by_cases m : z.2.2 = 0
    · rcases z with ⟨x₀,i,p⟩
      change i = 1 at n
      change p = 0 at m
      subst i p
      constructor
      · rw [orbit_zero]
        simp [resting,piece,Angular.part,Angular.mean,Angular.cross,odd,average_at_zero]
      simp [transport,Angular.advect,Angular.drift,Average.V,Fields.cross]
      rw [show ((0,0) : Space × Space) = 0 by rfl,map_zero,map_zero]
    have v : ¬ ‖z.2.2‖ ≤ L := fun t => g ⟨n,norm_pos_iff.mpr m,t⟩
    obtain ⟨h,k⟩ := outside d (orbit_input d hL le_rfl) v
    obtain ⟨a,b⟩ := outside d (resting_input d hL) v
    exact ⟨h.trans a.symm,k.trans b.symm⟩

  rw [orbit_zero]
  refine ⟨by rw [resting,ite_eq_right n],?_⟩
  have j : Angular.slot (resting d) z.2.1 =
      Angular.slot (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) z.2.1 := by
    funext y
    simp only [Angular.slot,resting,ite_eq_right n]
  rw [transport,Angular.advect,Angular.advect,Angular.derivative,Angular.derivative,j]
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
