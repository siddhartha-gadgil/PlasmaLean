/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimGuard

/-! # Instantaneous measured moments equal the static jet plus one pressure divergence -/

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

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (r : Physical d L hi α K) (hL : b.Q ≤ L)

theorem base_instant : instant Spectrum.base r 0 0 = baseline r := by
  have v : data (Spectral.orbit d 0) = d.profile.data.total := by
    apply Lp.ext
    exact (datum_ae (Spectral.orbit_mem d 1 le_rfl)).trans
      (by rw [Spectral.orbit_zero]; exact EventuallyEq.symm d.profile.data.law)
  have z : orbitDrive r Spectrum.base 0 = pack (driver r) := by
    simp only [orbitDrive,Spectrum.base,Spectrum.finite,Set.notMem_empty,ite_false,mul_zero]
    rw [Spectral.source,Spectral.drive,Spectral.scattering,v,Spectral.orbit_zero]
    rfl
  rw [instant,z]
  exact kernel_idle r (by simp [Spectrum.base,Spectrum.finite]) 0

include hL in
theorem steady_eq (f : a.Fixed) (h : 0 ≤ s) (t : ℝ) (g : Inactive r δ) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ →
      (instant a r s t + spatial a d L s t) z =
      (instant Spectrum.base r 0 0 + spatial Spectrum.base d L 0 0) z := by
  rw [← current_steady a r hL h t,← current_steady Spectrum.base r hL le_rfl 0]
  filter_upwards [steady_ae a r hL h t g,steady_ae Spectrum.base r hL le_rfl 0 g,
    Spectrum.current_ae (chargeUnit ε) L (steady a r s t),
    Spectrum.current_ae (chargeUnit ε) L (steady Spectrum.base r 0 0)] with z l u i j m
  rw [i,j,currentPart,currentPart]
  refine integral_congr_ae ?_
  filter_upwards [l m,u m] with y p q
  rw [p,q]
  by_cases e : y.1 = 1
  · rw [ite_eq_left e,ite_eq_left e]
  rw [drift_eq a d f s t z y e]

include hL in
theorem correction_eq (f : a.Fixed) (h : 0 ≤ s) (t : ℝ) (g : Inactive r δ)
    (e : Space) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ →
      Sensor.direction e (instant a r s t z) = Sensor.direction e (baseline r z) -
        chargeUnit ε * fieldDiv (correction a d s t e) z := by
  have j := steady_eq r hL f h t g
  rw [base_instant r] at j
  filter_upwards [j,Lp.coeFn_add (instant a r s t) (spatial a d L s t),
    Lp.coeFn_add (baseline r) (spatial Spectrum.base d L 0 0),spatial_eq a d hL h t e,
    spatial_eq Spectrum.base d hL le_rfl 0 e] with z y l m u v i
  have w := congrArg (Sensor.direction e) (y i)
  rw [l,m,Pi.add_apply,Pi.add_apply,map_add,map_add,u,v] at w
  rw [correction]
  erw [Plane.div_diff ((packet_smooth a d h t e).differentiable one_ne_zero z)
    ((packet_smooth Spectrum.base d le_rfl 0 e).differentiable one_ne_zero z)]
  linarith only [w]

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
