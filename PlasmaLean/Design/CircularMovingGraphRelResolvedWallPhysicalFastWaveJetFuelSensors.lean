/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelOrbit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialCap

/-! # Sensor bounds uniform along the tritium orbit -/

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

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
variable (d : Loaded b W S w Λ)

theorem resting_bound (z : Species.Phase) :
    resting d z ∈ Icc 0 (b.C*b.K) ∧
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z ≤ 48 * resting d z := by
  rcases z with ⟨z,i,p⟩
  by_cases a : i = 1
  · subst i
    exact scalar_cap (launch_split x _ _ z 1) (Tritium.even_T x _ _ z)
      (fun q => d.initial.cap (z,1,q)) p
  simp only [resting,a,ite_false]
  have j := d.initial.cap (z,i,p)
  exact ⟨j,by linarith only [j.1]⟩

theorem fuel_cap (a : 0 ≤ s) (z : Species.Phase) :
    orbit d s z ∈ Icc 0 (b.C*b.K) := by
  rw [orbit_eq d,orbit_zero]
  let r := Real.exp (-(6/‖z.2.2‖^3)*s)
  have h : 0 < r := Real.exp_pos _
  have j : r ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) a)
  have k := (resting_bound d z).1
  have l := d.initial.cap z
  exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr j) k.1,mul_nonneg h.le l.1],
    by linarith only [mul_le_mul_of_nonneg_left k.2 (sub_nonneg.mpr j),
      mul_le_mul_of_nonneg_left l.2 h.le]⟩

theorem orbit_sensors (hi : Rel.Collision.A+7000 ≤ F) (a : 0 ≤ s) :
    let y := Sensors.radial _ b.box F hi
    ∀ᵐ z, Box y.v.M (atPoint (data (orbit d s)) z) ∧
      Ceiling Mild.fuels b.P.A (atPoint (data (orbit d s)) z) := by
  intro y
  have j : b.C*b.K ≤ b.P.A + 10*b.N :=
    b.compatible.1.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) b.compatible.2.2.2.2.2.2.1))
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (data (orbit d s)),
    Measure.ae_ae_of_ae_prod (datum_ae (orbit_mem d 1 a))] with z f g
  have e : ∀ᵐ y ∂Species.μ, atPoint (data (orbit d s)) z y = orbit d s (z,y) :=
    EventuallyEq.trans f g
  constructor
  · filter_upwards [e] with p q
    rw [q]
    exact ⟨(fuel_cap d a _).1,(fuel_cap d a _).2.trans j⟩
  filter_upwards [e] with p q _
  rw [q]
  exact ⟨(fuel_cap d a _).1,(fuel_cap d a _).2.trans b.compatible.1⟩
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
