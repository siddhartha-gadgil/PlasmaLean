/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimTransport

/-! # Common reaction-free strip throughout the limiting angular packet -/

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
variable (a : Spectrum) (d : Loaded b W S w Λ)
theorem seed_sensors (hL : b.Q ≤ L) (hi : Rel.Collision.A+7000 ≤ F) (h : 0 ≤ s) :
    let y := Sensors.radial _ b.box F hi
    ∀ᵐ z, Box y.v.M (atPoint (data (seedAt a d s)) z) ∧
      Ceiling Mild.fuels b.P.A (atPoint (data (seedAt a d s)) z) := by
  intro y
  have j : b.C*b.K ≤ b.P.A + 10*b.N :=
    b.compatible.1.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) b.compatible.2.2.2.2.2.2.1))
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (data (seedAt a d s)),
    Measure.ae_ae_of_ae_prod (datum_ae ((seed_input a d hL h).test.continuous.memLp_of_hasCompactSupport (seed_input a d hL h).test.compact))] with z f g
  have e : ∀ᵐ y ∂Species.μ, atPoint (data (seedAt a d s)) z y = seedAt a d s (z,y) :=
    EventuallyEq.trans f g
  constructor
  · filter_upwards [e] with p q
    rw [q]
    exact ⟨(seed_cap a d h _).1,(seed_cap a d h _).2.trans j⟩
  filter_upwards [e] with p q _
  rw [q]
  exact ⟨(seed_cap a d h _).1,(seed_cap a d h _).2.trans b.compatible.1⟩

variable {d}

def Inactive (r : Physical d L hi α K) (δ : ℝ) : Prop :=
  ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ∀ᵐ z, gasFraction v w Λ z ≤ δ →
    ∀ᵐ p ∂Species.μ, scattering r (seedAt a d s) (z,p) = 0

theorem inactive (r : Physical d L hi α K) (hL : b.Q ≤ L) :
    ∃ δ > (0:ℝ), Inactive r δ := by
  obtain ⟨δ,p,u⟩ := Release.low_electrons b
  refine ⟨δ,p,?_⟩
  intro a s hs
  let G := Sensors.radial _ b.box F hi
  let U := data (seedAt a d s)
  have j := seed_sensors a d hL hi hs
  have c : ∀ᵐ z, ∀ᵐ y ∂Species.μ, scattering r (seedAt a d s) (z,y) =
      G.law v.a.p b.P (atPoint U z) y :=
    collision_law (r.evolution.run 0).source j 0
  filter_upwards [u r,c,j,sensor_box r,RelFiber.curry_ae ENNReal.one_ne_top d.profile.data.total,
    Measure.ae_ae_of_ae_prod d.profile.data.law,
    RelFiber.curry_ae ENNReal.one_ne_top U,Measure.ae_ae_of_ae_prod (seed_input a d hL hs).ae]
    with z m h i k w y f g hz
  have l : G.v.electrons (atPoint U z) = G.v.electrons (atPoint d.profile.data.total z) := by
    rw [← G.v.electrons_eq i.1,← G.v.electrons_eq k.1,(G.counts i.1 2).1,(G.counts k.1 2).1]
    apply integral_congr_ae
    filter_upwards [species_ae (EventuallyEq.trans w y) 2,species_ae (EventuallyEq.trans f g) 2]
      with p v j
    change atPoint U z (2,p) = seedAt a d s (z,2,p) at j
    change atPoint d.profile.data.total z (2,p) = _ at v
    rw [j,seed_eq a d s (z,2,p) (by norm_num),v]
  have j : (G.v.electrons (atPoint U z)-0.6)*(0.15)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (l.le.trans (m hz))) (by positivity)
  filter_upwards [h] with y e
  rw [e,Sensors.law,Rel.Transfer.Window.physicalGate,
    Real.smoothTransition.zero_of_nonpos j,mul_zero,zero_mul,zero_mul,zero_mul]

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
