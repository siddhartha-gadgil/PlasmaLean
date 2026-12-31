/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimOff

/-! # All non-tritium terms are invariant on the cold strip -/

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
variable (a : Spectrum) (r : Physical d L hi α K) (hL : b.Q ≤ L)
include hL in
theorem driver_ae (h : 0 ≤ s) :
    ⇑(orbitDrive r a s) =ᵐ[Species.ν] drive r (seedAt a d s) := by
  have w : orbitDrive r a s = pack (drive r (seedAt a d s)) := by
    unfold orbitDrive seedAt
    split <;> rfl
  rw [w]
  exact pack_ae (input_drive r hL (seed_input a d hL h))

def instant (s t : ℝ) :=
  a.kernel (chargeUnit ε) L t (orbitDrive r a s)

def steady (s t : ℝ) :=
  (a.mask t).transform (orbitDrive r a s) + pack (Tritium.screen 1 (drift a d s t))

include hL in
theorem current_steady (h : 0 ≤ s) (t : ℝ) :
    Exposure.current (chargeUnit ε) L (steady a r s t) = instant a r s t + spatial a d L s t := by
  rw [steady,map_add,current_pack _ _ (Tritium.screen_mem _ (drift_mem a d hL h t))]
  rfl

include hL in
theorem steady_ae (h : 0 ≤ s) (t : ℝ) (g : Inactive r δ) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ → ∀ᵐ y ∂Species.μ,
      steady a r s t (z,y) = if y.1 = 1 then 0 else -(drift a d s t (z,y)) := by
  filter_upwards [g a s h,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add ((a.mask t).transform (orbitDrive r a s))
      (pack (Tritium.screen 1 (drift a d s t)))),
    Measure.ae_ae_of_ae_prod ((a.mask t).ae (orbitDrive r a s)),
    Measure.ae_ae_of_ae_prod (pack_ae (Tritium.screen_mem _ (drift_mem a d hL h t))),
    Measure.ae_ae_of_ae_prod (driver_ae a r hL h)] with z i l m n q u
  filter_upwards [i u,l,m,n,q] with y c v f r w
  rw [steady,v,Pi.add_apply,r,f,w,drive,Pi.sub_apply,c]
  by_cases e : y.1 = 1 <;> simp [Tritium.screen,e,drift,transport]

variable (d : Loaded b W S w Λ)

theorem drift_eq (f : a.Fixed) (s t : ℝ) (z : Space)
    (y : Species.Momentum) (m : y.1 ≠ 1) :
    drift a d s t (z,y) = drift Spectrum.base d 0 0 (z,y) := by
  have E (a' : Spectrum) (s : ℝ) :
      Angular.slot (seedAt a' d s) y.1 =
      Angular.slot (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) y.1 :=
    funext fun _ => seed_eq a' d s _ m
  simp only [drift,transport,Angular.advect,Angular.derivative,E]
  by_cases k : 3 ≤ y.1
  · have u : Angular.slot (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) y.1 = 0 := by
      funext j
      have i : y.1 = 3 ∨ y.1 = 4 ∨ y.1 = 5 := by omega
      rcases i with l|l|l <;> rw [l] <;> rfl
    rw [u,fderiv_zero]
    simp
  have u : y.1 = 0 ∨ y.1 = 2 := by omega
  simp [Spectrum.multiplier,(f _ u).1,(f _ u).2,Spectrum.base,Spectrum.finite]

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
