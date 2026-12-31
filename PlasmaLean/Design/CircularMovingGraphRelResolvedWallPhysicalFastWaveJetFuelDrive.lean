/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelTest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelSensors

/-! # The launch drive on the tritium orbit -/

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

variable (r : Physical d L hi α K) (hL : b.Q ≤ L) {f g : Species.Phase → ℝ}

def scattering (f : Species.Phase → ℝ) :=
  collision (r.evolution.run 0).source 0 (data f)

def drive (f : Species.Phase → ℝ) := scattering r f - transport d f

def source (s : ℝ) : PhaseHilbert := pack (drive r (orbit d s))

def finalSource : PhaseHilbert := pack (drive r (resting d))

include r in
theorem cost_scattering : ∃ k ≥ (0:ℝ), ∀ {f g : Species.Phase → ℝ},
    Input L f → Input L g →
    Angular.Bound (scattering r f - scattering r g) (k * Angular.size (f-g)) := by
  obtain ⟨k,p,y⟩ := Angular.cost (q:=charges (chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss + Sensors.shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)
  refine ⟨k,p,?_⟩
  intro f g a c
  have e : Angular.size (f-g) = Angular.size (⇑(data f) - ⇑(data g)) := by
    rw [Angular.size,Angular.size,eLpNorm_congr_ae (a.ae.sub c.ae)]
  rw [e]
  exact y (r.evolution.run 0).source 0 _ _ a.mem c.mem a.truncated c.truncated

include hL in
theorem scattering_mem (a : Input L f) : MemLp (scattering r f) 2 Species.ν := by
  obtain ⟨k,p,y⟩ := cost_scattering r
  have l := (y a (orbit_input d hL le_rfl)).mem
  have z : data (orbit d 0) = d.profile.data.total := by
    apply Lp.ext
    exact (datum_ae (orbit_mem d 1 le_rfl)).trans
      (by rw [orbit_zero]; exact EventuallyEq.symm d.profile.data.law)
  have j : scattering r (orbit d 0) = launchReaction r := by rw [scattering,z]; rfl
  rw [j] at l
  simpa only [sub_add_cancel] using l.add (launchReaction_mem r)

theorem transport_mem (d : Loaded b W S w Λ) (a : Input L f) : MemLp (transport d f) 2 Species.ν :=
  a.test.advect_mem _ continuous_zero (magnet_cont d)

include hL in
theorem input_drive (a : Input L f) : MemLp (drive r f) 2 Species.ν :=
  (scattering_mem r hL a).sub (transport_mem d a)

include hL in
theorem drive_mem (h : 0 ≤ s) : MemLp (drive r (orbit d s)) 2 Species.ν :=
  input_drive r hL (orbit_input d hL h)

include hL in
theorem resting_drive_mem : MemLp (drive r (resting d)) 2 Species.ν :=
  input_drive r hL (resting_input d hL)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
