/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailInput

/-! # Square integrability of the forced phase response at arbitrary exposure -/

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

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

variable (d : BalancedPulse b W S w Λ L F hi rate)

variable {f g : Species.Phase → ℝ}

def scattering (f : Species.Phase → ℝ) :=
  collision (d.evolution.run 0).source 0 (data f)

def transport (_d : BalancedPulse b W S w Λ L F hi rate) (f : Species.Phase → ℝ) :=
  advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) f

theorem cost_scattering : ∃ k ≥ (0:ℝ), ∀ {f g : Species.Phase → ℝ},
    Input L f → Input L g →
    Angular.Bound (scattering d f - scattering d g) (k * Angular.size (f-g)) := by
  obtain ⟨k,p,y⟩ := Angular.cost (q:=charges (chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss + Sensors.shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)
  refine ⟨k,p,?_⟩
  intro f g a c
  have e : Angular.size (f-g) = Angular.size (⇑(data f) - ⇑(data g)) := by
    rw [Angular.size,Angular.size,eLpNorm_congr_ae (a.ae.sub c.ae)]
  rw [e]
  exact y (d.evolution.run 0).source 0 _ _ a.mem c.mem a.truncated c.truncated

theorem scattering_mem (a : Input L f) : MemLp (scattering d f) 2 Species.ν := by
  obtain ⟨k,p,y⟩ := cost_scattering d
  have l := (y a (orbit_input d le_rfl)).mem
  have z : data (orbit d 0) = d.profile.data.total := by
    apply Lp.ext
    exact (datum_ae (orbit_mem d 1 le_rfl)).trans
      (by rw [orbit_zero]; exact EventuallyEq.symm d.profile.data.law)
  have j : scattering d (orbit d 0) = reaction₀ d := by rw [scattering,z]; rfl
  rw [j] at l
  simpa only [sub_add_cancel] using l.add (reaction₀_mem d)

theorem transport_mem (a : Input L f) : MemLp (transport d f) 2 Species.ν :=
  a.test.advect_mem _ continuous_zero (magnetic_cont d)

theorem input_drive (a : Input L f) : MemLp (drive d f) 2 Species.ν :=
  (scattering_mem d a).sub (transport_mem d a)

theorem drive_mem (h : 0 ≤ s) : MemLp (drive d (orbit d s)) 2 Species.ν :=
  input_drive d (orbit_input d h)

theorem resting_drive_mem : MemLp (drive d (resting d)) 2 Species.ν :=
  input_drive d (resting_input d)

theorem source_ae (h : 0 ≤ s) : ⇑(source d s) =ᵐ[Species.ν] drive d (orbit d s) :=
  pack_ae (drive_mem d h)

theorem finalSource_ae : ⇑(finalSource d) =ᵐ[Species.ν] drive d (resting d) :=
  pack_ae (resting_drive_mem d)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
