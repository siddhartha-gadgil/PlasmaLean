/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumShape

/-! # The exact launched phase density has the required dipole and a strict witness -/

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


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

variable {a : Preparation} {q R C K : ℝ} {Ω : Set Space} {Y : Data}
    {X : Zone a c 1} {z : Space}

theorem at_slot (f : Species.Phase → ℝ) (z : Space) (i : Fin 6)
    (h : Continuous (fun y : Space × Space => f (y.1,i,y.2))) :
    Continuous (fun p => f (z,i,p)) := by
  have v : Continuous (fun p : Space => (z,p)) := continuous_const.prodMk continuous_id
  exact h.comp v

theorem launch_slot (b : SpatialLaunch X q R C K Ω Y) (z : Space) (i : Fin 6) :
    Continuous (fun p => launch X q Y (z,i,p)) ∧ Integrable (fun p => launch X q Y (z,i,p)) := by
  have r := at_slot (launch X q Y) z i (b.smooth i).smooth.continuous
  refine ⟨r,r.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) ?_)⟩
  intro p h
  exact not_ne_iff.mp fun e => h (mem_closedBall_zero_iff.mpr (b.support (z,i,p) e).2)

theorem launch_fuel (b : SpatialLaunch X q R C K Ω Y) (h : 0 < q)
    (l : 0.99 ≤ Y.scale z) (j : Y.current z ≠ 0) :
    Fuel (fun p => launch X q Y (z,0,p)) (fun p => launch X q Y (z,1,p))
      (weightD X q (Y.scale z)) (Y.current z) := by
  have r : 0 < Y.scale z := by linarith only [l]
  have i := launch_slot b z 0
  have k := launch_slot b z 1
  refine ⟨i.2,k.2,k.1,?_,?_,?_,?_,?_,fun p => (b.cap (z,1,p)).1,?_⟩
  · have g := (calibrated X).D.packet.c
    have s : Continuous (fun p : Space => (Y.scale z)⁻¹ • p) := by fun_prop
    unfold weightD
    exact (continuous_const.mul (g.comp s)).mul continuous_const
  · intro p
    change piece X q Y .dipole 0 z p = _
    rw [dipole_D]
    simp only [weightD,strength,Moments.deuteron,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm p (Y.current z)]
    ring
  · intro p
    have g := dipole_rest (i:=1) X q Y z p (by decide) (by decide)
    change (launch X q Y (z,1,p) - launch X q Y (z,1,-p))/2 = 0 at g
    linarith only [g]
  · intro p p' a
    rw [weightD,weightD,deuterium X ((Y.scale z)⁻¹ • p) ((Y.scale z)⁻¹ • p')
      (by rw [norm_smul,norm_smul,a])]
  · intro p
    exact mul_nonneg (mul_nonneg (by positivity) ((calibrated X).D.packet.p _))
      (mul_nonneg (strength_pos X h r).le (inv_pos.mpr r).le)
  obtain ⟨p,u,m⟩ := aimed j
  exact ⟨p,u,m.ne',tritium_at_sample X h l u m (P:=Y.pressure z) (σ:=Y.stress z)
    (b.cap (z,0,-p)).1,coeff_pos X h l u⟩

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
