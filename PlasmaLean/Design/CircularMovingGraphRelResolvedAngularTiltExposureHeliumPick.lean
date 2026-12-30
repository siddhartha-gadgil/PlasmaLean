/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumRadial

/-! # Bounded relaxation multipliers on the fast helium slot -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

def pick (f : ℝ → ℝ) (y : Species.Momentum) :=
  if y.1 = 4 then f (kinetic y.2) else 0

theorem pick_mask {f : ℝ → ℝ} {B : ℝ} (m : Measurable f) (h : ∀ e, |f e| ≤ B) :
    Mask (pick f) B := by
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (m.comp (kinetic_continuous.measurable.comp measurable_snd)) measurable_const,?_⟩
  intro y
  unfold pick
  split
  · exact h _
  rw [abs_zero]
  exact (abs_nonneg _).trans (h 0)

def dipole (y : Species.Momentum) := freq (kinetic y.2)
def time (e : ℝ) := (freq e)⁻¹
def square (e : ℝ) := time e ^ 2

theorem dipole_mask : Mask dipole (freq 1) :=
  ⟨freq_cont.measurable.comp (kinetic_continuous.measurable.comp measurable_snd),
    fun _ => (abs_of_pos (freq_pos _)).trans_le (freq_band _).2⟩

theorem time_pos (e : ℝ) : 0 < time e := inv_pos.mpr (freq_pos e)

theorem time_cont : Continuous time := freq_cont.inv₀ fun e => (freq_pos e).ne'

theorem time_le (e : ℝ) : time e ≤ time 7000 :=
  inv_anti₀ (freq_pos 7000) (freq_band e).1

theorem time_mask : Mask (pick time) (time 7000) :=
  pick_mask time_cont.measurable fun e => (abs_of_pos (time_pos _)).trans_le (time_le e)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
