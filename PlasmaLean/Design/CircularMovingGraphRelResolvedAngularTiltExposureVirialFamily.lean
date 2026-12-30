/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialCap
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailOrbit

/-! # Launch bounds and the unchanged non-tritium components along relaxation -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

/-- Conditions sufficient for the electron count and the reaction gate on
the tritium relaxation family. -/
structure UniformSeed (_d : BalancedPulse b W S w Λ L F hi rate) (H : Species.Phase → ℝ) :
    Prop where
  finite : MemLp H 1 Species.ν
  cap : ∀ z, H z ∈ Icc 0 (b.C*b.K)
  fixed : ∀ z : Species.Phase, z.2.1 ≠ 1 →
    H z = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z

theorem resting_seed (d : BalancedPulse b W S w Λ L F hi rate) : UniformSeed d (resting d) :=
  ⟨resting_mem d 1,fun z => (resting_bound d z).1,fun _ h => ite_eq_right h⟩

theorem orbit_seed (d : BalancedPulse b W S w Λ L F hi rate) (a : 0 ≤ s) :
    UniformSeed d (orbit d s) := by
  refine ⟨orbit_mem d _ a,?_,?_⟩
  · intro z
    rw [orbit_eq d,orbit_zero]
    let r := Real.exp (-(6/‖z.2.2‖^3)*s)
    have h : 0 < r := Real.exp_pos _
    have j : r ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) a)
    have k := (resting_seed d).cap z
    have l := d.initial.cap z
    exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr j) k.1,mul_nonneg h.le l.1],
      by linarith only [mul_le_mul_of_nonneg_left k.2 (sub_nonneg.mpr j),
        mul_le_mul_of_nonneg_left l.2 h.le]⟩
  intro z h
  rw [orbit_eq d,orbit_zero,(resting_seed d).fixed z h,sub_self,mul_zero,add_zero]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
