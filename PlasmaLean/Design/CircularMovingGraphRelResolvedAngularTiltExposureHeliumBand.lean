/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumWarmPatch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConeSignal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMeterSI

/-! # A warm detector band in the common vessel -/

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

open Velocity LaunchStress
variable {κ : ℝ}

/-- Gas side of a one-width neighbourhood of the outer face. -/
def band (v : Device τ β) (w Λ : ℝ) := expand Λ (warm v (w/Λ))

theorem band_inside (d : BalancedPulse b W S w Λ L F hi rate) :
    IsOpen (band v w Λ) ∧ band v w Λ ⊆ expand Λ v.W := by
  refine ⟨(open_warm v (div_pos d.width d.length)).preimage
    (show Continuous (fun y : Space => Λ⁻¹ • y) by fun_prop),?_⟩
  apply Subset.trans _ (Sensor.rim_inside d 1)
  intro z h
  have m : 1/2 < fraction (w/Λ) (outsideRegion v) (Λ⁻¹ • z) := h.1
  have b' := fraction_expand d.length (w/Λ) v.v.dom.oo.measurableSet z
  rw [mul_div_cancel₀ _ d.length.ne'] at b'
  refine ⟨?_,(Mollifier.range d.width _ _).2⟩
  exact (lt_trans (by norm_num) m).trans_eq b'.symm

theorem cone_scale {E V : Space} (_l : 0 < Λ)
    (k : κ*‖V‖ ≤ |⟪V,E⟫|) :
    κ*‖Λ⁻¹ • V‖ ≤ |⟪Λ⁻¹ • V,E⟫| := by
  rw [norm_smul,real_inner_smul_left,abs_mul,Real.norm_eq_abs,mul_left_comm]
  exact mul_le_mul_of_nonneg_left k (abs_nonneg _)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
