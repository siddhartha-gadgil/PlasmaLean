/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumFrequency

/-! # Bounds and identification for the clamped rate -/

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

theorem freq_band (e : ℝ) : freq 7000 ≤ freq e ∧ freq e ≤ freq 1 := by
  constructor
  · rcases le_total e 7000 with h|h
    · exact freq_anti h
    simp [freq,radius,min_eq_right h]
  rcases le_total 1 e with h|h
  · exact freq_anti h
  simp [freq,radius,max_eq_left ((min_le_left e 7000).trans h)]

theorem radius_exact {p : Space} (m : kinetic p ∈ Icc (1:ℝ) 7000) :
    radius (kinetic p) = ‖p‖ := by
  have e : kinetic p * (2*Collision.A+kinetic p) = ‖p‖^2 := by
    have j : Collision.H Collision.A p ^ 2 = Collision.A^2 + ‖p‖^2 :=
      Real.sq_sqrt (by positivity)
    unfold kinetic
    linarith only [j]
  simp only [radius,min_eq_left m.2,max_eq_right m.1,e,Real.sqrt_sq (norm_nonneg p)]

theorem freq_exact {p : Space} (m : kinetic p ∈ Icc (1:ℝ) 7000) :
    0 < ‖p‖ ∧ freq (kinetic p) = 2 / ‖p‖^3 :=
  ⟨(radius_pos _).trans_eq (radius_exact m),by rw [freq,radius_exact m]⟩

theorem gap : freq 2000 < freq 1950 := freq_strict (by norm_num) (by norm_num) (by norm_num)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
