/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumRestrict

/-! # The two stationary maps when fast helium also rests -/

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

namespace Rates

variable (a : Rates)

variable (d₀ : BalancedPulse b W S w Λ L F hi rate) (z₄ : a.k 4 = 0) (k : (4:Fin 6) ∉ a.lost)
include z₄ k in
theorem restSlow_full :
    a.restSlow (chargeUnit ε) L (source d₀ 0) = current (chargeUnit ε) L (source d₀ 0) := by
  rw [a.restSlow_eq,← one_smul ℝ (current _ _ _)]
  apply Helium.read_const d₀ a.rest_slow_mask
  rintro ⟨i,p⟩
  fin_cases i <;> simp [restSlowMask,slowMask,a.d,a.e,z₄,k,a.keep 0 (by decide),a.keep 2 (by decide)]

include z₄ in
theorem restFast_zero (p : 0 ≤ s) :
    a.restFast (chargeUnit ε) L s (source d₀ 0) = 0 := by
  rw [a.restFast_eq _ _ p,← zero_smul ℝ (current (chargeUnit ε) L (source d₀ 0))]
  apply Helium.read_const d₀ (a.rest_rate_mask L p)
  rintro ⟨i,q⟩
  fin_cases i <;> simp [restRateMask,rateMask,a.d,a.e,z₄]

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
