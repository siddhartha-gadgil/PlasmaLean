/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureConvergence
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialElectric
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialMaxwell

/-! # Strong electric limit at finite tritium exposure -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

theorem field_limit (p : 0 < s) :
    ∀ η > (0:ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), Measurement d →
        ‖normalizedChange d (s/y) -
          response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s‖ ≤ η :=
  Exposure.maxwell (slopeAt d₀) p ((slope_cont d₀).mono (fun _ k => k.1)) (current_limit d₀ p)

/-- Strong normalized electric response at each positive fixed exposure, independent
of the particular measured solution selected for each tritium rate. -/
theorem electric (p : 0 < s) (e : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ d : BalancedPulse b W S w Λ L F hi (clock y), Measurement d →
      ‖normalizedElectric d (s/y) -
        response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s‖ ≤ η := by
  have h : 0 < ‖project‖ + 1 := by positivity
  filter_upwards [field_limit d₀ p _ (div_pos e h)] with y a d r
  have k := (project.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) _).trans
    (mul_le_mul_of_nonneg_left (a d r) h.le)
  rw [map_sub,electric_response d₀ p,mul_div_cancel₀ _ h.ne'] at k
  exact k


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
