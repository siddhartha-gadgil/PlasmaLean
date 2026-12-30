/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureOperators
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetProjection

/-! # The tritium exposure response has no magnetic component -/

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

/-- Fixed points of a continuous linear operator are closed under full or restricted integration,
including Lean's zero convention for a nonintegrable integrand. -/
theorem fixed_integral {E X : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X}
    (P : E →L[ℝ] E) {g : X → E} (h : ∀ x, P (g x) = g x) :
    P (∫ x, g x ∂μ) = ∫ x, g x ∂μ := by
  by_cases m : Integrable g μ
  · rw [← P.integral_comp_comm m]
    exact integral_congr_ae (ae_of_all _ h)
  rw [integral_undef m,map_zero]

theorem electric_current (q L : ℝ) (X : PhaseHilbert) :
    project (current q L X) = current q L X := by
  change project (toCurrent q L X) = toCurrent q L X
  apply Lp.ext
  filter_upwards [select.coeFn_compLpL (toCurrent q L X),toCurrent_eq q L (Lp.memLp X)]
    with z j a
  rw [project,j,a,currentPart]
  apply fixed_integral
  intro p
  rw [map_smul,cutoffWeight]
  by_cases h : p ∈ CapLocal.slab L
  · rw [indicator_of_mem h,Species.weight,map_smul,select_electric]
  rw [indicator_of_notMem h,map_zero]

theorem electric_correction (q L : ℝ) (G : ℝ → PhaseHilbert) (s : ℝ) :
    project (correction (slow q L) (fast q L) G s) = correction (slow q L) (fast q L) G s := by
  unfold correction
  apply fixed_integral
  intro t
  rw [map_add,slow,fast,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    electric_current,electric_current]

theorem electric_profile (q L : ℝ) (G : ℝ → PhaseHilbert) (s : ℝ) :
    project (response (slow q L) (fast q L) G s) = response (slow q L) (fast q L) G s := by
  rw [response,map_smul]
  exact congrArg ((2/s^2) • ·) (fixed_integral project (electric_correction q L G))

theorem electric_response (d₀ : BalancedPulse b W S w Λ L F hi rate) (_p : 0 < s) :
    project (response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s) =
      response (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) s :=
  electric_profile _ _ _ _

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
