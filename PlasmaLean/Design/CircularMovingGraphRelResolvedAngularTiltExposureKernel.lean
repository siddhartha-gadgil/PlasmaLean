/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureInverse

/-! # The integrated current kernel recovers a cubic velocity weight -/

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


theorem phase_integral (L : ℝ) (X : PhaseHilbert) :
    (∫ s in Ioi 0, attenuation L s X) = (inverse_mask L).transform X := by
  apply ext_inner_left ℝ
  intro Y
  rw [← integral_inner (decay_integral L X)]
  refine Eq.trans ?_ ((integral_integral_swap (product_integral L X Y)).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [attenuation_ae L X (le_of_lt h)] with z hz
    rw [hz,Real.inner_apply]
    ring
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(inverse_mask L).ae X] with z h
  rw [integral_mul_const,rate_integral,h,Real.inner_apply]
  ring

theorem fast_integral (q L : ℝ) (X : PhaseHilbert) :
    (∫ s in Ioi 0, fast q L s X) = static q L X := by
  change (∫ s in Ioi 0, current q L (attenuation L s X)) = _
  rw [(current q L).integral_comp_comm (decay_integral L X),phase_integral]
  exact (inverse_mask L).read q L X


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
