/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceBound

/-! # Comparison of all polarizations on all observation sets -/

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


theorem probe_bound (D : Set Space) (e : Space) (n : ‖e‖ = 1)
    (A : MaxwellGroup.State) : ‖Sensor.probe D e A‖ ≤ ‖project A‖ := by
  have hi : Integrable (fun z => ‖readE (A z)‖^2) :=
    (memLp_two_iff_integrable_sq_norm (readE.comp_memLp A).aestronglyMeasurable).mp
      (readE.comp_memLp A)
  have le (z : Space) : ⟪e,readE (A z)⟫^2 ≤ ‖readE (A z)‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa only [n,one_mul] using abs_real_inner_le_norm e (readE (A z))) _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Sensor.probe_integral,projection_integral]
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=D))
    (ae_of_all _ fun z => sq_nonneg _) hi)
  have h : Integrable (fun z => ⟪e,readE (A z)⟫^2) := by
    apply hi.mono' ((aestronglyMeasurable_const.inner (readE.comp_memLp A).aestronglyMeasurable).pow 2)
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le z
  exact integral_mono h.integrableOn hi.integrableOn le


theorem probe_gap (D : Set Space) (e : Space) (n : ‖e‖ = 1)
    (h : project A = A) (k : project B = B) :
    |‖Sensor.probe D e A‖ - ‖Sensor.probe D e B‖| ≤ ‖A-B‖ := by
  apply (abs_norm_sub_norm_le ..).trans
  rw [← map_sub]
  exact (probe_bound D e n _).trans_eq (by rw [map_sub,h,k])

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
