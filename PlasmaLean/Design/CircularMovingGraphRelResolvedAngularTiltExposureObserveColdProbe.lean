/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveTiming

/-! # Cold-rim control passes to arbitrary subwindows -/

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


theorem localize_mono {U : Set Space} (j : D ⊆ U) (A : MaxwellGroup.State) :
    ‖localize D A‖ ≤ ‖localize U A‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (localize_ae D A),
    eLpNorm_congr_ae (localize_ae U A)]
  exact ENNReal.toReal_mono ((Lp.memLp A).restrict U).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ j))

theorem local_probe {U : Set Space} (j : D ⊆ U) (e : Space) (n : ‖e‖ = 1)
    (h : project A = A) :
    ‖Sensor.probe D e A‖ ≤ ‖localize U A‖ := by
  have y : ∀ᵐ z, select (A z) = A z := by
    filter_upwards [select.coeFn_compLpL A] with z p
    exact p.symm.trans (by change project A z = A z; rw [h])
  apply le_trans _ (localize_mono j A)
  apply le_trans _ (one_mul ‖localize D A‖).le
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Sensor.probe_ae D e A,localize_ae D A,ae_restrict_of_ae y] with z a b c
  rw [a,b,Real.norm_eq_abs,one_mul]
  simpa only [n,one_mul,← select_norm,c] using abs_real_inner_le_norm e (readE (A z))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
