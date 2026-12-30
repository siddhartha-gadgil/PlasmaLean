/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticPartial

/-! # Identifying the exponential operator on phase space -/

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

variable {r : Species.Momentum → ℝ} {R : ℝ}

/-- The exponential of the bounded multiplication operator agrees with the
pointwise exponential. Identify the two series on a common full measure set. -/
theorem exponential_ae (m : Mask r R) (X : PhaseHilbert) (s : ℝ) :
    ⇑(NormedSpace.exp ((-s) • m.transform) X) =ᵐ[Species.ν] fun z =>
      Real.exp (-r z.2*s) * X z := by
  let ev := ContinuousLinearMap.apply ℝ PhaseHilbert X
  have h : HasSum (term m X s) (NormedSpace.exp ((-s) • m.transform) X) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ((-s) • m.transform)).map ev ev.continuous
  obtain ⟨v,p,j⟩ := (tendstoInMeasure_of_tendsto_Lp h.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [j,ae_all_iff.mpr (partial_ae m X s)] with z t b
  have g := ((NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ)
    (-r z.2*s)).tendsto_sum_nat.mul_const (X z)).comp p.tendsto_atTop
  rw [Real.exp_eq_exp_ℝ]
  refine tendsto_nhds_unique t (g.congr' (Eventually.of_forall fun i => ?_))
  exact (b (v i)).symm

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
