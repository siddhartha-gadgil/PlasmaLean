/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdRates

/-! # The cold-rim field does not depend on product rates in the frozen limit -/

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


theorem Off.first (h : Off d δ) (a : Rates) (p : 0 ≤ s) :
    localize (Sensor.rim v w Λ δ) (Observe.slope a (chargeUnit ε) L (source d 0) s) =
      s • localize (Sensor.rim v w Λ δ) (current (chargeUnit ε) L (source d 0)) := by
  let X := source d 0
  have c : ContinuousOn (fun t => a.restSlow (chargeUnit ε) L X +
      a.restFast (chargeUnit ε) L (s-t) X) (Icc 0 s) := by
    simp only [Observe.freeze_fast]
    exact (continuousOn_const.add ((a.fast_cont (chargeUnit ε) L (Observe.retain X)).comp
      (continuous_const.sub continuous_id').continuousOn fun _ k => sub_nonneg.mpr k.2))
  unfold Observe.slope correction
  rw [← (localize _).integral_comp_comm (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  trans ∫ _t in Ioc (0:ℝ) s, localize (Sensor.rim v w Λ δ) (current (chargeUnit ε) L X)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t u
    dsimp only [X]
    rw [map_add,h.stationary a,h.attenuated a (sub_nonneg.mpr u.2),add_zero]
  rw [setIntegral_const,Real.volume_real_Ioc_of_le p,sub_zero]

theorem Off.second (h : Off d δ) (a : Rates) (p : 0 < s) :
    localize (Sensor.rim v w Λ δ)
      (response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
        (fun _ => source d 0) s) =
    localize (Sensor.rim v w Λ δ) (current (chargeUnit ε) L (source d 0)) := by
  let P := localize (Sensor.rim v w Λ δ)
  let X := source d 0
  let J := P (current (chargeUnit ε) L X)
  have k : IntegrableOn (Observe.slope a (chargeUnit ε) L X) (Ioc 0 s) :=
    ((Observe.slope_cont a (chargeUnit ε) L X).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change P ((2/s^2) • ∫ t in Ioc 0 s, Observe.slope a (chargeUnit ε) L X t) = J
  have y (t : ℝ) (e : t ∈ Ioc (0:ℝ) s) :
      P (Observe.slope a (chargeUnit ε) L X t) = t • J := h.first a e.1.le
  rw [map_smul,← P.integral_comp_comm k,setIntegral_congr_fun measurableSet_Ioc y,
    integral_smul_const,← intervalIntegral.integral_of_le p.le,integral_id,smul_smul]
  convert one_smul ℝ J using 2
  field_simp
  ring


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
