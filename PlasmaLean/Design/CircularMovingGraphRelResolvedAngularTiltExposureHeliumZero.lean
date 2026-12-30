/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumStationary

/-! # The stationary current on any clock faster than both active scattering rates -/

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

theorem rest_zero (d₀ : BalancedPulse b W S w Λ L F hi rate) (z₄ : a.k 4 = 0)
    (k : (4:Fin 6) ∉ a.lost) (p : 0 < s) :
    response (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
      (fun _ => source d₀ 0) s = current (chargeUnit ε) L (source d₀ 0) := by
  let X := source d₀ 0
  let J := current (chargeUnit ε) L X
  have e (t : ℝ) (u : t ∈ Ioc (0:ℝ) s) :
      correction (a.restSlow (chargeUnit ε) L) (a.restFast (chargeUnit ε) L)
        (fun _ => X) t = t • J := by
    unfold correction
    trans ∫ _ in Ioc (0:ℝ) t, J
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro v m
      unfold J X
      dsimp only
      rw [a.restSlow_full d₀ z₄ k,a.restFast_zero d₀ z₄ (sub_nonneg.mpr m.2),add_zero]
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left u.1.le]
  rw [response,setIntegral_congr_fun measurableSet_Ioc e,integral_smul_const,
    ← intervalIntegral.integral_of_le p.le,integral_id,smul_smul]
  change _ • J = J
  convert one_smul ℝ J using 2
  field_simp
  ring

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
