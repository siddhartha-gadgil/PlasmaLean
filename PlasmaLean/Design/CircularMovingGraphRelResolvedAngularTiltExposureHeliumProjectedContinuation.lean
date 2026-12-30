/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSampling
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumFormula

/-! # Analytic continuation of the measured quadratic form -/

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

namespace Sampling

variable {H : ℝ → MaxwellGroup.State} {U : Set Space} {E : Space}

theorem continuation (Q : Energy) (Z P W : MaxwellGroup.State)
    (h : AnalyticOnNhd ℝ H univ) (c : ℝ)
    (j : ∀ m : ℕ,
      let s := sampleTime m
      let G := (s^2/2) • Z + s • P - W + H s
      Q G G = s^4/4*c) :
    ∀ s : ℝ,
             let G := (s^2/2) • Z + s • P - W + H s
             Q G G = s^4/4*c := by
  let G (s : ℝ) := (s^2/2) • Z + s • P - W + H s
  have g : AnalyticOnNhd ℝ (fun s => Q (G s) (G s)) univ := by
    intro s h₀
    have d : AnalyticAt ℝ (fun z : ℝ => z^2/2) s :=
      (analyticAt_id.fun_pow 2).fun_div analyticAt_const (by norm_num)
    have a : AnalyticAt ℝ G s :=
      (((d.fun_smul analyticAt_const).fun_add
        (analyticAt_id.fun_smul analyticAt_const)).fun_sub analyticAt_const).fun_add (h s h₀)
    exact (Q.analyticAt_bilinear _).comp (a.prod a)
  have f : AnalyticOnNhd ℝ (fun s : ℝ => (s^4/4)*c) univ := by
    intro s _
    exact ((analyticAt_id.fun_pow 4).fun_div analyticAt_const (by norm_num)).fun_mul
      analyticAt_const
  exact congrFun (g.eq_of_frequently_eq f
    (sampleTime_tendsto.frequently (Eventually.of_forall j).frequently))

theorem exp_power {a : ℝ} (p : 0 < a) (d : ℕ) :
    Tendsto (fun n : ℕ => Real.exp (-a*(n:ℝ)) * (-(n:ℝ))^d) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop p)).const_mul ((-a⁻¹)^d)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (-a⁻¹)^d * ((a*n)^d * Real.exp (-(a*n))) = Real.exp (-a*n) * (-(n:ℝ))^d
  rw [← mul_assoc,← mul_pow,← mul_assoc,neg_mul,inv_mul_cancel₀ p.ne',neg_mul,
    one_mul,neg_mul,mul_comm]

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
