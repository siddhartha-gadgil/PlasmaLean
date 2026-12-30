/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticOperator

/-! # Identity principle for the squared reading -/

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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem analytic_energy {G : ℝ → E} {s : ℝ} (a : AnalyticAt ℝ G s) :
    AnalyticAt ℝ (fun t => ‖G t‖^2) s := by
  let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have e : AnalyticAt ℝ (fun t => ⟪G t, G t⟫) s :=
    (I.analyticAt_bilinear _).comp (a.prod a)
  simpa only [real_inner_self_eq_norm_sq] using e

/-- A quartic reading on any sequence accumulating at a finite exposure
determines it on the entire line. The field can also be a linear observation. -/
theorem quadratic_frequent {H : ℝ → E} (h : AnalyticOnNhd ℝ H univ)
    (Z P W : E) (D : ℝ) {s₀ : ℝ}
    (r : ∃ᶠ s in 𝓝[≠] s₀, ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D) :
    ∀ s : ℝ, ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D := by
  have g : AnalyticOnNhd ℝ (fun s => ‖(s^2/2) • Z + s • P - W + H s‖^2) univ := by
    intro s h₀
    have d : AnalyticAt ℝ (fun z : ℝ => z^2/2) s :=
      (analyticAt_id.fun_pow 2).fun_div analyticAt_const (by norm_num)
    apply analytic_energy
    exact (((d.fun_smul analyticAt_const).fun_add
      (analyticAt_id.fun_smul analyticAt_const)).fun_sub analyticAt_const).fun_add (h s h₀)
  have f : AnalyticOnNhd ℝ (fun s : ℝ => (s^4/4)*D) univ := by
    intro s _
    exact ((analyticAt_id.fun_pow 4).fun_div analyticAt_const (by norm_num)).fun_mul
      analyticAt_const
  exact congrFun (g.eq_of_frequently_eq f r)

/-- The identity extends from any nonempty open interval of exposures. -/
theorem extend_interval {H : ℝ → E} (h : AnalyticOnNhd ℝ H univ)
    (Z P W : E) (D : ℝ) {a b : ℝ} (ab : a < b)
    (r : ∀ s ∈ Ioo a b, ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D) :
    ∀ s : ℝ, ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D := by
  obtain ⟨x,l,j⟩ := exists_between ab
  apply quadratic_frequent h Z P W D (s₀ := x)
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds l j)] with s e
  exact r s e

/-- Positive-time equality implies the continuation to every negative exposure. -/
theorem extend {H : ℝ → E} (h : AnalyticOnNhd ℝ H univ)
    (Z P W : E) (D : ℝ)
    (r : ∀ s > (0:ℝ), ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D) :
    ∀ s : ℝ, ‖(s^2/2) • Z + s • P - W + H s‖^2 = (s^4/4)*D :=
  extend_interval h Z P W D zero_lt_one fun s j => r s j.1

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
