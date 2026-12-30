/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularIce

/-! # Vanishing logarithmic derivative for both cold test weights -/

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

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}

namespace Reciprocal


def slowWeight (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := ice t ^ n * f (ice t)

variable {f g : ℝ → ℝ} (n : ℕ)

theorem weight_cont (h : ContDiff ℝ ∞ f) :
    ContinuousOn (slowWeight n f) (Icc (0:ℝ) 1) :=
  (ice_cont.pow n).mul (h.continuous.comp_continuousOn ice_cont)

theorem weight_smooth (h : ContDiff ℝ ∞ f) {t : ℝ} (q : t ∈ Ioc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (slowWeight n f) t :=
  (((ice_smooth q).pow n).mul (h.contDiffAt.comp t (ice_smooth q))).of_le (by simp)

theorem scaled_weight_slope (h : ContDiff ℝ ∞ f) {t : ℝ} (q : t ∈ Ioc (0:ℝ) 1) :
    deriv (slowWeight n f) t * ice t =
      (ice t)^n * ((n:ℝ) * f (ice t) + ice t * deriv f (ice t)) * deriv ice t := by
  have p := (ice_smooth q).differentiableAt (by simp)
  have r := h.differentiable (by simp) (ice t)
  change deriv (ice ^ n * (f ∘ ice)) t * ice t = _
  rw [deriv_mul (p.pow _) (r.comp t p),deriv_pow p,deriv_comp t r p,Pi.pow_apply,Function.comp_apply]
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.succ_sub_one,pow_succ]
    ring

theorem weight_limit (h : ContDiff ℝ ∞ f) (k : ContDiff ℝ ∞ g) (p : ∀ t, 0 < g t) :
    Tendsto (fun t => t * deriv (slowWeight n f) t / slowWeight n g t) (𝓝[>] 0) (𝓝 0) := by
  have a := (h.continuous.continuousAt.tendsto (x:=0)).comp ice_limit
  have c := ((h.continuous_deriv (by simp)).continuousAt.tendsto (x:=0)).comp ice_limit
  have z := (k.continuous.continuousAt.tendsto (x:=0)).comp ice_limit
  have u := log_slope.mul (((a.const_mul (n:ℝ)).add (ice_limit.mul c)).div z (p 0).ne')
  rw [zero_mul] at u
  apply u.congr'
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t q
  have r := ice_pos q
  have b := p (ice t)
  simp only [Pi.div_apply,Function.comp_apply]
  have e := scaled_weight_slope n h q
  change _ = _ / (ice t ^ n * g (ice t))
  field_simp
  linear_combination -t*e

end Reciprocal

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
