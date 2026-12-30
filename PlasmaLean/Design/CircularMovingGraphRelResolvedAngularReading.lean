/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDetector

/-! # Directional energy in a prescribed region obeys the same quartic law -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)



theorem probe_project (A : MaxwellGroup.State) :
    probe D e (project A) = probe D e A := by
  apply Lp.ext
  filter_upwards [probe_ae D e (project A),probe_ae D e A,
    ae_restrict_of_ae (s:=D) (select.coeFn_compLpL A)] with z h k m
  rw [h,k,project,m,select,ContinuousLinearMap.comp_apply]
  change ⟪e,readE (electricMap _)⟫ = _
  rw [read_source]

theorem probe_integral (A : MaxwellGroup.State) :
    ‖probe D e A‖^2 = ∫ z in D, ⟪e,readE (A z)⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_ae D e A] with z h
  rw [h,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

def joules (t : ℝ) :=
  (pressureUnit * SI.light^3 / 2) *
    ∫ z in D, ⟪e,readE (forced (field v d.width d.length) (fun s => -d.evolution.J s) t z)⟫^2

def price (A : MaxwellGroup.State) := pressureUnit * SI.light^3 * ‖probe D e A‖^2 / 8

theorem joules_quartic (h : CurrentSlope d.evolution.J (current₀ d) B) :
    Tendsto (fun t => joules d D e t / t^4) (𝓝[>] 0) (𝓝 (price D e B)) := by
  have k := (probe D e).continuous.continuousAt.tendsto.comp (electric_quadratic d h)
  have a := (k.norm.pow 2).const_mul (pressureUnit * SI.light^3 / 2)
  simp only [map_smul,map_neg,norm_smul,norm_neg,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)] at a
  rw [show price D e B = pressureUnit * SI.light^3 / 2 * ((2:ℝ)⁻¹ * ‖probe D e B‖)^2 by
      unfold price; ring]
  apply a.congr'
  filter_upwards with t
  rw [Function.comp_apply,map_smul,probe_project,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),joules,
    ← probe_integral,mul_pow,inv_pow,← pow_mul]
  norm_num
  ring

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
