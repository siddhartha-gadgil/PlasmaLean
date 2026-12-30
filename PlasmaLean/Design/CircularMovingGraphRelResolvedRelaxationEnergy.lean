/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationStrong
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceLimits

/-! # Electric energy throughout the transition layer and after full angular relaxation -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

theorem energy_identity (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :
    electricJoules d t / t^2 =
      pressureUnit * SI.light^3 / 2 * ‖project (velocity d t)‖^2 := by
  unfold velocity
  dsimp only
  rw [map_smul,map_sub,launch_magnetic d,sub_zero,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,electricJoules,← projection_integral]
  ring

theorem meter_identity (d : BalancedPulse b W S w Λ L F hi rate) (D : Set Space)
    (e : Space) (t : ℝ) :
    Sensor.joules d D e t / t^2 =
      pressureUnit * SI.light^3 / 2 * ‖Sensor.probe D e (velocity d t)‖^2 := by
  rw [← Sensor.probe_project D e (velocity d t)]
  unfold velocity
  dsimp only
  rw [map_smul project,map_sub project,launch_magnetic d,sub_zero,map_smul,Sensor.probe_project,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Sensor.joules,← Sensor.probe_integral]
  ring

variable {ι : Type} {u₀ : Filter ι} {t₀ : ι → ℝ} {ξ : ι → Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi rate}
    {d' : ∀ n, BalancedPulse b W S w Λ L F hi (fun i z => ξ n i / z^3)}


theorem energy_limit
    (h : Tendsto (fun n => velocity (d' n) (t₀ n)) u₀ (𝓝 A)) :
    Tendsto (fun n => electricJoules (d' n) (t₀ n) / (t₀ n)^2) u₀
      (𝓝 (pressureUnit * SI.light^3 / 2 * ‖project A‖^2)) := by
  simp only [energy_identity]
  exact ((project.continuous.continuousAt.tendsto.comp h).norm.pow 2).const_mul _

theorem meter_limit (r : ∀ n, Measurement (d' n)) (v₁ : MeasurableSet D)
    (w₁ : D ⊆ expand Λ v.W) (e : Space) (a : Tendsto t₀ u₀ (𝓝[>] 0))
    (h : Tendsto (fun n => velocity (d' n) (t₀ n)) u₀ (𝓝 A)) :
    Tendsto (fun n => Sensor.measuredJoules (d' n) D e (r n) (t₀ n) / (t₀ n)^2) u₀
      (𝓝 (pressureUnit * SI.light^3 / 2 * ‖Sensor.probe D e A‖^2)) := by
  have k := ((Sensor.probe D e).continuous.continuousAt.tendsto.comp h).norm.pow 2
  apply (k.const_mul (pressureUnit * SI.light^3 / 2)).congr'
  filter_upwards [a (Ioc_mem_nhdsGT (show (0:ℝ) < 10 by norm_num))] with n j
  rw [Sensor.measured_eq _ D e _ v₁ w₁ (Ioc_subset_Icc_self j),meter_identity]
  rfl

theorem saturated_energy (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ n i, 0 ≤ ξ n i) (r : ∀ n, Measurement (d' n))
    (h : Tendsto t₀ u₀ (𝓝[>] 0))
    (a : Tendsto (fun n => ξ n 0*t₀ n) u₀ atTop)
    (g : Tendsto (fun n => ξ n 2*t₀ n) u₀ atTop) :
    let U := pressureUnit * SI.light^3 / 2 * ‖current₀ d₀‖^2
    0 < U ∧ Tendsto (fun n => electricJoules (d' n) (t₀ n) / (t₀ n)^2) u₀ (𝓝 U) := by
  have z := energy_limit (saturated_field d₀ p r h a g)
  rw [launch_electric d₀] at z
  exact ⟨mul_pos unit_pos (pow_pos (norm_pos_iff.mpr (current_nonzero d₀)) _),z⟩

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
