/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerMaxwell
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceLimits

/-! # A uniform approximation of the normalized electric signal -/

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


def normalizedElectric (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :=
  project (normalizedChange d t)

theorem normalizedElectric_eq (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :
    normalizedElectric d t = (-2:ℝ) • ((t^2)⁻¹ •
      project (forced (field v d.width d.length) (fun s => -d.evolution.J s) t)) := by
  simp only [normalizedElectric,normalizedChange,map_smul,map_sub,launch_magnetic d,sub_zero]

theorem electric_uniform (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (h : 0 < δ) :
    ∃ R > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3),
    Measurement d → R ≤ 1+α 0+α 2 → ∀ t > (0:ℝ), (1+α 0+α 2)*t ≤ c →
    ‖normalizedElectric d t - affine d₀ (α 0) (α 2)‖ ≤ δ*(1+α 0+α 2) := by
  let η := δ / (2 * (‖project‖ + 1))
  have j : 0 < η := by unfold η; positivity
  obtain ⟨K,p,a⟩ := field_uniform d₀
  obtain ⟨c,q,o⟩ := a η j
  refine ⟨K/η,by positivity,c,q,?_⟩
  intro α hp d r u t pt ht
  have y := slope_electric d ((slope_iff d₀ r hp).mpr rfl)
  have z := project.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one)
    (normalizedChange d t - affine d₀ (α 0) (α 2))
  rw [map_sub,y] at z
  refine z.trans ((mul_le_mul_of_nonneg_left (o α hp d r t pt ht) (by positivity)).trans ?_)
  have k : K + η*(α 0+α 2) ≤ 2 * η * (1+α 0+α 2) := by
    linarith only [j,(div_le_iff₀ j).mp u]
  refine (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ‖project‖+1)).trans_eq ?_
  unfold η
  field_simp

theorem electric_exact (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :
    electricJoules d t / t^4 =
      pressureUnit * SI.light^3 / 8 * ‖normalizedElectric d t‖^2 := by
  rw [normalizedElectric_eq,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2),Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),
    electricJoules,← projection_integral]
  ring

theorem directional_exact (d : BalancedPulse b W S w Λ L F hi rate)
    (D : Set Space) (e : Space) (t : ℝ) :
    Sensor.joules d D e t / t^4 =
      pressureUnit * SI.light^3 / 8 * ‖Sensor.probe D e (normalizedElectric d t)‖^2 := by
  rw [← Sensor.price_exact,Sensor.price,normalizedElectric_eq,map_smul _ (-2:ℝ),
    norm_smul (-2:ℝ),Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
