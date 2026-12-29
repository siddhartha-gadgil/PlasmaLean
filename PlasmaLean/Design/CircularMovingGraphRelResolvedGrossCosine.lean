/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossRadial

/-! # Exact angular factor of one half for the spherical plasma phase -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open MaxwellGroup.Kirchhoff Real
namespace IsotropicFlux

variable {t : ℝ} {φ : Space → ℝ}

theorem unit (θ : Kirchhoff.Ray) : ‖(θ:Space)‖ = 1 := by
  simpa only [dist_zero_right] using mem_sphere.mp θ.property

theorem axis_mean (x : Zone v.a c 1) (ht : t ∈ I) (i : Fin 4)
    (s : Continuous φ) (h : SymmetricWeight φ) :
    projected i φ (Gross.phase x i t) (Layer.axis 0) =
      moment i φ (Gross.phase x i t) / 2 := by
  let μ := Gross.phase x i t
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
      (phase_integrable ht i continuous_const)
  let F (p : Space) (θ : Kirchhoff.Ray) := |φ p| * |⟪SI.speed i p,(θ:Space)⟫|
  have c : Continuous (Function.uncurry F) :=
    (s.abs.comp continuous_fst).mul ((((SI.speed_smooth i).continuous.comp continuous_fst).inner
      (𝕜:=ℝ) continuous_snd.subtypeVal).abs)
  have u : Integrable (Function.uncurry F) (μ.prod sphereLaw) := by
    have j := phase_integrable (x:=x) ht i (s.abs.mul (SI.speed_smooth i).continuous.norm)
    refine (j.comp_fst sphereLaw).mono' c.aestronglyMeasurable ?_
    filter_upwards with y
    have k := abs_real_inner_le_norm (SI.speed i y.1) (y.2:Space)
    rw [unit,mul_one] at k
    change ‖F y.1 y.2‖ ≤ _
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  have eq := integral_integral_swap u
  have a (θ : Kirchhoff.Ray) : (∫ p, F p θ ∂μ) =
      projected i φ μ (Layer.axis 0) := (axis_law x ht i h θ).trans (by rw [unit,one_mul])
  have b (p : Space) : (∫ θ, F p θ ∂sphereLaw) = 2*π * (|φ p| * ‖SI.speed i p‖) := by
    unfold F
    rw [integral_const_mul,average,mul_left_comm]
  simp_rw [a,b] at eq
  rw [integral_const_mul,integral_const,Prompt.sphere_area,smul_eq_mul] at eq
  change 2*π * moment i φ μ = 4*π * projected i φ μ (Layer.axis 0) at eq
  apply mul_left_cancel₀ pi_pos.ne'
  change π * projected i φ μ (Layer.axis 0) = π * (moment i φ μ / 2)
  linarith only [eq]

theorem mean_projection (x : Zone v.a c 1) (ht : t ∈ I) (i : Fin 4)
    (s : Continuous φ) (h : SymmetricWeight φ) (n : Space) :
    projected i φ (Gross.phase x i t) n = ‖n‖ * (moment i φ (Gross.phase x i t) / 2) := by
  rw [axis_law x ht i h,axis_mean x ht i s h]

end IsotropicFlux

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
