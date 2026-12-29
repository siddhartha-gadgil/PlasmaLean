/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetAngularSlope

/-! # Velocity averaging on the momentum support -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

def cutoffWeight (q L : ℝ) :=
  (CapLocal.slab L).indicator (Species.weight masses (charges q))

def currentPart (q L : ℝ) (f : Species.Phase → ℝ) (x : Space) :=
  ∫ p, f (x,p) • cutoffWeight q L p ∂Species.μ

theorem cutoff_meas (q L : ℝ) : Measurable (cutoffWeight q L) :=
  (Species.weight_cont _ _ masses_pos).measurable.indicator (CapLocal.slab_compact L).measurableSet

theorem section_bound (q L : ℝ) {f : Species.Momentum → ℝ} (hf : MemLp f 2 Species.μ) :
    Integrable (fun p => f p • cutoffWeight q L p) Species.μ ∧
    ‖∫ p, f p • cutoffWeight q L p ∂Species.μ‖^2 ≤
      (∫ p, f p^2 ∂Species.μ) * flowCost (charges q) L := by
  let g := (CapLocal.slab L).indicator (fun _ => ‖charges q‖)
  have h : MemLp g 2 Species.μ := memLp_indicator_const _
    (CapLocal.slab_compact L).measurableSet.nullMeasurableSet _
      (.inr (CapLocal.slab_compact L).measure_lt_top.ne)
  have i := hf.norm.integrable_mul h
  have w : ∀ᵐ p ∂Species.μ, ‖f p • cutoffWeight q L p‖ ≤ ‖f p‖ * g p := by
    filter_upwards with p
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold cutoffWeight g
    by_cases b : p ∈ CapLocal.slab L
    · rw [indicator_of_mem b,indicator_of_mem b]
      exact weight_norm _ _ masses_pos _
    rw [indicator_of_notMem b,indicator_of_notMem b,norm_zero]
  have y : ‖∫ p, f p • cutoffWeight q L p ∂Species.μ‖ ≤ ∫ p, ‖f p‖ * g p ∂Species.μ :=
    norm_integral_le_of_norm_le i w
  refine ⟨i.mono' (hf.aestronglyMeasurable.smul (cutoff_meas _ _).aestronglyMeasurable) w,?_⟩
  have t := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Species.μ)
    Real.HolderConjugate.two_two (f := fun p => ‖f p‖) (g := g)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ =>
      indicator_nonneg (fun _ _ => norm_nonneg _) _) (by simpa using! hf.norm) (by simpa using h)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at t
  refine (pow_le_pow_left₀ (norm_nonneg _) (y.trans t) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
