/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMatched

/-! # The measured absolute density bound from electric work -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}


theorem physical_observation (late : Late r.run M) (ch : Continuous w.H)
    (sg : Sample.Singular L angle) (he : 0 < ε) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ x, observation r t x ≤ cap ε par N M := by
  have m := Measure.quasiMeasurePreserving_smul (volume : Measure Space) light_pos.ne'
  filter_upwards [m.ae (physical_phase late ch sg ht)] with x g
  have h : ‖r.phase t (SI.light • x)‖ ≤ phaseCap par N M := g
  rw [observation,density_restore r he,← Real.norm_eq_abs]
  change ‖(ε * electricUnit ε) * axisRead (Discrepancy.Exterior.cellFlow masses
    (charges (chargeUnit ε)) (r.phase t (SI.light • x)))‖ ≤ _
  rw [norm_mul,cap,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.trans (le_abs_self _))
    (show 0 ≤ weightCap ε by unfold weightCap; positivity))
  rw [Discrepancy.Exterior.cellFlow,
    ← axisRead.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _),
    L1.norm_eq_integral_norm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (r.phase t (SI.light • x))).norm.mul_const _)
  filter_upwards with p
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left ((axisRead.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Species.weight_norm masses _ masses_pos p) (norm_nonneg _)))
    (norm_nonneg _)
end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
