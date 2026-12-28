/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeSpatial

/-! # Path derivatives as a dominated limit of the continuous responses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

def full (μ : Measure Code) :=
  Splice.velocities μ beginAt endAt (fun u => path u)

theorem finite_roots [IsFiniteMeasure μ] : IsFiniteMeasure (roots μ) := by
  let := finite_slab (μ:=μ)
  unfold roots Action.population
  infer_instance

theorem finite_full [IsFiniteMeasure μ] : IsFiniteMeasure (full μ) := by
  let := finite_roots (μ:=μ)
  change IsFiniteMeasure ((roots μ).map _)
  infer_instance

theorem differentiable [IsFiniteMeasure μ]
    (p : ∀ᵐ u ∂μ, Trajectory D (beginAt u) (endAt u) (path u)) :
    ∀ᵐ z ∂roots μ, DifferentiableAt ℝ (path z.2) z.1 := by
  have x : Continuous (fun z : Code × ℝ => path z.1 z.2) := eval_cont.comp continuous_swap
  have m := measurableSet_of_differentiableAt_with_param ℝ (f:=fun u : Code => path u) x
  apply ae_restrict_of_ae
  rw [Current.slab,← Measure.prod_swap]
  apply (ae_map_iff (p:=fun z : ℝ × Code => DifferentiableAt ℝ (path z.2) z.1)
    measurable_swap.aemeasurable (m.preimage measurable_swap)).mpr
  apply (Measure.ae_prod_iff_ae_ae m).mpr
  filter_upwards [p] with u e
  exact ae_restrict_of_ae (Current.lipschitz e).ae_differentiableAt_real

theorem steps : Tendsto stepSize atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨stepSize_limit,Eventually.of_forall fun n => (stepSize_pos n).ne'⟩

theorem differentiate [IsFiniteMeasure μ]
    (p : ∀ᵐ u ∂μ, Trajectory D (beginAt u) (endAt u) (path u)) (F : Probe) :
    Tendsto (fun n => expect F (stepSize n) μ) atTop (𝓝 (∫ z, F.test z ∂full μ)) := by
  let := finite_roots (μ:=μ)
  let f (n : ℕ) (z : ℝ × Code) := run F (stepSize n) z.2 z.1
  have m (n : ℕ) : Measurable (f n) := (run_cont F _).measurable.comp measurable_swap
  have w (n : ℕ) : expect F (stepSize n) μ = ∫ z, f n z ∂roots μ :=
    (active_fubini p (m n) (B:=F.bound) (fun _ => F.bounded _)).symm
  simp_rw [w]
  rw [full,Splice.velocities,integral_map piece_meas.joint.aemeasurable
    F.continuous.measurable.aestronglyMeasurable]
  apply tendsto_integral_of_dominated_convergence _ (fun n => (m n).aestronglyMeasurable)
    (integrable_const F.bound) (fun n => ae_of_all _ (fun _ => F.bounded _))
  filter_upwards [differentiable p] with z e
  have k := e.hasDerivAt.tendsto_slope_zero.comp steps
  exact F.continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=site z)).prodMk_nhds k)

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
