/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeFrame

/-! # Weak temporal continuity of the path snapshots -/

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
variable {R : Measure (Tree.Path D)}
variable {U : Set (Space × Mark)} {φ ψ : Space → ℝ}

theorem frame_readout (p : Microscopic D y i h R) (f : GateTest φ) (g : GateTest ψ)
    (s : ℝ) : (∫ z, readout φ ψ z ∂frame R i s) = ∫ u,
      (present birth death s).indicator (fun w => readout φ ψ (jointPoint i s w)) u ∂R := by
  rw [frame,integral_map (jointPoint_meas _ _ _).aemeasurable
    (readout_cont f g).aestronglyMeasurable,integral_indicator (present_meas p.paths _)]

theorem RegularPaths.continuous_frame (p : RegularPaths D y i h R)
    (f : GateTest φ) (g : GateTest ψ) :
    ContinuousOn (fun t => ∫ z, readout φ ψ z ∂frame R i t) I := by
  have := p.paths.finite
  simp_rw [frame_readout p.toMicroscopic f g]
  intro t _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _
    (integrable_const _)
  · filter_upwards [p.no_jump t,p.gate t] with u k j
    have c : ContinuousAt (fun s => readout φ ψ (jointPoint i s u)) t :=
      (f.smooth.continuous.comp u.motion.continuous).continuousAt.mul
        (g.smooth.continuous.continuousAt.comp k)
    by_cases e : u ∈ present birth death t
    · rw [indicator_of_mem e]
      apply c.continuousWithinAt.tendsto.congr'
      filter_upwards [j] with s b
      rw [indicator_of_mem (b.mpr e)]
    rw [indicator_of_notMem e]
    apply tendsto_const_nhds.congr'
    filter_upwards [j] with s b
    rw [indicator_of_notMem (mt b.mp e)]
  · exact Eventually.of_forall fun s =>
      (((readout_cont f g).measurable.comp (jointPoint_meas _ _ _)).indicator
        (present_meas p.paths s)).aestronglyMeasurable
  exact Eventually.of_forall fun s => ae_of_all _ fun u => by
    by_cases e : u ∈ present birth death s
    · have q := readout_mem f g (jointPoint i s u)
      rw [indicator_of_mem e,Real.norm_of_nonneg q.1]
      exact q.2
    rw [indicator_of_notMem e,norm_zero]
    exact zero_le_one


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
