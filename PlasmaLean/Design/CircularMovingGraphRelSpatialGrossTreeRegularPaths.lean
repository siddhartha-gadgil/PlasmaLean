/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCadlag

/-! # Regular velocities on the same measured path law -/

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

structure RegularPaths (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (R : Measure (Tree.Path D)) : Prop extends Simultaneous D y i h R where
  regular : ∀ᵐ u ∂R, RegularVelocity (walk u)
  fixed : ∀ t ∈ Ioo (0 : ℝ) 10, ∀ᵐ u ∂R, SmoothAt (walk u) t

theorem regular_paths (l : Enclosed D y i) (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∃ R, RegularPaths D y i h R := by
  obtain ⟨a⟩ := schedules
  obtain ⟨N,L,Q,_,p⟩ := trackCluster a l m b
  have j := p.spatial l
  have k : Microscopic D y i h (Tree.law D Q) :=
    ⟨m,b,j,j.duration,p.kinematics,momentum_meas i,p.marked,p.velocity⟩
  refine ⟨Tree.law D Q,k.simultaneous,?_,?_⟩
  · have w := p.regular l
    rw [← p.recover] at w
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable w
  intro t z
  have w := p.smooth l z
  rw [← p.recover] at w
  exact ae_of_ae_map measurable_subtypeVal.aemeasurable w


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
