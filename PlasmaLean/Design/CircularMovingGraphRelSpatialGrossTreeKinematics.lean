/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeMomentum

/-! # Kinematics of the recovered momentum process on the whole active interval -/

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

theorem measured_image (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) :
    ∀ᵐ z ∂measuredVelocities D y i h, SI.speed i (invert i z.2) = z.2 := by
  have k : Measurable (fun z : Event × Space => SI.speed i (invert i z.2)) :=
    (SI.speed_smooth i).continuous.measurable.comp ((invert_meas i).comp measurable_snd)
  apply (ae_map_iff actual_meas.aemeasurable (measurableSet_eq_fun k measurable_snd)).mpr
  filter_upwards [phase_supported m b] with z u
  change SI.speed i (invert i (SI.speed z.2.1 z.2.2)) = SI.speed z.2.1 z.2.2
  rw [u.1,invert_speed]

theorem Sequence.velocity [L.NeBot] (p : Sequence a D y i h N L Q) :
    Splice.velocities (Tree.law D Q) birth death walk = measuredVelocities D y i h :=
  p.velocities.trans p.borel

theorem Sequence.kinetic [L.NeBot] (p : Sequence a D y i h N L Q) :
    ∀ᵐ z ∂alive (Tree.law D Q), SI.speed i (momentum i z.2 z.1) = deriv (walk z.2) z.1 := by
  have w := measured_image (D:=D) (y:=y) (i:=i) (p.prepared 0).regular (p.prepared 0).positive
  rw [← p.velocity] at w
  exact ae_of_ae_map observable.joint.aemeasurable w

theorem Path.motion (u : Tree.Path D) : Trajectory D (birth u) (death u) (walk u) :=
  Splice.causal_iff.mp u.property

theorem pathwise [IsFiniteMeasure R] {G : ℝ × Tree.Path D → Prop}
    (b : ∀ᵐ z ∂alive R, G z) :
    ∀ᵐ u ∂R, ∀ᵐ t ∂volume.restrict (Icc (birth u) (death u)), G (t,u) := by
  have m := living_measurable (observable (D:=D)).begins observable.ends
  rw [alive,Action.population,ae_restrict_iff' m,Current.slab,← Measure.prod_swap] at b
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable b)]
    with u k
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc u.motion.first.1 u.motion.last.2) k] with t j e
  exact e ⟨j.1.le,j.2⟩

theorem Sequence.kinematics [L.NeBot] (p : Sequence a D y i h N L Q) :
    ∀ᵐ u ∂Tree.law D Q, ∀ᵐ t ∂volume.restrict (Icc (birth u) (death u)),
      HasDerivAt (walk u) (SI.speed i (momentum i u t)) t := by
  let := p.finite
  filter_upwards [pathwise p.kinetic] with u k
  filter_upwards [k,ae_restrict_of_ae (Current.lipschitz u.motion).ae_differentiableAt_real]
    with t e v
  rw [e]
  exact v.hasDerivAt

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
