/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitPerimeter

/-! # The positive variation of a particle leaving a smooth superlevel set -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Mollifier
variable {f : Space → ℝ}

def cost (f : Space → ℝ) (x v : Space) :=
  max (-(fderiv ℝ f x v)) 0

theorem continuous (c : ContDiff ℝ 1 f) : Continuous (Function.uncurry (cost f)) :=
  (((c.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd).neg.max continuous_const

theorem cost_eq (f : Space → ℝ) (x v : Space) :
    cost f x v = max ⟪v,-gradient f x⟫ 0 := by
  rw [cost,inner_neg_right,real_inner_comm]
  simp [gradient,InnerProductSpace.toDual_symm_apply]

theorem fderiv_off (p : 0 < δ) (m : MeasurableSet A) {x : Space}
    (e : x ∉ thickening δ A) : fderiv ℝ (fraction δ A) x = 0 := by
  have z := fraction_outside (x:=x) p m (fun y i j =>
    e (mem_thickening_iff.mpr ⟨y,j,by rw [dist_comm]; exact mem_ball.mp i⟩))
  apply IsLocalMin.fderiv_eq_zero
  apply Eventually.of_forall
  intro t
  change fraction δ A x ≤ fraction δ A t
  rw [z]
  exact (Mollifier.range p A t).1

theorem advance (c : ContDiff ℝ 1 f) (o : a ≤ b)
    {X V : ℝ → Space} (d : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t)
    (q : ContinuousOn V (Icc a b)) :
    f (X a) - f (X b) ≤ ∫ t in Ioc a b, cost f (X t) (V t) := by
  have h : ContinuousOn X (Icc a b) := fun t i => (d t i).continuousWithinAt
  have l : ContinuousOn (fun t => -(fderiv ℝ f (X t) (V t))) (Icc a b) :=
    (((c.continuous_fderiv one_ne_zero).comp_continuousOn h).clm_apply q).neg
  have m := (continuous c).comp_continuousOn (h.prodMk q)
  have e : ∀ t ∈ Ioo a b, HasDerivAt (fun t => -f (X t)) (-(fderiv ℝ f (X t) (V t))) t := by
    intro t j
    have r := (d t (Ioo_subset_Icc_self j)).hasDerivAt (Icc_mem_nhds j.1 j.2)
    exact (((c.differentiable one_ne_zero (X t)).hasFDerivAt).comp_hasDerivAt t r).neg
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le o
    (c.continuous.comp_continuousOn h).neg e (l.intervalIntegrable_of_Icc o (μ:=volume))
  simp only [intervalIntegral.integral_of_le o,Function.comp_apply,Pi.neg_apply,neg_sub_neg] at u
  refine u.symm.trans_le (setIntegral_mono_on
    ((l.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    ((m.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc ?_)
  exact fun t _ => le_max_left _ _

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
