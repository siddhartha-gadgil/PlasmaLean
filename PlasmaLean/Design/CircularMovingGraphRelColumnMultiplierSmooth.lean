/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedRecover
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedKernel

/-! # Smooth moving pair weights from a joint test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {W : ℝ → Y × Y → ℝ}

def timePart (W : ℝ → Y × Y → ℝ) (t : ℝ) (x : Y × Y) :=
  deriv (fun s => W s x) t

theorem slices (c : ContDiff ℝ ∞ (Function.uncurry W)) (t : ℝ) :
    ContDiff ℝ ∞ (W t) := c.comp (contDiff_const.prodMk contDiff_id)

theorem times (c : ContDiff ℝ ∞ (Function.uncurry W)) (x : Y × Y) (t : ℝ) :
    HasDerivAt (fun s => W s x) (timePart W t x) t :=
  ((c.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt

theorem partial_apply (c : ContDiff ℝ ∞ (Function.uncurry W)) (x : Y × Y) (t : ℝ) :
    timePart W t x = fderiv ℝ (Function.uncurry W) (t,x) (1,0) := by
  have j := ((c.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  exact (times c x t).unique j

theorem spatial_apply (c : ContDiff ℝ ∞ (Function.uncurry W)) (x : Y × Y) (t : ℝ) :
    fderiv ℝ (W t) x =
      (fderiv ℝ (Function.uncurry W) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ (Y × Y)) := by
  have h := (c.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) t x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x))
  exact h.fderiv

theorem joint_gradient (c : ContDiff ℝ ∞ (Function.uncurry W)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => fderiv ℝ (W t))) := by
  have f := (c.fderiv_right (m:=∞) (by simp)).clm_comp
    (contDiff_const (c:=ContinuousLinearMap.inr ℝ ℝ (Y × Y)))
  convert f using 1
  funext z
  exact spatial_apply c z.2 z.1

theorem joint_spin (c : ContDiff ℝ ∞ (Function.uncurry W)) (i : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => pairedRotation i (W t))) :=
  (joint_gradient c).clm_apply ((pairedTangent_smooth i).comp contDiff_snd)

theorem joint_angular (c : ContDiff ℝ ∞ (Function.uncurry W)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => pairedAngular (W t))) :=
  ContDiff.sum (s:=Finset.univ) fun i _ => joint_spin (joint_spin c i) i

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
