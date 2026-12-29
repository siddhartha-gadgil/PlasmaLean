/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxMoving

/-! # Space and time derivatives of an advected test -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {x : Space} {r t : ℝ}

def shift (g : Space → ℝ) (T : ℝ) (v : Space) (r : ℝ) (x : Space) :=
  g (x + (T-r) • v)

def tangent (g : Space → ℝ) (T : ℝ) (v : Space) (r : ℝ) (x : Space) :=
  fderiv ℝ g (x + (T-r) • v) v

theorem shift_smooth (c : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (shift g T v r) :=
  c.comp (contDiff_id.add contDiff_const)

theorem tangent_smooth (c : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (tangent g T v r) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ g) := c.fderiv_right (by simp)
  exact (d.comp (contDiff_id.add contDiff_const)).clm_apply contDiff_const

theorem tangent_cont (c : ContDiff ℝ ∞ g) : Continuous (Function.uncurry (tangent g T v)) := by
  have d := c.continuous_fderiv (by simp)
  exact (d.comp (continuous_snd.add
    ((continuous_const.sub continuous_fst).smul continuous_const))).clm_apply continuous_const

theorem shift_gradient (c : ContDiff ℝ ∞ g) :
    fderiv ℝ (shift g T v r) x = fderiv ℝ g (x + (T-r) • v) := by
  have z := ((c.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).add_const ((T-r) • v))).fderiv
  unfold shift
  simpa only [id_eq,Function.comp_def,ContinuousLinearMap.comp_id] using z

theorem shift_deriv (c : ContDiff ℝ ∞ g) (x : Space) (r : ℝ) :
    HasDerivAt (fun u => shift g T v u x) (-tangent g T v r x) r := by
  have j := (((hasDerivAt_id' r).const_sub T).smul_const v).const_add x
  rw [neg_smul,one_smul] at j
  have h := (c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r j
  rw [map_neg] at h
  exact h

theorem tangent_sub (c : ContDiff ℝ ∞ g) :
    tsupport (tangent g T v r) ⊆ tsupport (shift g T v r) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x h
  by_contra j
  apply h
  rw [tangent,← shift_gradient c,fderiv_of_notMem_tsupport ℝ j]
  rfl

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
