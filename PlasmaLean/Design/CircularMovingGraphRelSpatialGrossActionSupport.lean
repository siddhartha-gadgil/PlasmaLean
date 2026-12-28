/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentAlive

/-! # A finite support function for the centered kinetic action -/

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
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- A continuous extension to arbitrary endpoint differences of
the kinetic action less the light-speed action. The extension need
only agree with the physical quantity on the forward cone. -/
def affine (u : ℝ × Space) (p : Space) :=
  2*⟪p,u.2⟫ - (‖p‖^2 + SI.light^2)*u.1

def residual (u : ℝ × Space) :=
  sSup (affine u '' closedBall (0:Space) SI.light)

theorem affine_continuous : Continuous (Function.uncurry affine) := by
  unfold Function.uncurry affine
  fun_prop

theorem residual_continuous : Continuous residual :=
  (isCompact_closedBall (0:Space) SI.light).continuous_sSup affine_continuous

theorem maximum (u : ℝ × Space) :
    ∃ p : Space, ‖p‖ ≤ SI.light ∧ residual u = affine u p ∧
      ∀ q : Space, ‖q‖ ≤ SI.light → affine u q ≤ residual u := by
  have c : Continuous (affine u) :=
    affine_continuous.comp (continuous_const.prodMk continuous_id)
  have m (p : Space) : p ∈ closedBall (0:Space) SI.light ↔ ‖p‖ ≤ SI.light := by
    rw [mem_closedBall,dist_zero_right]
  obtain ⟨p,hp,k⟩ := (isCompact_closedBall (0:Space) SI.light).exists_isMaxOn
    ⟨0,(m 0).mpr (by rw [norm_zero]; exact light_pos.le)⟩ c.continuousOn
  have h : IsGreatest (affine u '' closedBall (0:Space) SI.light) (affine u p) :=
    ⟨mem_image_of_mem _ hp,by rintro _ ⟨_,hq,rfl⟩; exact k hq⟩
  exact ⟨p,(m p).mp hp,h.csSup_eq,fun q hq => (k ((m q).mpr hq)).trans_eq h.csSup_eq.symm⟩

theorem affine_le (u : ℝ × Space) {p : Space} (hp : ‖p‖ ≤ SI.light) :
    affine u p ≤ residual u := (maximum u).choose_spec.2.2 p hp

theorem residual_add (x y : ℝ × Space) :
    residual (x+y) ≤ residual x + residual y := by
  obtain ⟨p,hp,k,_⟩ := maximum (x+y)
  rw [k]
  refine le_trans ?_ (add_le_add (affine_le x hp) (affine_le y hp))
  simp only [affine,Prod.fst_add,Prod.snd_add,inner_add_right]
  exact le_of_eq (by ring)

theorem residual_homogeneous (u : ℝ × Space) {a : ℝ} (ha : 0 ≤ a) :
    residual (a • u) = a * residual u := by
  have l (p : Space) : affine (a • u) p = a * affine u p := by
    simp only [affine,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_right]
    ring
  apply le_antisymm
  · obtain ⟨p,hp,e,_⟩ := maximum (a • u)
    rw [e,l]
    exact mul_le_mul_of_nonneg_left (affine_le u hp) ha
  obtain ⟨p,hp,e,_⟩ := maximum u
  rw [e,← l]
  exact affine_le _ hp

theorem residual_zero : residual 0 = 0 := by
  simpa only [zero_smul,zero_mul] using residual_homogeneous (0:ℝ × Space) le_rfl

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
