/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedResidual

/-! # A coupled solenoidal divergence equation and its normal derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

variable (Q : AmbientShift) (T : Space) {A : Space → Space →L[ℝ] Space}

variable {φ : Space → ℝ} {v w z : gradientSpace U}


theorem matrix_row_mem {S : Space → Space} (cs : Continuous S) (ca : Continuous A)
    (v : gradientSpace U) : WindowL2 U (fun x => ⟪S x,A x (v.val x)⟫) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have c : Continuous (dualRow A S) := (adj.continuous.comp ca).clm_apply cs
  intro K cp
  simpa only [dualRow_pair] using row_mem cp c v

/-- Joint divergence of two terms, written separately to avoid derivatives of the
coefficient acting on a merely L² field. -/
def CoupledDiv (A : Space → Space →L[ℝ] Space) (u v : gradientSpace U) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x in U, ⟪gradient φ x,u.val x⟫) +
      (∫ x in U, ⟪gradient φ x,A x (v.val x)⟫) = 0

/-- The divergence residuals cancel, recovering a full normal derivative of
the sum from the two tangential energy derivatives of each term. -/
theorem coupled_normal (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    (ca : ContDiff ℝ 1 A) {u r s : gradientSpace U} (div : CoupledDiv A u v)
    (hr : HasDerivAt (fun t => P.pullGradient U t u) r 0)
    (hs : HasDerivAt (fun t => Q.pullGradient U t u) s 0)
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (hz : HasDerivAt (fun t => Q.pullGradient U t v) z 0) :
    EnergyDerivative U (fun x => ⟪P.angularNormal Q x,u.val x⟫ +
      ⟪P.angularNormal Q x,A x (v.val x)⟫) T := by
  let I := fun _ : Space => ContinuousLinearMap.id ℝ Space
  have ci : ContDiff ℝ 1 I := contDiff_const
  have cn : Continuous (P.angularNormal Q) :=
    (crossBilinear.continuous.comp P.generator_regular.continuous).clm_apply
      Q.generator_regular.continuous
  have l : WindowL2 U (fun x => ⟪P.angularNormal Q x,u.val x⟫) :=
    fun _ cp => row_mem cp cn u
  have m := matrix_row_mem cn ca.continuous v
  have d : WindowL2 U (P.fluxRate Q T I (fun _ => 0) u r s) :=
    fun _ cp => P.fluxRate_mem Q T cp ci continuous_const u r s
  have e : WindowL2 U (P.fluxRate Q T A (fun _ => 0) v w z) :=
    fun _ cp => P.fluxRate_mem Q T cp ca continuous_const v w z
  refine ⟨_,d.add e,?_⟩
  intro φ c k sub
  have sup : tsupport (φ * P.frameVolume Q T) ⊆ U := by
    refine Subset.trans (closure_mono ?_) sub
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [hx]
  have eq := div (φ * P.frameVolume Q T) (c.mul ((P.frameVolume_regular Q T).of_le (by simp))) k.mul_right sup
  have a := P.flux_residual Q T mu inv inq ci hr hs c k sub
  have b := P.flux_residual Q T mu inv inq ca hw hz c k sub
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (l.test_deriv c k T) (m.test_deriv c k T),
    integral_add (d.test c.continuous k) (e.test c.continuous k)]
  simp only [I,ContinuousLinearMap.id_apply] at a ⊢
  linarith

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
