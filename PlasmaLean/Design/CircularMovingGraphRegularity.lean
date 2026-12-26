/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularityPull
public import PlasmaLean.Design.CircularMovingJetPair

/-! # Tangential energy derivatives by simultaneous translation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

namespace AmbientShift

variable (P : AmbientShift) {U : Set Space} (mu : MeasurableSet U)
  (inv : ∀ t, P.move t '' U = U)


open scoped ContDiff

/-- Simultaneously transport the two arguments of a weak form by the inverse shift. -/
def translatedOperator (A : gradientSpace U →L[ℝ] gradientSpace U) (t : ℝ) :=
  (P.pullGradient U (-t)).adjoint.comp (A.comp (P.pullGradient U (-t)))

/-- Dual transport of a load represented by a gradient. -/
def translatedLoad (f : gradientSpace U) (t : ℝ) :=
  (P.pullGradient U (-t)).adjoint f

include mu inv

variable {A : gradientSpace U →L[ℝ] gradientSpace U} {v f : gradientSpace U}

/-- The translated weak equation has exactly the translated solution. -/
theorem translated_equation (sol : A v = f) (t : ℝ) :
    P.translatedOperator A t (P.pullGradient U t v) = P.translatedLoad f t := by
  simp only [translatedOperator,translatedLoad,ContinuousLinearMap.comp_apply,
    P.pullGradient_inverse mu inv,sol]

/-- At zero the simultaneous shift fixes every operator. -/
theorem translatedOperator_zero (A : gradientSpace U →L[ℝ] gradientSpace U) :
    P.translatedOperator A 0 = A := by
  simp [translatedOperator,P.pullGradient_zero mu inv,ContinuousLinearMap.adjoint_id]

/-- The simultaneous translation of the unperturbed Neumann form is the smooth
Dirichlet metric operator, even though translation is not norm smooth on L². -/
theorem translatedOperator_id (t : ℝ) :
    P.translatedOperator (ContinuousLinearMap.id ℝ (gradientSpace U)) t = P.metricOperator U t := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  simp only [translatedOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_left]
  refine (testMap_dense U).induction_on (p := fun z =>
    ⟪P.pullGradient U (-t) z,P.pullGradient U (-t) y⟫ =
    ⟪P.metricOperator U t z,y⟫) x
    (isClosed_eq ((P.pullGradient U (-t)).continuous.inner continuous_const)
      ((P.metricOperator U t).continuous.inner continuous_const)) ?_
  intro u
  refine (testMap_dense U).induction_on (p := fun z =>
    ⟪P.pullGradient U (-t) (testMap U u),P.pullGradient U (-t) z⟫ =
    ⟪P.metricOperator U t (testMap U u),z⟫) y
    (isClosed_eq (continuous_const.inner (P.pullGradient U (-t)).continuous)
      (continuous_const.inner continuous_id)) ?_
  intro w
  rw [P.pullGradient_test mu inv,P.pullGradient_test mu inv,P.pullTest_pair mu inv,neg_neg]

/-- Local inverse representation of the orbit of a solution. -/
theorem pullGradient_eq_inverse (sol : A v = f) (ia : A.IsInvertible)
    (ca : ContinuousAt (P.translatedOperator A) 0) :
    (fun t => P.pullGradient U t v) =ᶠ[𝓝 0]
      fun t => (P.translatedOperator A t).inverse (P.translatedLoad f t) := by
  have i0 : (P.translatedOperator A 0).IsInvertible := by
    rwa [P.translatedOperator_zero mu inv]
  filter_upwards [ca.eventually i0.eventually_nhds] with t ht
  apply ht.injective
  rw [P.translated_equation mu inv sol,ht.self_apply_inverse]

/-- Strong tangential differentiability of any finite order, or smoothness, follows
from differentiating the translated equation on the fixed Hilbert space. -/
theorem pullGradient_regular {n : WithTop ℕ∞} (sol : A v = f) (ia : A.IsInvertible)
    (ca : ContDiffAt ℝ n (P.translatedOperator A) 0)
    (cf : ContDiffAt ℝ n (P.translatedLoad f) 0) :
    ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0 := by
  have i0 : (P.translatedOperator A 0).IsInvertible := by
    rwa [P.translatedOperator_zero mu inv]
  exact (((i0.contDiffAt_map_inverse (n := n)).comp 0 ca).clm_apply cf).congr_of_eventuallyEq
    (P.pullGradient_eq_inverse mu inv sol ia ca.continuousAt)

/-- Uniform strong L² bounds for all angular derivatives of a family of solutions.
The estimates retain the weight of the translated right hand sides. -/
theorem pullGradient_bounds {ι : Type*} {w : ι → ℝ} {v f : ι → gradientSpace U}
    (sol : ∀ i, A (v i) = f i) (ia : A.IsInvertible)
    (ca : ContDiffAt ℝ ∞ (P.translatedOperator A) 0)
    (cf : JetBound w (fun i => P.translatedLoad (f i))) :
    JetBound w (fun i t => P.pullGradient U t (v i)) := by
  have i0 : (P.translatedOperator A 0).IsInvertible := by
    rwa [P.translatedOperator_zero mu inv]
  have H := cf.action ((i0.contDiffAt_map_inverse (n := ∞)).comp 0 ca)
  refine ⟨fun i => P.pullGradient_regular mu inv (sol i) ia ca (cf.smooth i),fun n => ?_⟩
  obtain ⟨C,pC,b⟩ := H.bound n
  refine ⟨C,pC,fun i => ?_⟩
  rw [(P.pullGradient_eq_inverse mu inv (sol i) ia ca.continuousAt).iteratedDeriv_eq n]
  exact b i

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
