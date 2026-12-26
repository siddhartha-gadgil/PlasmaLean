/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularityChange
public import PlasmaLean.Design.CircularMovingAtomLoads

/-! # Strong angular regularity of weak Neumann solutions -/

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


variable {L : Set Space} {n : ℕ}

private theorem fixedMatrix (K : Set Space) (cp : IsCompact K)
    (fix : ∀ t x, x ∉ K → P.move t x = x) (t : ℝ) (x : Space) (hx : x ∉ K) :
    P.shiftMatrix (fun _ => ContinuousLinearMap.id ℝ Space) t x =
      ContinuousLinearMap.id ℝ Space := by
  have e : ∀ t, P.jac t x = ContinuousLinearMap.id ℝ Space := by
    intro s
    have h : P.move s =ᶠ[𝓝 x] id := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact fix s y hy
    rw [jac,h.fderiv_eq,fderiv_id]
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [shiftMatrix,piolaMatrix,backward,fix _ _ hx,e,di,ContinuousLinearMap.adjoint_id]

theorem shiftMatrix_family {A : ShapeCoefficient}
    (ca : ContDiff ℝ n (⇑A)) (cp : IsCompact L)
    (fix : ∀ x, x ∉ L → A x = ContinuousLinearMap.id ℝ Space) :
    ∃ M : ℝ → ShapeCoefficient, ContDiff ℝ n M ∧ ∀ t x, M t x = P.shiftMatrix A t x := by
  obtain ⟨K,ck,fk⟩ := P.compact
  refine regular_family (cp.union ck) (P.shiftMatrix_regular ca)
    (a := ContinuousLinearMap.id ℝ Space) ?_
  intro t x hx
  obtain ⟨hl,hk⟩ := not_or.mp hx
  rw [← P.fixedMatrix K ck fk t x hk]
  simp only [shiftMatrix,fk _ _ hk,fix x hl]

/-- Test representation of the coefficient compressed to weak gradients. -/
theorem compress_test {X : Type*} (A : X → ShapeCoefficient) (t : X) (u v : potentials) :
    ⟪GraphMetric.compress U A t (testMap U u),testMap U v⟫ =
    ∫ x in U, ⟪A t x (gradient u.val x),gradient v.val x⟫ := by
  change ⟪(gradientSpace U).orthogonalProjectionOnto
    (multiplier U (A t) (testVector U u).val),testVector U v⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply (A t) (testVector U u).val,
    testVector_ae U u,testVector_ae U v] with x hm hu hv
  rw [hm,hu,hv]

include mu inv

/-- Spatial Cⁿ regularity of the compactly perturbed elliptic coefficient gives
Cⁿ operator norm dependence after translating the form simultaneously. -/
theorem translatedOperator_regular {X : Type*} (A : X → ShapeCoefficient) (t : X)
    (ca : ContDiff ℝ n (⇑(A t))) (cp : IsCompact L)
    (fix : ∀ x, x ∉ L → A t x = ContinuousLinearMap.id ℝ Space) :
    ContDiff ℝ n (P.translatedOperator (GraphMetric.compress U A t)) := by
  obtain ⟨M,cM,e⟩ := P.shiftMatrix_family ca cp fix
  have eq : P.translatedOperator (GraphMetric.compress U A t) = GraphMetric.compress U M := by
    funext s
    apply ContinuousLinearMap.ext
    intro z
    refine (testMap_dense U).induction_on (p := fun v =>
      P.translatedOperator (GraphMetric.compress U A t) s v = GraphMetric.compress U M s v)
      z (isClosed_eq (P.translatedOperator _ _).continuous (GraphMetric.compress _ _ _).continuous) ?_
    intro u
    apply Frequency.test_ext
    intro v
    simp only [translatedOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
      P.pullGradient_test mu inv,compress_test,e]
    exact P.shiftMatrix_test mu inv s (A t) u v
  rw [eq]
  exact contDiff_const.clm_comp (((multiplier U).contDiff.comp cM).clm_comp contDiff_const)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
