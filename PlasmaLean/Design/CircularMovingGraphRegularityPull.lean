/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPulledEnergy
public import PlasmaLean.Design.CircularMovingLoadRiesz

/-! # Ambient translations on the completed gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

namespace AmbientShift

variable (P : AmbientShift) {U : Set Space} (mu : MeasurableSet U)
  (inv : ∀ t, P.move t '' U = U)

/-- Pullback of a compact test potential by the ambient flow. -/
def pullTest (t : ℝ) : potentials →ₗ[ℝ] potentials where
  toFun u := ⟨u.val ∘ P.move t,(test_regularity u).1.comp ((P.regular t).of_le (by simp)),
    (test_regularity u).2.comp_homeomorph (P.homeomorph t)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include mu inv in
/-- The translated pairing is represented by the inverse shift metric. -/
theorem pullTest_pair (t : ℝ) (u v : potentials) :
    ⟪testMap U (P.pullTest t u),testMap U (P.pullTest t v)⟫ =
      ⟪P.metricOperator U (-t) (testMap U u),testMap U v⟫ := by
  rw [P.metricOperator_pair]
  change ⟪(testVector U _).val,(testVector U _).val⟫ = _
  rw [L2.inner_def]
  have c (w : potentials) : ContDiff ℝ 1 (P.pullTest t w).val :=
    (test_regularity _).1.of_le (by norm_num)
  have h := P.dirichlet_change (-t) mu (inv _) (c u) (c v)
  have back (w : potentials) : (P.pullTest t w).val ∘ P.move (-t) = w.val := by
    funext x
    exact congrArg w.val (by simpa using P.inverse (-t) x)
  rw [back,back] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [testVector_ae U (P.pullTest t u),testVector_ae U (P.pullTest t v)] with x hu hv
    rw [hu,hv]
  · apply integral_congr_ae
    filter_upwards [testVector_ae U u,testVector_ae U v] with x hu hv
    change _ = ⟪P.metric (-t) x ((testVector U u).val x),(testVector U v).val x⟫
    rw [hu,hv]

include mu inv in
theorem pullTest_bound (t : ℝ) (u : potentials) :
    ‖testMap U (P.pullTest t u)‖ ≤ Real.sqrt ‖P.metricOperator U (-t)‖ * ‖testMap U u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,P.pullTest_pair mu inv,mul_pow,Real.sq_sqrt (norm_nonneg (P.metricOperator U (-t)))]
  exact (real_inner_le_norm _ _).trans (by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((P.metricOperator U (-t)).le_opNorm _) (norm_nonneg _))

/-- Translation of a weak gradient, defined by completion from compact test potentials. -/
def pullGradient (U : Set Space) (t : ℝ) : gradientSpace U →L[ℝ] gradientSpace U :=
  ((testMap U).comp (P.pullTest t)).extendOfNorm (testMap U)

include mu inv

/-- The extended action agrees with composition on compact test potentials. -/
theorem pullGradient_test (t : ℝ) (u : potentials) :
    P.pullGradient U t (testMap U u) = testMap U (P.pullTest t u) := by
  unfold pullGradient
  rw [LinearMap.extendOfNorm_eq (testMap_dense U) ⟨_,P.pullTest_bound mu inv t⟩]
  rfl

/-- The completed action fixes gradients at time zero. -/
theorem pullGradient_zero : P.pullGradient U 0 = ContinuousLinearMap.id ℝ (gradientSpace U) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (testMap_dense U).induction_on (p := fun z => P.pullGradient U 0 z = z) x
    (isClosed_eq (P.pullGradient U 0).continuous continuous_id)
  intro u
  rw [P.pullGradient_test mu inv]
  exact congrArg (testMap U) (Subtype.ext (funext fun y => congrArg u.val (P.zero y)))

/-- The completed pullbacks obey the translation group law. -/
theorem pullGradient_add (s t : ℝ) (x : gradientSpace U) :
    P.pullGradient U (s+t) x = P.pullGradient U t (P.pullGradient U s x) := by
  apply (testMap_dense U).induction_on (p := fun z =>
    P.pullGradient U (s+t) z = P.pullGradient U t (P.pullGradient U s z)) x
    (isClosed_eq (P.pullGradient U (s+t)).continuous
      ((P.pullGradient U t).continuous.comp (P.pullGradient U s).continuous))
  intro u
  rw [P.pullGradient_test mu inv,P.pullGradient_test mu inv,P.pullGradient_test mu inv]
  exact congrArg (testMap U) (Subtype.ext (funext fun y => congrArg u.val (P.add s t y)))

/-- Reversing the shift undoes its action on the completed energy space. -/
theorem pullGradient_inverse (t : ℝ) (x : gradientSpace U) :
    P.pullGradient U (-t) (P.pullGradient U t x) = x := by
  rw [← P.pullGradient_add mu inv,add_neg_cancel,P.pullGradient_zero mu inv]
  rfl

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
