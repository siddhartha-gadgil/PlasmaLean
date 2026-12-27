/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularityOperator

/-! # Tangential L² regularity from compactly supported Cⁿ data -/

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


include mu inv

/-- A compactly supported Cⁿ extension of the volume load gives Cⁿ dependence of
its translated Riesz representative in the gradient Hilbert space. -/
theorem translatedLoad_regular {f : gradientSpace U} {F : Space → Space}
    (rep : ∀ u : potentials, ⟪f,testMap U u⟫ = ∫ x in U, ⟪F x,gradient u.val x⟫)
    (c : ContDiff ℝ n F) (k : HasCompactSupport F) :
    ContDiff ℝ n (P.translatedLoad f) := by
  obtain ⟨K,ck,fk⟩ := P.compact
  let W := tsupport F ∪ K
  have cw : IsCompact W := k.union ck
  let R := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space (EuclideanSpace.proj 0)
  let e : Space := EuclideanSpace.single 0 1
  have re (y : Space) : R y e = y := by
    change (e 0) • y = y
    simp [e]
  let G := fun t x => R (P.piolaMatrix t x (F (P.move t x)))
  have cg : ContDiff ℝ n (Function.uncurry G) :=
    R.contDiff.comp ((P.piolaMatrix_smooth.of_le (by simp)).clm_apply
      (c.comp (P.smooth.of_le (by simp))))
  have z (t x) (hx : x ∉ W) : G t x = 0 := by
    obtain ⟨hl,hk⟩ := not_or.mp hx
    simp [G,fk _ _ hk,image_eq_zero_of_notMem_tsupport hl]
  obtain ⟨M,cM,eq⟩ := regular_family cw cg z
  have : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.mpr cw.measure_lt_top.ne
  have m : MemLp (fun _ => e) 2 (volume.restrict (U ∩ W)) :=
    (memLp_const e).mono_measure (Measure.restrict_mono_set volume inter_subset_right)
  have h : P.translatedLoad f = graphLoad cw m ∘ M := by
    funext t
    apply Frequency.test_ext
    intro u
    rw [translatedLoad,ContinuousLinearMap.adjoint_inner_left,P.pullGradient_test mu inv,rep,
      P.piola_test mu inv,Function.comp_apply,
      graphLoad_pair cw m _ (fun x hx => (eq t x).trans (z t x hx))]
    apply integral_congr_ae
    filter_upwards [testVector_ae U u] with x hx
    change _ = ⟪M t x e,(testVector U u).val x⟫
    rw [eq,hx]
    exact (congrArg (fun y => ⟪y,gradient u.val x⟫) (re _)).symm
  rw [h]
  exact (graphLoad cw m).contDiff.comp cM

/-- Strong directional tangential L² derivatives of the weak solution up to the
order of the coefficient and volume forcing. The shift may act simultaneously on
multiple boundary components. No classical potential is assumed. -/
theorem gradient_regular {X : Type*} (A : X → ShapeCoefficient) (t : X)
    (ca : ContDiff ℝ n (⇑(A t))) (cp : IsCompact L)
    (fix : ∀ x, x ∉ L → A t x = ContinuousLinearMap.id ℝ Space)
    (ia : (GraphMetric.compress U A t).IsInvertible)
    {v : gradientSpace U} {F : Space → Space} (c : ContDiff ℝ n F) (k : HasCompactSupport F)
    (sol : ∀ u : potentials,
      ⟪GraphMetric.compress U A t v,testMap U u⟫ = ∫ x in U, ⟪F x,gradient u.val x⟫) :
    ContDiffAt ℝ n (fun s => P.pullGradient U s v) 0 :=
  P.pullGradient_regular mu inv rfl ia
    (P.translatedOperator_regular mu inv A t ca cp fix).contDiffAt
    (P.translatedLoad_regular mu inv sol c k).contDiffAt

/-- The local estimate propagates along the whole translation group, giving the
same tangential regularity at every shift parameter. -/
theorem orbit_regular {v : gradientSpace U} (c : ContDiffAt ℝ n (fun s => P.pullGradient U s v) 0) :
    ContDiff ℝ n (fun s => P.pullGradient U s v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have e : (fun s => P.pullGradient U s v) =
      fun s => P.pullGradient U t (P.pullGradient U (s-t) v) := by
    funext s
    rw [← P.pullGradient_add mu inv,sub_add_cancel]
  rw [e]
  have h : ContDiffAt ℝ n (fun s => P.pullGradient U s v) (t-t) := by rwa [sub_self]
  exact (P.pullGradient U t).contDiff.contDiffAt.comp t
    (h.comp (f := fun s => s - t) t (contDiffAt_id.sub contDiffAt_const))

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
