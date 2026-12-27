/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeRate

/-! # Differentiation of compact source terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric


variable {f : gradientSpace U}

theorem source_derivative {M : ℝ → ShapeCoefficient} (cm : ContDiff ℝ (↑n+1) M)
    (ck : IsCompact K) (off : ∀ t x, x ∉ K → M t x = 0)
    {H : ℝ → Space → Space →L[ℝ] Space}
    (ch : ContDiff ℝ (↑n+1) (Function.uncurry H)) (eq : ∀ t x, M t x = H t x)
    (e : Space) (m : MemLp (fun _ => e) 2 (volume.restrict (U ∩ K))) :
    Cascade A n (deriv (graphLoad ck m ∘ M) 0) := by
  let B := deriv M 0
  have sm := MatrixData.derivative (n := n) cm ck (fun t x hx => by rw [off t x hx,off 0 x hx]) ch eq
  have zero (x : Space) (hx : x ∉ K) : B x = 0 := by
    let ev : ShapeCoefficient →L[ℝ] (Space →L[ℝ] Space) := BoundedContinuousFunction.evalCLM ℝ x
    have a := ev.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (cm.differentiable (by simp) 0).hasDerivAt
    change HasDerivAt (fun t => M t x) (B x) 0 at a
    exact a.unique ((hasDerivAt_const (0:ℝ) (0 : Space →L[ℝ] Space)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => off t x hx))
  have d := (graphLoad ck m).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (cm.differentiable (by simp) 0).hasDerivAt
  rw [d.deriv]
  refine .source _ (fun x => B x e) (sm.smooth.clm_apply contDiff_const)
    (HasCompactSupport.of_support_subset_isCompact ck ?_) ?_
  · intro x hx
    by_contra h
    exact hx (by simp [zero x h])
  intro u
  change ⟪graphLoad ck m B,testMap U u⟫ = _
  rw [graphLoad_pair ck m B zero]
  apply integral_congr_ae
  filter_upwards [testVector_ae U u] with x hx
  change ⟪B x e,(testVector U u).val x⟫ = _
  rw [hx]

theorem source_rate (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    {F : Space → Space}
    (rep : ∀ u : potentials, ⟪f,testMap U u⟫ = ∫ x in U, ⟪F x,gradient u.val x⟫)
    (c : ContDiff ℝ (↑(n+1 : ℕ)) F) (k : HasCompactSupport F) :
    Cascade A n (deriv (P.translatedLoad f) 0) := by
  obtain ⟨K,ck,fk⟩ := P.compact
  let W := tsupport F ∪ K
  have cw : IsCompact W := k.union ck
  let R := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space (EuclideanSpace.proj 0)
  let e : Space := EuclideanSpace.single 0 1
  have re (y : Space) : R y e = y := by
    change (e 0) • y = y
    simp [e]
  let G := fun t x => R (P.piolaMatrix t x (F (P.move t x)))
  have cg : ContDiff ℝ (↑(n+1 : ℕ)) (Function.uncurry G) :=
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
  rw [Nat.cast_succ] at cg cM
  exact source_derivative (n := n) (H := G) cM cw
    (fun t x hx => (eq t x).trans (z t x hx)) cg eq e m

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
