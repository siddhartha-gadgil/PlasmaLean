/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyReal


/-! # Propagation of the tangential curl constraint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Filter Topology Fields

theorem propagate_curl {Y : Space → Space} {p : Space} (sm : ContDiffAt ℝ 2 Y p)
    (eq : ∀ᶠ z in 𝓝 p,
      fderiv ℝ Y z (EuclideanSpace.single 2 1) 0 = fderiv ℝ Y z (EuclideanSpace.single 0 1) 2 ∧
      fderiv ℝ Y z (EuclideanSpace.single 2 1) 1 = fderiv ℝ Y z (EuclideanSpace.single 1 1) 2) :
    fderiv ℝ (fun z => fderiv ℝ Y z (EuclideanSpace.single 0 1) 1 -
      fderiv ℝ Y z (EuclideanSpace.single 1 1) 0) p (EuclideanSpace.single 2 1) = 0 := by
  let e := fun i : Fin 3 => (EuclideanSpace.single i 1 : Space)
  let L := fun i j : Fin 3 => (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Space (e i))
  let D := fderiv ℝ (fderiv ℝ Y) p
  have d : DifferentiableAt ℝ (fderiv ℝ Y) p :=
    (sm.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have df (i j) : HasFDerivAt (fun z => fderiv ℝ Y z (e i) j) ((L i j).comp D) p :=
    (L i j).hasFDerivAt.comp p d.hasFDerivAt
  have a : D (e 1) (e 2) 0 = D (e 1) (e 0) 2 :=
    DFunLike.congr_fun ((df 2 0).unique ((df 0 2).congr_of_eventuallyEq
      (eq.mono fun _ h => h.1))) (e 1)
  have b : D (e 0) (e 2) 1 = D (e 0) (e 1) 2 :=
    DFunLike.congr_fun ((df 2 1).unique ((df 1 2).congr_of_eventuallyEq
      (eq.mono fun _ h => h.2))) (e 0)
  have sym (i j) : D (e i) (e j) = D (e j) (e i) :=
    sm.isSymmSndFDerivAt (by simp) _ _
  have step := DFunLike.congr_fun ((df 0 1).sub (df 1 0)).fderiv (e 2)
  refine step.trans ?_
  change D (e 2) (e 0) 1 - D (e 2) (e 1) 0 = 0
  rw [sym 2 0,sym 2 1,b,a,sym 0 1,sub_self]

end PlasmaLean.Circular.Construction.Flow.Cauchy
