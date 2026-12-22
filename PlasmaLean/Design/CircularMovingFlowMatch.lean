/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowStep

/-! # Matching uniform transport charts with real trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy



namespace Travel



def embL : Input →L[ℝ] Point :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Plane)).prod
    (((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ Plane))

theorem step_match {F : Point → Point} {p : Input} {V : Space → Space} {r M : ℝ}
    (hr : 0 < r) (af : AnalyticOnNhd ℂ F (ball (emb p) r))
    (bd : ∀ z ∈ ball (emb p) r, ‖F z‖ ≤ M)
    (eq : ∀ y ∈ ball p r, F (emb y) = emb (1,speedOf V y.1 y.2))
    {a b : ℝ} (ti : |b-a| < stepRadius r M) {y : ℝ → Plane}
    (near : ∀ t ∈ uIcc a b, (t,y t) ∈ ball p (stepRadius r M))
    (dy : ∀ t ∈ uIcc a b, HasDerivAt y (speedOf V t (y t)) t) :
    step F (emb p) (emb (a,y a),↑(b-a)) = emb (b,y b) := by
  let L := step F (emb p)
  let f := fun t : ℝ => (emb (t,y t),((b-t : ℝ) : ℂ))
  obtain ⟨an,h⟩ := step_control hr af bd
  have d (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (L ∘ f) 0 t := by
    have m : f t ∈ ball (emb p,0) (stepRadius r M) := by
      have ne := mem_ball.mp (near t ht)
      have le : dist b t ≤ dist a b := Real.dist_le_of_mem_uIcc right_mem_uIcc ht
      rw [dist_comm a b,Real.dist_eq,Real.dist_eq] at le
      rw [mem_ball,Prod.dist_eq]
      simp only [f,emb_dist,dist_zero_right,
        Complex.norm_real,Real.norm_eq_abs]
      exact max_lt ne (le.trans_lt ti)
    have de : HasDerivAt (fun t => emb (t,y t)) (F (emb (t,y t))) t := by
      rw [eq _ (ball_subset_ball (stepRadius_le hr M) (near t ht))]
      exact embL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (dy t ht))
    have dt : HasDerivAt (fun t => ((b-t : ℝ) : ℂ)) (-1) t := by
      rw [show (-1:ℂ) = Complex.ofRealCLM (-1) by simp]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).const_sub b)
    have df : HasDerivAt f (F (f t).1,-1) t := de.prodMk dt
    have c := ((an _ m).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t df
    have zero : fderiv ℂ L (f t) (F (f t).1,-1) = 0 := by
      rw [show (F (f t).1,(-1:ℂ)) = (F (f t).1,(0:ℂ)) - (0,1) by simp,
        map_sub,sub_eq_zero]
      exact (h _ m).2.symm
    exact zero ▸ (show HasDerivAt (L ∘ f) (fderiv ℂ L (f t) (F (f t).1,-1)) t from c)
  have e := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt)
    (fun t ht => le_of_eq ((d t ht).deriv ▸ norm_zero))
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  rw [zero_mul] at e
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))
  simpa [Function.comp_apply,f,L,step_initial] using e.symm

end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
