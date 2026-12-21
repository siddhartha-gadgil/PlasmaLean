/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSurfaceGradient

/-! # Periodic surface gradients of lifted clocks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields

private theorem derivative_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (a : ℝ × ℝ) (m : E) (h : ∀ q, f (q+a) = f q + m) (q : ℝ × ℝ) :
    fderiv ℝ f (q+a) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right,funext h,fderiv_add_const]

theorem surfaceGrad_periodic {K : ℝ × ℝ → Space} {F : ℝ × ℝ → ℝ} {m : ℝ}
    (kx : ∀ x t, K (x+2*π,t) = K (x,t)) (kt : ∀ x t, K (x,t+2*π) = K (x,t))
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m) :
    (∀ x t, surfaceGrad K F (x+2*π,t) = surfaceGrad K F (x,t)) ∧
    (∀ x t, surfaceGrad K F (x,t+2*π) = surfaceGrad K F (x,t)) := by
  have shift (a : ℝ × ℝ) (c : ℝ) (hK : ∀ q, K (q+a) = K q)
      (hF : ∀ q, F (q+a) = F q + c) (q : ℝ × ℝ) :
      surfaceGrad K F (q+a) = surfaceGrad K F q := by
    unfold surfaceGrad
    rw [derivative_shift a 0 (fun q => (hK q).trans (add_zero _).symm),
      derivative_shift a c hF]
  constructor
  · intro x t
    simpa using shift (2*π,0) 0 (by rintro ⟨x,t⟩; simp [kx]) (by rintro ⟨x,t⟩; simp [fx]) (x,t)
  intro x t
  simpa using shift (0,2*π) m (by rintro ⟨x,t⟩; simp [kt]) (by rintro ⟨x,t⟩; simp [ft]) (x,t)

theorem periodic_bound {X : ℝ × ℝ → Space} (cx : Continuous X)
    (px : ∀ x t, X (x+2*π,t) = X (x,t)) (pt : ∀ x t, X (x,t+2*π) = X (x,t)) :
    ∃ M : ℝ, 0 < M ∧ ∀ q, ‖X q‖^2 ≤ M := by
  have c : Continuous (fun q => ‖X q‖^2) := cx.norm.pow 2
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := 0) (b := 2*π)).prod
    (isCompact_Icc (a := 0) (b := 2*π))).exists_bound_of_continuousOn c.continuousOn
  refine ⟨|M|+1,by positivity,?_⟩
  rintro ⟨x,t⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun x => X (x,t-k • (2*π))) (2*π) := fun _ => px _ _
  have et : Function.Periodic (fun t => X (x,t)) (2*π) := pt x
  have h := hM (x-n • (2*π),t-k • (2*π)) ⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩
  have eq := (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)
  rw [eq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  exact h.trans (by linarith [le_abs_self M])

end PlasmaLean.Circular.Construction.Flow
