/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUpperContact

/-! # Reversibility of the eikonal equation characterizes classical solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}


theorem Dominated.opposite (dom : Dominated A F) : Dominated A (-F) := by
  intro x y M b
  simp only [Pi.neg_apply,neg_sub_neg]
  apply dom
  intro z hz
  rw [segment_symm] at hz
  rw [← neg_sub y x,map_neg,norm_neg]
  exact b z hz

theorem ViscosityEikonal.reverse_of_diff (sol : ViscosityEikonal A F)
    (dom : Dominated A F) (ca : Continuous A) (df : Differentiable ℝ F) :
    ViscosityEikonal A (-F) := by
  refine ⟨sol.1.neg,?_⟩
  intro x G dg eq
  refine ⟨fun above => dominated_upper ca dom.opposite dg eq above,?_⟩
  intro below
  have min : IsLocalMin (-F-G) x := by
    filter_upwards [below] with y ly
    change -F x - G x ≤ -F y - G y
    rw [eq]
    simp only [Pi.neg_apply] at ly ⊢
    linarith
  have z := min.fderiv_eq_zero
  rw [fderiv_sub (df x).neg dg,fderiv_neg,sub_eq_zero] at z
  obtain ⟨v,nv,sat⟩ := (sol.2 x F (df x) rfl).2 (Eventually.of_forall fun _ => le_rfl)
  refine ⟨-v,neg_ne_zero.mpr nv,?_⟩
  rw [← z,map_neg,norm_neg,neg_apply,map_neg,neg_neg]
  exact sat

theorem ViscosityEikonal.reverse_iff (sol : ViscosityEikonal A F) (dom : Dominated A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖) :
    ViscosityEikonal A (-F) ↔ ContDiff ℝ 1 F := by
  have ca : Continuous A := by
    have l : LipschitzWith ⟨C,Cp.le⟩ A := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact lip x y
    exact l.continuous
  refine ⟨?_,fun d => sol.reverse_of_diff dom ca (d.differentiable (by norm_num))⟩
  intro rev
  obtain ⟨D,R,pd,pr,h⟩ := second_bound sol dom cp Cp lo hi lip
  obtain ⟨E,S,ep,sp,k⟩ := second_bound rev dom.opposite cp Cp lo hi lip
  have bound (x) : ‖A x‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ Cp.le (hi x)
  apply (h.classical_iff pd pr (dom.lipschitz bound)).mpr
  intro x
  simpa using k.upper_contact ep sp (dom.opposite.lipschitz bound) x

end PlasmaLean.Circular.Construction.Flow
