/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockEnergy

/-! # A common thickness for finitely many low modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

theorem thickness {C η : ℝ} (pc : 0 < C) (pe : 0 < η) (S : Finset FaceMode) :
    ∃ d : ℝ, 0 < d ∧ ∀ h E F : ℝ, 0 < h → h < d → 0 ≤ E → 0 ≤ F →
      C*(h*E+F) ≤ η*(E+F/h) ∧ ∀ k ∈ S,
        C*(E*(h*halfWeight k^2)+F*halfWeight k^2) ≤ η*(E+F/h) := by
  obtain ⟨m,_,top⟩ := (insert 0 S).exists_max_image (fun k => halfWeight k ^ 2)
    ⟨0,Finset.mem_insert_self _ _⟩
  have hm : 1 ≤ halfWeight m ^ 2 := one_le_pow₀ (halfWeight_one m)
  have pm : 0 < halfWeight m ^ 2 := zero_lt_one.trans_le hm
  refine ⟨η/(C*halfWeight m^2),by positivity,?_⟩
  intro h E F ph hd ne nf
  have small := (lt_div_iff₀ (mul_pos pc pm)).mp hd
  have est (u : ℝ) (hu : u ≤ halfWeight m^2) :
      (C*u*h)*(E+F/h) ≤ η*(E+F/h) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_comm _ h]
    exact le_trans (by gcongr) small.le
  constructor
  · exact le_trans (le_of_eq (by field_simp)) (est 1 hm)
  intro k hk
  exact le_trans (le_of_eq (by field_simp)) (est _ (top k (Finset.mem_insert_of_mem hk)))

end PlasmaLean.Circular.Construction.Flow.Persist
