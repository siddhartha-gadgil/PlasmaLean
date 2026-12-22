/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBend

/-! # Continuous periodic bend along a tangential field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem field_bend {K Y N : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) (ay : AnalyticOnNhd ℝ Y univ)
    (tan : ∀ z, ∃ v, fderiv ℝ K z v = Y z) (cn : Continuous N) :
    ∃ U : Plane → Plane, AnalyticOnNhd ℝ U univ ∧ (∀ z, fderiv ℝ K z (U z) = Y z) ∧
      Continuous (bend K N U) ∧ ∀ d, (∀ z, K (z+d) = K z) → (∀ z, Y (z+d) = Y z) →
        (∀ z, N (z+d) = N z) → ∀ z, bend K N U (z+d) = bend K N U z := by
  obtain ⟨U,au,du⟩ := wall_components ak imm ay tan
  have cu := au.continuous
  have ck : Continuous (fderiv ℝ (fderiv ℝ K)) :=
    continuous_iff_continuousAt.mpr fun z => (ak z trivial).fderiv.fderiv.continuousAt
  refine ⟨U,au,du,((ck.clm_apply cu).clm_apply cu).inner cn,?_⟩
  intro d pk py pn z
  have dk (t) : fderiv ℝ K (t+d) = fderiv ℝ K t := by
    rw [← fderiv_comp_add_right,funext pk]
  have ddk : fderiv ℝ (fderiv ℝ K) (z+d) = fderiv ℝ (fderiv ℝ K) z := by
    rw [← fderiv_comp_add_right,funext dk]
  have pu : U (z+d) = U z := by
    apply imm (z+d)
    rw [du,py,dk,du]
  unfold bend
  rw [ddk,pu,pn]

end PlasmaLean.Circular.Construction.Flow.Persist
