/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermInduced


/-! # Surface gradient, metric energy and velocity components -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

private theorem plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × ℝ →L[ℝ] E) (v : ℝ × ℝ) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem induced_gradient (K B : Map3) (F : Label) (z : ℝ × ℝ) :
    fderiv ℝ K z (components (induced K B) F z) = surfaceGrad K F z := by
  rw [plane]
  simp only [components,induced,surfaceGrad]
  congr 2 <;> ring

theorem induced_energy {K B : Map3} (F : Label) {z : ℝ × ℝ}
    (imm : Function.Injective (fderiv ℝ K z)) :
    (induced K B).energy z (fderiv ℝ F z (1,0)) (fderiv ℝ F z (0,1)) =
      ‖surfaceGrad K F z‖^2 := by
  have eq := (surfaceGrad_spec (F := F) imm).2 (components (induced K B) F z)
  rw [induced_gradient,real_inner_self_eq_norm_sq,plane] at eq
  rw [eq]
  simp only [components,MetricData.energy,smul_eq_mul]
  ring

theorem induced_velocity {K B : Map3} {F : Label} {z : ℝ × ℝ}
    (imm : Function.Injective (fderiv ℝ K z)) {ω a : ℝ}
    (vel : fderiv ℝ K z (ω,1) = a • B z)
    (pot : ∀ v, ⟪B z, fderiv ℝ K z v⟫ = fderiv ℝ F z v) (pa : 0 < a) :
    surfaceGrad K F z = B z ∧ components (induced K B) F z = (ω/a,1/a) := by
  have back : fderiv ℝ K z (ω/a,1/a) = B z := by
    rw [show (ω/a,1/a) = a⁻¹ • ((ω,1) : ℝ × ℝ) by
      ext <;> simp [div_eq_mul_inv,mul_comm],map_smul,vel,inv_smul_smul₀ pa.ne']
  have diff (v) : ⟪surfaceGrad K F z - B z, fderiv ℝ K z v⟫ = 0 := by
    rw [inner_sub_left,(surfaceGrad_spec imm).2,pot,sub_self]
  have h := diff (components (induced K B) F z - (ω/a,1/a))
  rw [map_sub,induced_gradient,back,inner_self_eq_zero,sub_eq_zero] at h
  exact ⟨h,imm ((induced_gradient K B F z).trans (h.trans back.symm))⟩

end PlasmaLean.Circular.CoilControl.Newton
