/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidConstruction

/-! # The bounded integration operator on paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Picard
open Set

abbrev I := Icc (0:ℝ) 1

theorem integration (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ J : C(I,E) →L[ℝ] C(I,E), ∀ f, J f ⟨0,by simp [I]⟩ = 0 ∧
      ∃ g : ℝ → E, (∀ u : I, g u = J f u) ∧ ∀ u : I, HasDerivAt g (f u) u := by
  let F := fun (f : C(I,E)) (x : ℝ) => f (projIcc 0 1 zero_le_one x)
  have c (f : C(I,E)) : Continuous (F f) := f.continuous.comp continuous_projIcc
  let G := fun (f : C(I,E)) (t : ℝ) => ∫ x in (0:ℝ)..t, F f x
  have d (f : C(I,E)) (t : ℝ) : HasDerivAt (G f) (F f t) t :=
    intervalIntegral.integral_hasDerivAt_right ((c f).intervalIntegrable 0 t)
      ((c f).stronglyMeasurableAtFilter _ _) (c f).continuousAt
  have cg (f : C(I,E)) : Continuous (G f) :=
    continuous_iff_continuousAt.mpr fun t => (d f t).continuousAt
  let J : C(I,E) →ₗ[ℝ] C(I,E) := {
    toFun := fun f => ⟨fun u => G f u,(cg f).comp continuous_subtype_val⟩
    map_add' := by
      intro f g
      apply ContinuousMap.ext
      intro t
      exact intervalIntegral.integral_add ((c f).intervalIntegrable 0 t)
        ((c g).intervalIntegrable 0 t)
    map_smul' := by
      intro r f
      apply ContinuousMap.ext
      intro t
      exact intervalIntegral.integral_smul r (F f) }
  have bound (f : C(I,E)) : ‖J f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply ((J f).norm_le (norm_nonneg f)).mpr
    intro t
    have bd : ‖G f t‖ ≤ ‖f‖ * |(t:ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => f.norm_coe_le_norm _)
    rw [sub_zero,abs_of_nonneg t.property.1] at bd
    exact bd.trans (mul_le_of_le_one_right (norm_nonneg f) t.property.2)
  refine ⟨J.mkContinuous 1 bound,fun f => ⟨?_,G f,fun _ => rfl,?_⟩⟩
  · exact intervalIntegral.integral_same
  · intro u
    simpa only [F,projIcc_of_mem zero_le_one u.property] using d f u

end PlasmaLean.Circular.Construction.Flow.Picard
