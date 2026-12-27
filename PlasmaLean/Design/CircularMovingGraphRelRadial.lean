/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialUnique
public import PlasmaLean.Design.CircularMovingGraphRelRadialSymmetry

/-! # Orthogonal invariance and radial profiles of both surviving species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

include d

/-- The rotated fields solve the original equations pointwise, with the same
measured marginals. This follows by rotating the partner variable in each rate. -/
theorem rotate_solution (e : Space ≃ₗᵢ[ℝ] Space) :
    Depletion (law ht) (law ht) q 10 (kernel c θ)
      (fun r x => u r (e x)) (fun r y => v r (e y)) := by
  have h := law_rotate e ht
  have i (f : Space → ℝ) := h.integral_comp e.toHomeomorph.measurableEmbedding f
  refine ⟨d.scale,d.duration,d.kernel,d.range,d.average,d.second,
    fun r hr => ⟨(d.du r hr).1.comp h.measurable,fun x => (d.du r hr).2 (e x)⟩,
    fun r hr => ⟨(d.dv r hr).1.comp h.measurable,fun y => (d.dv r hr).2 (e y)⟩,
    fun x => d.init₁ (e x),fun y => d.init₂ (e y),?_,?_⟩
  · intro r hr x
    have a (y) : kernel c θ (e x,e y) = kernel c θ (x,y) := kernel_rotate e c θ (x,y)
    have j := i (fun y => kernel c θ (e x,y)*v r y)
    simp only [a] at j
    rw [j]
    exact d.loss₁ r hr (e x)
  · intro r hr y
    have a (x) : kernel c θ (e x,e y) = kernel c θ (x,y) := kernel_rotate e c θ (x,y)
    have j := i (fun x => kernel c θ (x,e y)*u r x)
    simp only [a] at j
    rw [j]
    exact d.loss₂ r hr (e y)

/-- Pointwise orthogonal invariance of each species for every pulse time. -/
theorem survivor_rotate (h : t ∈ Icc (0:ℝ) 10) (e : Space ≃ₗᵢ[ℝ] Space) :
    (∀ x, u t (e x) = u t x) ∧ (∀ x, v t (e x) = v t x) := by
  obtain ⟨a,b⟩ := unique_survival (rotate_solution ht d e) d h
  exact ⟨congrFun a,congrFun b⟩

/-- A single reflection exchanges any two momenta with equal norm. -/
theorem survivor_spheres (h : t ∈ Icc (0:ℝ) 10) {x y : Space} (r : ‖x‖ = ‖y‖) :
    u t x = u t y ∧ v t x = v t y := by
  obtain ⟨a,b⟩ := survivor_rotate ht d h (ℝ ∙ (x-y))ᗮ.reflection
  exact ⟨(a x).symm.trans (congrArg _ (Submodule.reflection_sub r)),
    (b x).symm.trans (congrArg _ (Submodule.reflection_sub r))⟩

/-- Simultaneous radial profiles can be chosen measurably at each time
by restricting each survivor to the same ray. -/
theorem survivor_radial (h : t ∈ Icc (0:ℝ) 10) :
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧
      ∀ x, u t x = f ‖x‖ ∧ v t x = g ‖x‖ := by
  obtain ⟨v₀,hv⟩ := exists_ne (0:Space)
  let e := ‖v₀‖⁻¹ • v₀
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have m : Measurable (fun r : ℝ => r • e) := by fun_prop
  refine ⟨fun r => u t (r • e),fun r => v t (r • e),
    (d.du t h).1.comp m,(d.dv t h).1.comp m,fun x => ?_⟩
  exact survivor_spheres ht d h (x := x) (y := ‖x‖ • e)
    (by rw [norm_smul,he,mul_one,norm_norm])

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
