/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallEndpoints

/-! # Directional tests for the weak derivative of a surface density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def direction (U : Plane → Plane) (φ : Label) : Label :=
  fun z => fderiv ℝ φ z (U z)

theorem WallFrame.tests {K X Y : Map3} (h : WallFrame K X Y) (w : Plane) :
    ∃ (U V : Plane → Plane) (a b : Label),
      AnalyticOnNhd ℝ U univ ∧ AnalyticOnNhd ℝ V univ ∧
      (∀ z, fderiv ℝ K z (U z) = X z) ∧ (∀ z, fderiv ℝ K z (V z) = Y z) ∧
      AnalyticOnNhd ℝ a univ ∧ AnalyticOnNhd ℝ b univ ∧
      (∀ d, (∀ z, K (z+d) = K z) → (∀ z, X (z+d) = X z) → (∀ z, Y (z+d) = Y z) →
        ∀ z, a (z+d) = a z ∧ b (z+d) = b z) ∧
      ∀ (T : Label →ₗ[ℝ] ℝ) (φ : Label), Differentiable ℝ φ →
        T (direction (fun _ => w) φ) =
        T (direction U (a*φ)) + T (direction V (b*φ)) -
        T ((direction U a + direction V b)*φ) := by
  obtain ⟨U,V,au,av,du,dv,det,per,_⟩ := h
  obtain ⟨a,b,aa,ab,rep,eq⟩ := frame_inverse au av det w
  refine ⟨U,V,a,b,au,av,du,dv,aa,ab,?_,?_⟩
  · intro d k x y z
    exact eq _ _ (per d k x y z).1 (per d k x y z).2
  intro T φ d
  rw [← map_add,← map_sub]
  apply congrArg T
  funext z
  have da := (aa z trivial).differentiableAt
  have db := (ab z trivial).differentiableAt
  simp only [direction,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,fderiv_mul da (d z),
    fderiv_mul db (d z)]
  rw [← rep z,map_add,map_smul,map_smul]
  simp [smul_eq_mul]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
