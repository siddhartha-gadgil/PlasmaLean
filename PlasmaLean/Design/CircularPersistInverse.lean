/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistSection
public import PlasmaLean.Design.CircularCauchyInverse

/-! # Analytic local inverse in the return chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real

theorem inverse_chart {C : Plane → Plane} {x : Plane} (a : AnalyticAt ℝ C x)
    (h : (fderiv ℝ C x).det ≠ 0) :
    ∃ D : Plane → Plane, AnalyticAt ℝ D (C x) ∧ (∀ᶠ y in 𝓝 x, D (C y) = y) ∧
      ∀ᶠ z in 𝓝 (C x), C (D z) = z := by
  have u : IsUnit (fderiv ℝ C x).toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have inj : Function.Injective (fderiv ℝ C x) := by
    intro y z e
    have r := congrArg (fun L : Plane →ₗ[ℝ] Plane => L y) u.unit.inv_mul
    have s := congrArg (fun L : Plane →ₗ[ℝ] Plane => L z) u.unit.inv_mul
    change (↑(u.unit⁻¹) : Plane →ₗ[ℝ] Plane) (fderiv ℝ C x y) = y at r
    change (↑(u.unit⁻¹) : Plane →ₗ[ℝ] Plane) (fderiv ℝ C x z) = z at s
    rw [e] at r
    exact r.symm.trans s
  obtain ⟨D,ad,_,r,l⟩ := Cauchy.plane_inverse a inj
  exact ⟨D,ad,l,r⟩

end PlasmaLean.Circular.Construction.Flow.Persist
