/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrientedEndpoints

/-! # Physical total pressure for a mapped region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist



open MeasureTheory Filter

namespace RegionStep
variable {γ : ℝ}

structure Mapped (u : RegionStep γ) (D E : Set Space) (Y : Space → Space) : Prop where
  measure : u.ν = volume.restrict D
  measurable : MeasurableSet D
  finite : volume D < ⊤
  iy : IntegrableOn (fun y => ‖Y y‖^2) D
  map : ∃ Φ : Space ≃ₜ Space, E = Φ '' D ∧ ∀ y ∈ D, DifferentiableAt ℝ Φ y ∧
    u.J y = |(fderiv ℝ Φ y).det| ∧ u.Y y = Y y ∧ u.X y = Y (Φ y)

namespace Mapped
variable {u : RegionStep γ} {D E : Set Space} {L : ℝ} {X : Space → Space}

private theorem mapped_integrals (h : u.Mapped D E (L • X)) (μ : ℝ) :
    (IntegrableOn (totalPressure L μ u.p X) D ∧ IntegrableOn (totalPressure L μ u.p X) E) ∧
    u.pressureChange μ = 2*((∫ y in E, totalPressure L μ u.p X y) -
      ∫ y in D, totalPressure L μ u.p X y) := by
  obtain ⟨Φ,rfl,m⟩ := h.map
  have der (y) (hy : y ∈ D) : HasFDerivWithinAt Φ (fderiv ℝ Φ y) D y :=
    (m y hy).1.hasFDerivAt.hasFDerivWithinAt
  have ie : Integrable (fun y => u.J y * ‖u.X y‖^2) (volume.restrict D) :=
    h.measure ▸ u.ix
  have ic : Integrable (fun y => u.p*(u.J y-1)) (volume.restrict D) :=
    h.measure ▸ u.volumeChange
  have ik : Integrable (fun _ : Space => μ*u.p) (volume.restrict D) :=
    integrableOn_const h.finite.ne
  have id : Integrable (fun y => ‖u.Y y‖^2) (volume.restrict D) := by
    apply h.iy.congr
    filter_upwards [ae_restrict_mem h.measurable] with y hy
    simp only [(m y hy).2.2.1]
  have e₁ : totalPressure L μ u.p X =ᵐ[volume.restrict D]
      fun y => μ*u.p + ‖u.Y y‖^2/2 := by
    filter_upwards [ae_restrict_mem h.measurable] with y hy
    simp only [totalPressure,(m y hy).2.2.1,Pi.smul_apply]
  have e₂ : (fun y => |(fderiv ℝ Φ y).det| • totalPressure L μ u.p X (Φ y))
      =ᵐ[volume.restrict D] fun y => μ*u.p + u.J y * ‖u.X y‖^2/2 + μ*(u.p*(u.J y-1)) := by
    filter_upwards [ae_restrict_mem h.measurable] with y hy
    simp only [totalPressure,(m y hy).2.1,(m y hy).2.2.2,Pi.smul_apply,smul_eq_mul]
    ring
  have ikx : Integrable (fun y => μ*u.p + u.J y * ‖u.X y‖^2/2) (volume.restrict D) :=
    ik.add (ie.div_const 2)
  constructor
  · refine ⟨(ik.add (id.div_const 2)).congr e₁.symm,?_⟩
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume h.measurable der
      Φ.injective.injOn]
    exact ((ik.add (ie.div_const 2)).add (ic.const_mul μ)).congr e₂.symm
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume h.measurable der
      Φ.injective.injOn,integral_congr_ae e₂,integral_congr_ae e₁,
      integral_add ikx (ic.const_mul μ),
      integral_add ik (ie.div_const 2),integral_add ik (id.div_const 2),
      integral_div,integral_div,integral_const_mul μ (fun y => u.p*(u.J y-1)),pressureChange,h.measure]
    ring

theorem integrable (h : u.Mapped D E (L • X)) (μ : ℝ) :
    IntegrableOn (totalPressure L μ u.p X) D ∧ IntegrableOn (totalPressure L μ u.p X) E :=
  (h.mapped_integrals μ).1

theorem pressure (h : u.Mapped D E (L • X)) (μ : ℝ) :
    u.pressureChange μ = 2*((∫ y in E, totalPressure L μ u.p X y) -
      ∫ y in D, totalPressure L μ u.p X y) :=
  (h.mapped_integrals μ).2

end Mapped
end RegionStep
end Persist

end PlasmaLean.Circular.Construction.Flow
