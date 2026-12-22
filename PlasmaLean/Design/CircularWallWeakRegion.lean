/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHodgeShellEndpoints

/-! # Mapped energy step for an L² magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem weak_region {D : Set Space} (cp : IsCompact D) (Φ : Space ≃ₜ Space)
    (v : ShellL2 (Φ '' D)) (Y : Space → Space) (reg : ∀ x ∈ D, ContDiffAt ℝ 1 Φ x)
    (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0)
    (cy : ContinuousOn Y D) (cx : ContinuousOn Y (Φ '' D))
    (pair : (∫ y in Φ '' D, inner ℝ (v y) (Y y)) =
      ∫ y in D, ‖Y y‖^2) (γ p : ℝ) :
    ∃ u : RegionStep γ, u.Mapped D (Φ '' D) Y ∧ u.p = p ∧ u.B = (⇑v) ∘ Φ ∧
      u.X = Y ∘ Φ ∧ u.J = fun y => |(fderiv ℝ Φ y).det| := by
  have dt : ContinuousOn (fderiv ℝ Φ) D :=
    fun x hx => ((reg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let J := fun y => |(fderiv ℝ Φ y).det|
  have cj : ContinuousOn J D := (ContinuousLinearMap.continuous_det.comp_continuousOn dt).abs
  have der (x) (hx : x ∈ D) : HasFDerivWithinAt Φ (fderiv ℝ Φ x) D x :=
    ((reg x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hv : MemLp (⇑v) 2 (volume.restrict (Φ '' D)) := Lp.memLp v
  have hy := shell_mem (cp.image Φ.continuous) cx
  have iv : IntegrableOn (fun y => ‖v y‖^2) (Φ '' D) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have ip : IntegrableOn (fun y => inner ℝ (v y) (Y y)) (Φ '' D) :=
    (L2.integrable_inner (𝕜 := ℝ) v (hy.toLp Y)).congr
      (hy.coeFn_toLp.mono fun x e => by dsimp only; rw [e])
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume cp.measurableSet der
    Φ.injective.injOn] at iv ip
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume cp.measurableSet der
    Φ.injective.injOn] at pair
  have xc := cx.comp Φ.continuous.continuousOn (mapsTo_image Φ D)
  have power : ContinuousOn (fun y => (J y)^(1-γ)) D :=
    cj.rpow_const (fun y hy => Or.inl (abs_ne_zero.mpr (nz y hy)))
  let u : RegionStep γ := {
    ν := volume.restrict D
    p := p
    B := (⇑v) ∘ Φ
    X := Y ∘ Φ
    Y := Y
    J := J
    ib := iv
    ix := (cj.mul (xc.norm.pow 2)).integrableOn_compact cp
    meas := ip.aestronglyMeasurable
    pair := pair
    internal := ((continuousOn_const.mul (power.sub continuousOn_const)).div_const
      (γ-1)).integrableOn_compact cp
    volumeChange := (continuousOn_const.mul (cj.sub continuousOn_const)).integrableOn_compact cp }
  exact ⟨u,⟨rfl,cp.measurableSet,cp.measure_lt_top,(cy.norm.pow 2).integrableOn_compact cp,
    Φ,rfl,fun y hy => ⟨(reg y hy).differentiableAt one_ne_zero,rfl,rfl,rfl⟩⟩,rfl,rfl,rfl,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist
