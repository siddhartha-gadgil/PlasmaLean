/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathShellEndpoints

/-! # The energy step for a measurable region in a compact collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem make_plasma_region {K D : Set Space} (cp : IsCompact K) (sub : D ⊆ K)
    (md : MeasurableSet D) (Φ : Space ≃ₜ Space)
    (B Y : Space → Space) (reg : ∀ x ∈ K, ContDiffAt ℝ 1 Φ x)
    (nz : ∀ x ∈ K, (fderiv ℝ Φ x).det ≠ 0) (cb : ContinuousOn B (Φ '' K))
    (cy : ContinuousOn Y K) (cx : ContinuousOn Y (Φ '' K))
    (pair : (∫ y in D, |(fderiv ℝ Φ y).det| * inner ℝ (B (Φ y)) (Y (Φ y))) =
      ∫ y in D, ‖Y y‖^2) (γ p : ℝ) :
    ∃ u : RegionStep γ, u.Mapped D (Φ '' D) Y ∧ u.p = p ∧ u.B = B ∘ Φ ∧
      u.X = Y ∘ Φ ∧ u.J = fun y => |(fderiv ℝ Φ y).det| := by
  have dt : ContinuousOn (fderiv ℝ Φ) K :=
    fun x hx => ((reg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let J := fun y => |(fderiv ℝ Φ y).det|
  have cj : ContinuousOn J K := (ContinuousLinearMap.continuous_det.comp_continuousOn dt).abs
  have bc := cb.comp Φ.continuous.continuousOn (mapsTo_image Φ K)
  have xc := cx.comp Φ.continuous.continuousOn (mapsTo_image Φ K)
  have power : ContinuousOn (fun y => (J y)^(1-γ)) K :=
    cj.rpow_const (fun y hy => Or.inl (abs_ne_zero.mpr (nz y hy)))
  have int {f : Space → ℝ} (cf : ContinuousOn f K) : IntegrableOn f D :=
    (cf.integrableOn_compact cp).mono_set sub
  let u : RegionStep γ := {
    ν := volume.restrict D
    p := p
    B := B ∘ Φ
    X := Y ∘ Φ
    Y := Y
    J := J
    ib := int (cj.mul (bc.norm.pow 2))
    ix := int (cj.mul (xc.norm.pow 2))
    meas := ((cj.mul (bc.inner xc)).mono sub).aestronglyMeasurable md
    pair := pair
    internal := int ((continuousOn_const.mul (power.sub continuousOn_const)).div_const
      (γ-1))
    volumeChange := int (continuousOn_const.mul (cj.sub continuousOn_const)) }
  exact ⟨u,⟨rfl,md,(measure_mono sub).trans_lt cp.measure_lt_top,int (cy.norm.pow 2),
    Φ,rfl,fun y hy => ⟨(reg y (sub hy)).differentiableAt one_ne_zero,rfl,rfl,rfl⟩⟩,rfl,rfl,rfl,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist
