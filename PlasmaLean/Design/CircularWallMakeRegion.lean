/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTwoCutPair
public import PlasmaLean.Design.CircularWallRegionMap

/-! # Construction of the energy step on a compact mapped region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem make_region {D : Set Space} (cp : IsCompact D) (Φ : Space ≃ₜ Space)
    (B Y : Space → Space) (reg : ∀ x ∈ D, ContDiffAt ℝ 1 Φ x)
    (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) (cb : ContinuousOn B (Φ '' D))
    (cy : ContinuousOn Y D) (cx : ContinuousOn Y (Φ '' D))
    (pair : (∫ y in D, |(fderiv ℝ Φ y).det| * inner ℝ (B (Φ y)) (Y (Φ y))) =
      ∫ y in D, ‖Y y‖^2) (γ p : ℝ) :
    ∃ u : RegionStep γ, u.Mapped D (Φ '' D) Y ∧ u.p = p ∧ u.B = B ∘ Φ ∧
      u.X = Y ∘ Φ ∧ u.J = fun y => |(fderiv ℝ Φ y).det| := by
  have dt : ContinuousOn (fderiv ℝ Φ) D :=
    fun x hx => ((reg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let J := fun y => |(fderiv ℝ Φ y).det|
  have cj : ContinuousOn J D := (ContinuousLinearMap.continuous_det.comp_continuousOn dt).abs
  have bc := cb.comp Φ.continuous.continuousOn (mapsTo_image Φ D)
  have xc := cx.comp Φ.continuous.continuousOn (mapsTo_image Φ D)
  have power : ContinuousOn (fun y => (J y)^(1-γ)) D :=
    cj.rpow_const (fun y hy => Or.inl (abs_ne_zero.mpr (nz y hy)))
  let u : RegionStep γ := {
    ν := volume.restrict D
    p := p
    B := B ∘ Φ
    X := Y ∘ Φ
    Y := Y
    J := J
    ib := (cj.mul (bc.norm.pow 2)).integrableOn_compact cp
    ix := (cj.mul (xc.norm.pow 2)).integrableOn_compact cp
    meas := (cj.mul (bc.inner xc)).aestronglyMeasurable cp.measurableSet
    pair := pair
    internal := ((continuousOn_const.mul (power.sub continuousOn_const)).div_const
      (γ-1)).integrableOn_compact cp
    volumeChange := (continuousOn_const.mul (cj.sub continuousOn_const)).integrableOn_compact cp }
  exact ⟨u,⟨rfl,cp.measurableSet,cp.measure_lt_top,(cy.norm.pow 2).integrableOn_compact cp,
    Φ,rfl,fun y hy => ⟨(reg y hy).differentiableAt one_ne_zero,rfl,rfl,rfl⟩⟩,rfl,rfl,rfl,rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist
