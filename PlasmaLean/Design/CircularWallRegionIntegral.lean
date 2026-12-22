/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOrientedEndpoints

/-! # Integral changes on regions and nested shells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist



open MeasureTheory Filter

theorem integral_gain_loss {D E A B : Set Space} (md : MeasurableSet D) (me : MeasurableSet E)
    (gain : E \ D =ᵐ[volume] A) (loss : D \ E =ᵐ[volume] B)
    {P : Space → ℝ} (idp : IntegrableOn P D) (iep : IntegrableOn P E) :
    (∫ y in E, P y) - (∫ y in D, P y) = (∫ y in A, P y) - (∫ y in B, P y) := by
  rw [← setIntegral_congr_set gain,← setIntegral_congr_set loss,
    show E \ D = E \ (D ∩ E) from by grind,show D \ E = D \ (D ∩ E) from by grind,
    setIntegral_sdiff (md.inter me) iep inter_subset_right,
    setIntegral_sdiff (md.inter me) idp inter_subset_left]
  ring

/-- Remove the common interior before subtracting either pair of region integrals. -/
theorem shell_gain_loss {D₁ D₂ E₁ E₂ A₁ A₂ B₁ B₂ : Set Space}
    (md₁ : MeasurableSet D₁) (md₂ : MeasurableSet D₂)
    (me₁ : MeasurableSet E₁) (me₂ : MeasurableSet E₂)
    (nd : D₁ ⊆ D₂) (ne : E₁ ⊆ E₂)
    (gain₁ : E₁ \ D₁ =ᵐ[volume] A₁) (loss₁ : D₁ \ E₁ =ᵐ[volume] B₁)
    (gain₂ : E₂ \ D₂ =ᵐ[volume] A₂) (loss₂ : D₂ \ E₂ =ᵐ[volume] B₂)
    {P : Space → ℝ} (idp : IntegrableOn P (D₂ \ D₁)) (iep : IntegrableOn P (E₂ \ E₁))
    (ia : IntegrableOn P A₁) (ib : IntegrableOn P B₁) :
    (∫ y in E₂ \ E₁, P y) - (∫ y in D₂ \ D₁, P y) =
      ((∫ y in A₂, P y) - (∫ y in B₂, P y)) - ((∫ y in A₁, P y) - (∫ y in B₁, P y)) := by
  let C := D₁ ∩ E₁
  have mc : MeasurableSet C := md₁.inter me₁
  have id : IntegrableOn P (D₂ \ C) :=
    (idp.union (ib.congr_set_ae loss₁)).mono_set (by unfold C; grind)
  have ie : IntegrableOn P (E₂ \ C) :=
    (iep.union (ia.congr_set_ae gain₁)).mono_set (by unfold C; grind)
  have eq := integral_gain_loss (md₂.diff mc) (me₂.diff mc)
    (A := A₂) (B := B₂) (by rw [show (E₂ \ C) \ (D₂ \ C) = E₂ \ D₂ by unfold C; grind]; exact gain₂)
    (by rw [show (D₂ \ C) \ (E₂ \ C) = D₂ \ E₂ by unfold C; grind]; exact loss₂) id ie
  rw [← eq,← setIntegral_congr_set gain₁,← setIntegral_congr_set loss₁,
    show E₂ \ E₁ = (E₂ \ C) \ (E₁ \ D₁) by unfold C; grind,
    show D₂ \ D₁ = (D₂ \ C) \ (D₁ \ E₁) by unfold C; grind,
    setIntegral_sdiff (me₁.diff md₁) ie (by unfold C; grind),
    setIntegral_sdiff (md₁.diff me₁) id (by unfold C; grind)]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
