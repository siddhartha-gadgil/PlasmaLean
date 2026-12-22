/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumCuts

/-! # Removing the boundary of the cut angular cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

def openCell (h : ℝ) : Set BoxPoint :=
  Ioo 0 h ×ˢ Ioo (0:ℝ) (2*π) ×ˢ Ioo (0:ℝ) (2*π)

theorem cutBox_ae_openCell (h : ℝ) : cutBox h =ᵐ[volume] openCell h := by
  have e (b : ℝ) : Icc 0 b =ᵐ[volume] Ioo 0 b :=
    (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc).symm
  exact Measure.set_prod_ae_eq (e h) (Measure.set_prod_ae_eq (e _) (e _))

theorem chartPair_open (h : ℝ) (Y : Space → Space) (P : BoxPoint → Space)
    (W : BoxPoint → BoxPoint) :
    chartPair h Y P W = ∫ x in openCell h, inner ℝ (Y (P x)) (fderiv ℝ P x (W x)) :=
  setIntegral_congr_set (cutBox_ae_openCell h)

end Persist

end PlasmaLean.Circular.Construction.Flow
