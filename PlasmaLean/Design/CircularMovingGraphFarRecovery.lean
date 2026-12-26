/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFarField
public import PlasmaLean.Design.CircularMovingGraphWeakHarmonic
public import PlasmaLean.Design.CircularMovingGraphClassical

/-! # Classical vacuum correction away from the displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open Metric

theorem far_recovery {C : Set Space} (co : IsCompact C) (sub : Cᶜ ⊆ U) (inc : L ⊆ C)
    (cp : IsCompact L) (fix : ∀ t y, y ∉ L → D t y = 0)
    {t : X} {v : gradientSpace U} (sol : WeakCorrection D U B t v)
    {δ : ℝ} (p : 0 < δ) :
    ∃ W : Space → Space, ContDiff ℝ 1 W ∧
      (W =ᵐ[volume.restrict (cthickening δ C)ᶜ] v.val) ∧
      ∀ x ∉ cthickening δ C, fieldDiv W x = 0 := by
  obtain ⟨w,eq,div⟩ := far_field D sub (compl_subset_compl.mpr inc) cp fix sol
  obtain ⟨W,c,a⟩ := interior_recovery co.measurableSet.compl w div p
  have out : (cthickening δ C)ᶜ ⊆ Cᶜ := compl_subset_compl.mpr (self_subset_cthickening C)
  have b : W =ᵐ[volume.restrict (cthickening δ C)ᶜ] v.val := by
    filter_upwards [ae_restrict_of_ae a,ae_restrict_of_ae_restrict_of_subset out eq,
      ae_restrict_mem isClosed_cthickening.measurableSet.compl] with x hx he m
    refine (hx ?_).trans he
    intro y hy my
    exact m (closedBall_subset_cthickening my δ (mem_closedBall_comm.mp hy))
  obtain ⟨u,e,d⟩ := far_field D (out.trans sub) (out.trans (compl_subset_compl.mpr inc))
    cp fix sol
  have r := rep_div d c (e.trans b.symm)
  rw [isClosed_cthickening.isOpen_compl.interior_eq] at r
  exact ⟨W,c,b,fun _ m => r (subset_closure m)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
