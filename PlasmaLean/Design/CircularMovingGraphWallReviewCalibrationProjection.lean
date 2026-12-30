/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationFoot

/-! # Retraction onto the pressure sheet with exact normal projection derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

def foot (b : Audit.Custom.Normal Ψ i) (x : Space) : Space :=
  movedPoint Ψ i (coord b x).2

def normalAt (b : Audit.Custom.Normal Ψ i) (x : Space) : Space :=
  outward Ψ i (coord b x).2

theorem param (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    ∃ T : Space → BoxPoint, ContDiffAt ℝ 14 T (movedPoint Ψ i p) ∧
      ∀ᶠ y in 𝓝 (movedPoint Ψ i p), distOut b y = -(T y).1 ∧
        i.map (coord b y).2 = i.map (T y).2 := by
  obtain ⟨T,t,e,z⟩ := (chart_inverse h i p).2
  have c : ∀ᶠ y in 𝓝 (movedPoint Ψ i p), |-(T y).1| < b.width :=
    (t.continuousAt.fst.neg.abs.eventually (gt_mem_nhds (by simpa [e] using b.pos)))
  refine ⟨T,t,?_⟩
  filter_upwards [z,c] with y hy cy
  have a := coord_unique b cy.le (T y).2
  rwa [line_tube,neg_neg,Prod.mk.eta,hy] at a

theorem dist_reg (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    ContDiffAt ℝ 14 (distOut b) (movedPoint Ψ i p) := by
  obtain ⟨T,t,c⟩ := param h b p
  exact t.fst.neg.congr_of_eventuallyEq (c.mono fun _ g => g.1)

theorem lift_reg (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane)
    (g : Plane → Space) (a : ContDiff ℝ 14 g)
    (e : ∀ p q, i.map p = i.map q → g p = g q) :
    ContDiffAt ℝ 14 (fun x => g (coord b x).2) (movedPoint Ψ i p) := by
  obtain ⟨T,t,c⟩ := param h b p
  apply (a.contDiffAt.comp _ t.snd).congr_of_eventuallyEq
  filter_upwards [c] with y hy using e _ _ hy.2

theorem foot_reg (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    ContDiffAt ℝ 14 (foot b) (movedPoint Ψ i p) :=
  lift_reg h b p (movedPoint Ψ i) ((h.smooth.of_le (by norm_num)).comp i.ak.contDiff)
    fun _ _ t => congrArg Ψ t

theorem normal_reg (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    ContDiffAt ℝ 14 (normalAt b) (movedPoint Ψ i p) :=
  lift_reg h b p (outward Ψ i) (normal_smooth h i).neg
    fun x y t => congrArg Neg.neg (movedNormal_descends Ψ i x y t)

theorem trace_reg (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane)
    (a : ContDiff ℝ 14 (B ∘ movedPoint Ψ i)) :
    ContDiffAt ℝ 14 (B ∘ foot b) (movedPoint Ψ i p) :=
  lift_reg h b p _ a fun _ _ t => congrArg B (congrArg Ψ t)

theorem normal_value (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    normalAt b (movedPoint Ψ i p) = outward Ψ i p := by
  have e := (coord_unique b ((abs_zero (α:=ℝ)).le.trans b.pos.le) p).2
  rw [Geometry.zero] at e
  exact congrArg Neg.neg (movedNormal_descends Ψ i _ _ e)

theorem retract (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    foot b (movedPoint Ψ i p) = movedPoint Ψ i p := by
  have e := (coord_unique b ((abs_zero (α:=ℝ)).le.trans b.pos.le) p).2
  rw [Geometry.zero] at e
  exact congrArg Ψ e

theorem projection (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (p : Plane)
    (v : Space) : fderiv ℝ (foot b) (movedPoint Ψ i p) v =
      v - ⟪v,outward Ψ i p⟫ • outward Ψ i p := by
  have e : foot b =ᶠ[𝓝 (movedPoint Ψ i p)] id - distOut b • normalAt b := by
    filter_upwards [(Geometry.strip_open b).mem_nhds (Geometry.strip_mem b p)] with y hy
    exact eq_sub_iff_add_eq.mpr (coord_line (subset_band b hy)).2
  have d := (dist_reg h b p).differentiableAt (by norm_num)
  have n := (normal_reg h b p).differentiableAt (by norm_num)
  rw [e.fderiv_eq,(hasFDerivAt_id _).sub (d.hasFDerivAt.smul n.hasFDerivAt) |>.fderiv]
  simp [Geometry.dist_zero,dist_deriv b h,normal_value]

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
