/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationRegion

/-! # Orientation of the determinant and the linear term of pressure in the collar -/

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

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem compactCell : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc

theorem ae_cell : ∀ᵐ p ∂cellMeasure, p ∈ angularCell := by
  rw [← angularOpen_volume]
  filter_upwards [ae_restrict_mem (show MeasurableSet angularOpen from
    measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩

theorem area_lower (i : CurvedFace) : ∃ d > (0:ℝ), ∀ p ∈ angularCell, d ≤ i.area p := by
  have z : angularCell.Nonempty := ⟨0,⟨le_rfl,two_pi_pos.le⟩,le_rfl,two_pi_pos.le⟩
  obtain ⟨x,_,u⟩ := compactCell.exists_isMinOn z (jac_cont i.toClockFace).continuousOn
  exact ⟨_,jac_positive i.toClockFace x,fun _ m => u m⟩

theorem near_zero {S : Set BoxPoint} (o : IsOpen S) (e : ∀ p ∈ angularCell, (0,p) ∈ S) :
    ∃ d > (0:ℝ), ∀ r : ℝ, |r| ≤ d → ∀ p ∈ angularCell, (r,p) ∈ S := by
  have a : ({0} : Set ℝ) ×ˢ angularCell ⊆ S := by
    rintro ⟨r,p⟩ ⟨h,u⟩
    change r = 0 at h
    subst r
    exact e p u
  obtain ⟨U,V,m,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton compactCell o a
  obtain ⟨d,pd,v⟩ := Metric.mem_nhds_iff.mp (m.mem_nhds (i (mem_singleton (0:ℝ))))
  refine ⟨d/2,half_pos pd,fun r h p y => k ⟨v ?_,j y⟩⟩
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
  exact h.trans_lt (half_lt_self pd)

theorem orientation (h : RegularMove Ψ) (i : CurvedFace) :
    ∃ d > (0:ℝ), ∀ r : ℝ, |r| ≤ d → ∀ p ∈ angularCell,
      0 < signed Ψ i (r,p) * signed Ψ i (0,p) := by
  have c := (signed_smooth h i).continuous
  apply near_zero (S := {z | 0 < signed Ψ i z * signed Ψ i (0,z.2)})
    (isOpen_lt continuous_const (c.mul (c.comp (continuous_const.prodMk continuous_snd))))
  intro p _
  have j : 0 < |signed Ψ i (0,p)| := by rw [face h,h.face_area]; exact h.area_pos i p
  exact mul_self_pos.mpr (abs_pos.mp j)

def factor (Ψ : Space ≃ₜ Space) (i : CurvedFace) (F : Space → ℝ) (p : Plane) :=
  faceJac (movedPoint Ψ i) p * fderiv ℝ F (movedPoint Ψ i p) (outward Ψ i p) / 2

theorem same_sign {a b u v : ℝ} (e : 0 < a*b) :
    abs (|a| * u - |b| * v) = |a*u-b*v| := by
  rcases mul_pos_iff.mp e with t|t
  · rw [abs_of_pos t.1,abs_of_pos t.2]
  rw [abs_of_neg t.1,abs_of_neg t.2,show -a*u - -b*v = -(a*u-b*v) by ring,abs_neg]

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
