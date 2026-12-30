/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationTaylor
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewNormal

/-! # Outward coordinates on a corrected normal collar -/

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

/-- The curvature form in the wall estimate takes the inward normal.
For the finite volume change, positive distance points outwards. -/
def outward (Ψ : Space ≃ₜ Space) (i : CurvedFace) (p : Plane) :=
  -movedNormal Ψ i p

def line (Ψ : Space ≃ₜ Space) (i : CurvedFace) (z : BoxPoint) :=
  movedPoint Ψ i z.2 + z.1 • outward Ψ i z.2

theorem line_tube (Ψ : Space ≃ₜ Space) (i : CurvedFace) (r : ℝ) (p : Plane) :
    line Ψ i (r,p) = Audit.tube Ψ i (-r,p) := by
  simp [line,outward,Audit.tube]

theorem zero (Ψ : Space ≃ₜ Space) (i : CurvedFace) (p : Plane) :
    line Ψ i (0,p) = movedPoint Ψ i p := by simp [line]

theorem line_smooth (h : RegularMove Ψ) (i : CurvedFace) :
    ContDiff ℝ 2 (line Ψ i) :=
  (((h.smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ 15)).comp i.ak.contDiff).comp contDiff_snd).add
    (contDiff_fst.smul (((h.normal_smooth i).of_le (by norm_num)).neg.comp contDiff_snd))

theorem descends (Ψ : Space ≃ₜ Space) (r : ℝ) (a : i.map p = i.map q) :
    line Ψ i (r,p) = line Ψ i (r,q) := by
  simp only [line,outward,movedPoint,a,movedNormal_descends Ψ i p q a]

theorem unique (b : Audit.Custom.Normal Ψ i) (a : |r| ≤ b.width) (c : |s| ≤ b.width)
    (e : line Ψ i (r,p) = line Ψ i (s,q)) : r = s ∧ i.map p = i.map q := by
  rw [line_tube,line_tube] at e
  obtain ⟨d,j⟩ := b.unique _ _ (abs_neg r ▸ a) (abs_neg s ▸ c) _ _ e
  exact ⟨neg_injective d,j⟩

theorem line_mem (b : Audit.Custom.Normal Ψ i) (a : |r| ≤ b.width) (p : Plane) :
    line Ψ i (r,p) ∈ b.band := by
  obtain ⟨q,hq,h⟩ := i.tube_cell 0 p
  have e : i.map q = i.map p := by simpa [CurvedFace.tube,CurvedFace.ray] using h
  exact ⟨(-r,q),⟨abs_le.mp ((abs_neg r).le.trans a),hq⟩,
    (line_tube Ψ i r q).symm.trans (descends Ψ r e)⟩

theorem sheet_mem (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    movedPoint Ψ i p ∈ b.band := by
  simpa only [zero] using line_mem b ((abs_zero (α:=ℝ)).le.trans b.pos.le) p

theorem form (hx : x ∈ b.band) : ∃ r, |r| ≤ b.width ∧ ∃ p, line Ψ i (r,p) = x := by
  obtain ⟨⟨r,p⟩,⟨t,_⟩,rfl⟩ := hx
  exact ⟨-r,(abs_neg r).le.trans (abs_le.mpr t),p,by rw [line_tube,neg_neg]⟩

theorem compact (b : Audit.Custom.Normal Ψ i) (h : RegularMove Ψ) : IsCompact b.band :=
  (compact_cellBand _).image (tube_smooth h i).continuous

def strip (b : Audit.Custom.Normal Ψ i) : Set Space :=
  {y | ∃ r, |r| < b.width ∧ ∃ p, line Ψ i (r,p) = y}

theorem strip_mem (b : Audit.Custom.Normal Ψ i) (p : Plane) :
    movedPoint Ψ i p ∈ strip b := ⟨0,by simpa using b.pos,p,zero Ψ i p⟩

theorem subset_band (b : Audit.Custom.Normal Ψ i) : strip b ⊆ b.band := by
  rintro _ ⟨r,hr,p,rfl⟩
  exact line_mem b hr.le p

theorem inverse (hx : x ∈ strip b) :
    ∃ Q : Space → BoxPoint, ContDiffAt ℝ 2 Q x ∧
      ∀ᶠ y in 𝓝 x, |(Q y).1| < b.width ∧ line Ψ i (Q y) = y := by
  obtain ⟨r,hr,p,rfl⟩ := hx
  rw [line_tube]
  obtain ⟨T,c,e⟩ := b.localInverse (-r) ((abs_neg r).trans_lt hr) p
  refine ⟨fun y => (-(T y).1,(T y).2),c.fst.neg.prodMk c.snd,?_⟩
  filter_upwards [e] with y h
  exact ⟨(abs_neg _).trans_lt h.1,by rw [line_tube,neg_neg]; exact h.2⟩

theorem strip_open (b : Audit.Custom.Normal Ψ i) : IsOpen (strip b) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨T,_,e⟩ := inverse hx
  filter_upwards [e] with y h
  exact ⟨_,h.1,_,h.2⟩

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
