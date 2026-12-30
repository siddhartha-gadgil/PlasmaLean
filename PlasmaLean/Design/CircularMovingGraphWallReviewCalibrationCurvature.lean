/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationEquilibrium

/-! # Cubic shape error for continuous normal graphs in the physical three-cell device -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


open Geometry

/-- Sum over the three open regions, for a candidate pair of nested solids. -/
def Fields.volume (a : Fields v H W) (μ p q : ℝ) (P Q : Set Space) :=
  volumeTerms P Q W (pressure a.first (μ*p)) (pressure a.middle (μ*q)) (pressure a.last 0)

include u

theorem Fields.reduce_graph (a : Fields v H W) (d : Custom.Bands Ψ i o W)
    {f g : Label} (c : Small d.first f) (e : Small d.second g) :
    a.volume μ p q (core v.R v.z) (core v.S v.w) -
      a.volume μ p q (body (core v.R v.z) d.first f) (body (core v.S v.w) d.second g) =
    Geometry.shift (core v.R v.z) d.first f
      (pressure a.middle (μ*q) - pressure a.first (μ*p)) +
    Geometry.shift (core v.S v.w) d.second g
      (pressure a.last 0 - pressure a.middle (μ*q)) := by
  have h := inner_solid u
  have j := outer_solid u
  obtain ⟨l,k⟩ := nested h j v.nested u.gap d f g
  have t := (regular_pressure a.inner.smooth (μ*p)).continuous
  have m := (regular_pressure a.shell.smooth (μ*q)).continuous
  have r := (regular_pressure a.outer.smooth 0).continuous
  unfold Fields.volume Geometry.shift
  rw [volumeTerms_eq h.op j.op (subset_closure.trans v.nested) (subset_closure.trans u.gap)
    (solid_ae h) (solid_ae j) u.wall.cp t m r,
    volumeTerms_eq (body_open h c) (body_open j e) l k (body_ae h c) (body_ae j e)
      u.wall.cp t m r]
  ring

/-- Both estimates use the physical curvature coefficients; the cubic error
is relative to the reference-label quadratic form D. Any common upper
bound t on the heights may be used, in particular their supremum norm. -/
theorem Fields.curvexp (a : Fields v H W) (d : Custom.Bands Ψ i o W) :
    ∃ η ∈ Ioo (0:ℝ) (min d.first.width d.second.width), ∃ C₁ > (0:ℝ),
      ∀ {f g : Label} {t : ℝ}, Continuous f → i.Descends f →
      Continuous g → o.Descends g → (∀ p, |f p| ≤ t) → (∀ p, |g p| ≤ t) → t ≤ η →
      |a.volume μ p q (core v.R v.z) (core v.S v.w) -
        a.volume μ p q (body (core v.R v.z) d.first f) (body (core v.S v.w) d.second g) -
        (curvature Ψ i f v.F v.G + curvature Ψ o g v.G (H+v.correction.Y))| ≤
      C₁*t*(weightedRow i f f + weightedRow o g g) := by
  have j := a.jumps u
  obtain ⟨r,pr,c,pc,x⟩ := cubic_estimate (inner_solid u) v.dom.ci d.first
    ((regular_pressure a.shell.smooth (μ*q)).sub (regular_pressure a.inner.smooth (μ*p))) j.1
  obtain ⟨s,ps,e,pe,y⟩ := cubic_estimate (outer_solid u) v.dom.co d.second
    ((regular_pressure a.outer.smooth 0).sub (regular_pressure a.shell.smooth (μ*q))) j.2
  refine ⟨min r s,⟨lt_min pr.1 ps.1,lt_min ((min_le_left _ _).trans_lt pr.2)
    ((min_le_right _ _).trans_lt ps.2)⟩,c+e,add_pos pc pe,?_⟩
  intro f g t cf df cg dg hf hg ht
  have pt := (abs_nonneg _).trans (hf 0)
  obtain ⟨k,l⟩ := le_min_iff.mp ht
  have m := x cf df hf k
  have n := y cg dg hg l
  obtain ⟨w,z⟩ := a.coefficients u f g
  rw [a.reduce_graph u d ⟨cf,df,fun p => ((hf p).trans k).trans_lt pr.2⟩
      ⟨cg,dg,fun p => ((hg p).trans l).trans_lt ps.2⟩,← w,← z,add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add m n)).trans (by
    linarith only [mul_nonneg (mul_nonneg pc.le pt) (row_nonneg o g),
      mul_nonneg (mul_nonneg pe.le pt) (row_nonneg i f)])

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
