/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticRegular

/-! # Smooth choice of a transverse column meeting both pressure equations -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {A : Plane → Matrix} {B n T : Plane → Space} {r s : Plane → ℝ} {β γ : ℝ}


theorem smooth_linear (a : ContDiff ℝ 3 A) (b : ContDiff ℝ 3 B) (β γ : ℝ) :
    ContDiff ℝ 3 (fun z => linear β γ (B z) (A z)) := by
  unfold linear tr
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (b.inner ℝ (a.clm_apply b)).sub (((b.inner ℝ b).add contDiff_const).mul
    ((TauCeti.traceCLM ℝ Space).contDiff.comp a))

theorem smooth_curvature (a : ContDiff ℝ 3 A) (b : ContDiff ℝ 3 B) (β γ : ℝ) :
    ContDiff ℝ 3 (fun z => curvature β γ (B z) (A z)) := by
  have f : ContDiff ℝ 3 (fun z => tr (A z)) := (TauCeti.traceCLM ℝ Space).contDiff.comp a
  have g : ContDiff ℝ 3 (fun z => squareTrace (A z)) :=
    (TauCeti.traceCLM ℝ Space).contDiff.comp (a.clm_comp a)
  have i : ContDiff ℝ 3 (fun z => A z (B z)) := a.clm_apply b
  unfold curvature
  simp_rw [← real_inner_self_eq_norm_sq]
  exact (((i.inner ℝ i).sub ((contDiff_const.mul f).mul (b.inner ℝ i))).add
    ((b.inner ℝ b).mul ((contDiff_const.mul (f.pow 2)).add g))).add
      (contDiff_const.mul ((contDiff_const.mul (f.pow 2)).add g))

private theorem smooth_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Space →L[ℝ] Space →L[ℝ] E)
    (c : ContDiff ℝ 3 n) (d : ContDiff ℝ 3 T) :
    ContDiff ℝ 3 (fun z => R (T z) (n z)) := by
  have l : ContDiff ℝ 3 R := R.contDiff
  exact (l.comp d).clm_apply c

theorem smooth_adjust (a : ContDiff ℝ 3 A) (c : ContDiff ℝ 3 n)
    (d : ContDiff ℝ 3 T) :
    ContDiff ℝ 3 (fun z => adjust (A z) (n z) (T z)) := by
  exact a.add (smooth_bilinear (E:=Matrix) (InnerProductSpace.rankOne ℝ) c d)

theorem smooth_column (a : ContDiff ℝ 3 A) (b : ContDiff ℝ 3 B) (c : ContDiff ℝ 3 n)
    (d : ContDiff ℝ 3 T) (l : ContDiff ℝ 3 r) (h : ContDiff ℝ 3 s)
    (u : ∀ z, ‖B z‖^2+β*γ ≠ 0) (w : ∀ z, ⟪A z (T z),n z⟫ ≠ 0) :
    ContDiff ℝ 3 (fun z => column β γ (B z) (A z) (n z) (T z) (r z) (s z)) := by
  have i : ContDiff ℝ 3 (fun z => ‖B z‖^2+β*γ) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (b.inner ℝ b).add contDiff_const
  have v : ContDiff ℝ 3 (fun z => normalColumn β γ (B z) (A z) (n z) (r z)) :=
    (((smooth_linear a b β γ).sub l).div i u).smul c
  have j := smooth_adjust a c v
  exact v.add (((h.sub (smooth_curvature j b β γ)).div
    ((contDiff_const.mul i).mul ((a.clm_apply d).inner ℝ c))
    (fun z => mul_ne_zero (mul_ne_zero (by norm_num) (u z)) (w z))).smul d)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
