/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdvectionDensity

/-! # Exact pullback rate for a closed one-form against a material magnetic field -/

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


namespace MaterialPath

variable {L X : Space → Space} {P : ℝ × Space → Space}

/-- A one-form pulled back through the path and evaluated on the initial
vector field. -/
def work (P : ℝ × Space → Space) (L X : Space → Space) (p : ℝ × Space) :=
  ⟪L (P p), fderiv ℝ P p (0,X p.2)⟫

def potential (P : ℝ × Space → Space) (L : Space → Space) (p : ℝ × Space) :=
  ⟪L (P p), fderiv ℝ P p (1,0)⟫

theorem work_reg (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (work P L X) ∧ ContDiff ℝ 1 (potential P L) := by
  have r := a.comp (c.of_le (show 1 ≤ (2 : ℕ∞ω) by norm_num))
  have dc := c.fderiv_right (show 1+1 ≤ (2 : ℕ∞ω) by norm_num)
  exact ⟨r.inner ℝ (dc.clm_apply (contDiff_const.prodMk (b.comp contDiff_snd))),
    r.inner ℝ (dc.clm_apply contDiff_const)⟩

theorem rate (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X) (p : ℝ × Space)
    (z : fieldCurl L (P p) = 0) :
    fderiv ℝ (work P L X) p (1,0) =
    fderiv ℝ (potential P L) p (0,X p.2) := by
  have dp := c.differentiable (by norm_num) p
  have dl := a.differentiable one_ne_zero
  have dx := b.differentiable one_ne_zero
  have dd := (c.fderiv_right (show 1+1 ≤ (2 : ℕ∞ω) by norm_num)).differentiable one_ne_zero p
  have dr : DifferentiableAt ℝ (fun q : ℝ × Space => ((0:ℝ), X q.2)) p :=
    (differentiableAt_const _).prodMk ((dx _).comp p differentiableAt_snd)
  have dv : fderiv ℝ (fun q : ℝ × Space => ((0:ℝ), X q.2)) p (1,0) = 0 := by
    erw [((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) p).prodMk
      ((dx _).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ)))).fderiv]
    simp
  have dh := (dl _).comp p dp
  unfold work potential
  erw [fderiv_inner_apply ℝ dh (dd.clm_apply dr),
    fderiv_inner_apply ℝ dh (dd.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply dd dr, fderiv_clm_apply dd (differentiableAt_const _),
    fderiv_comp p (dl _) dp]
  simp [dv]
  rw [inner_apply_symm_of_curlOp_eq_zero z,(c.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]


theorem spatial_rate (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X)
    (t : ℝ) (x : Space) (z : fieldCurl L (P (t,x)) = 0) :
    fderiv ℝ (work P L X) (t,x) (1,0) =
      fderiv ℝ (fun y => potential P L (t,y)) x (X x) := by
  rw [rate c a b _ z]
  have e := ((work_reg c a b).2.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  exact congrArg (fun g : Space →L[ℝ] ℝ => g (X x)) e.fderiv.symm

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
