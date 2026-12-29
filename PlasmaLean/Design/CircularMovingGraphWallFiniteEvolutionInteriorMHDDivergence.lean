/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDCollar

/-! # The commutator of spatial divergence and a spacetime derivative -/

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

namespace Interior.Solenoidal

variable {X Y : ℝ × Space → Space} {t α : ℝ} {x : Space} {z : ℝ × Space}

/-- Restrict an ambient derivative to spatial directions. -/
def cut : ((ℝ × Space) →L[ℝ] Space) →L[ℝ] Space →L[ℝ] Space :=
  (ContinuousLinearMap.compL ℝ Space (ℝ × Space) Space).flip
    (ContinuousLinearMap.inr ℝ ℝ Space)

def spatial (X : ℝ × Space → Space) (z : ℝ × Space) := cut (fderiv ℝ X z)
def divergence (X : ℝ × Space → Space) (z : ℝ × Space) :=
  TauCeti.traceCLM ℝ Space (spatial X z)
def directional (α : ℝ) (Y X : ℝ × Space → Space) (z : ℝ × Space) :=
  fderiv ℝ X z (α,Y z)

theorem slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Space → F} (h : DifferentiableAt ℝ f (t,x)) :
    HasFDerivAt (fun y => f (t,y))
      ((fderiv ℝ f (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
  h.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

theorem divergence_eq (h : DifferentiableAt ℝ X (t,x)) :
    divergence X (t,x) = fieldDiv (fun y => X (t,y)) x := by
  rw [divergence,trace_eq_div,fieldDiv,(slice h).fderiv]
  rfl

theorem dgradient (c : ContDiffAt ℝ 2 X z) : DifferentiableAt ℝ (fderiv ℝ X) z :=
  (c.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem ddiv (c : ContDiffAt ℝ 2 X z) :
    HasFDerivAt (divergence X) (((TauCeti.traceCLM ℝ Space).comp cut).comp
      (fderiv ℝ (fderiv ℝ X) z)) z :=
  ((TauCeti.traceCLM ℝ Space).comp cut).hasFDerivAt.comp z (dgradient c).hasFDerivAt

theorem ddirectional (α : ℝ) (c : ContDiffAt ℝ 2 X z) (d : DifferentiableAt ℝ Y z) :
    HasFDerivAt (directional α Y X)
      (((fderiv ℝ X z).comp ((0 : ℝ × Space →L[ℝ] ℝ).prod (fderiv ℝ Y z))) +
        (fderiv ℝ (fderiv ℝ X) z).flip (α,Y z)) z :=
  (dgradient c).hasFDerivAt.clm_apply
    ((hasFDerivAt_const α z).prodMk d.hasFDerivAt)

/-- Differentiating the direction contributes a trace product,
which cancels in an antisymmetric difference. -/
theorem commutator (α : ℝ) (c : ContDiffAt ℝ 2 X z) (d : DifferentiableAt ℝ Y z) :
    divergence (directional α Y X) z =
      TauCeti.traceCLM ℝ Space ((spatial X z).comp (spatial Y z)) +
        fderiv ℝ (divergence X) z (α,Y z) := by
  rw [divergence,spatial,(ddirectional α c d).fderiv,(ddiv c).fderiv,
    map_add,map_add]
  congr 1
  change TauCeti.traceCLM ℝ Space _ =
    TauCeti.traceCLM ℝ Space (cut (fderiv ℝ (fderiv ℝ X) z (α,Y z)))
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  exact (c.isSymmSndFDerivAt (by simp)) (0,y) (α,Y z)

end Interior.Solenoidal

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
