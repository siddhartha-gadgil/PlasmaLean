/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonShort

/-! # Time regularity of the transported one-sided fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {B : Space → Space} {x : Space} {p : ℝ}

/-- Evaluate both magnetic fields at the same current point, using a smooth
one-sided continuation for the reference field. In the crossing layer
we only use the absolute bound on the transported entries. -/
def signals (P : ℝ → Space ≃ₜ Space) (B : Space → Space) (p : ℝ) (z : ℝ × Space) :
    Space × ℝ × Space :=
  (pushField (P z.1) B (P z.1 z.2),
    p * density (P z.1) (P z.1 z.2) ^ ((4:ℝ)/3), B (P z.1 z.2))

theorem launch (e : P 0 = Homeomorph.refl _) (x : Space) :
    signals P B p (0,x) = (B x,p,B x) := by
  simp [signals,pushField,density,e,show (⇑(Homeomorph.refl Space)) = id from rfl,
    show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id]

theorem launch_J (e : P 0 = Homeomorph.refl _) (x : Space) : J P 0 x = 1 := by
  simp [J,F,e,show (⇑(Homeomorph.refl Space)) = id from rfl,
    show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id]

theorem gradient (h : Evolution.Regular P) :
    ContDiff ℝ 1 (fun z : ℝ × Space => F P z.1 z.2) := by
  have u : ContDiff ℝ 2 (Function.uncurry fun z : ℝ × Space => fun x => P z.1 x) :=
    ContDiff.comp h (contDiff_fst.fst.prodMk contDiff_snd)
  exact u.fderiv contDiff_snd (by norm_num)

theorem signals_regular (h : Evolution.Regular P) (e : P 0 = Homeomorph.refl _)
    (b : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (signals P B p) (0,x) := by
  have u : ContDiffAt ℝ 1 (fun z : ℝ × Space => J P z.1 z.2) (0,x) :=
    (material_det.comp (gradient h)).contDiffAt
  have n : J P 0 x ≠ 0 := (launch_J e x).symm ▸ one_ne_zero
  have g : ContDiffAt ℝ 1 (fun z : ℝ × Space => P z.1 z.2) (0,x) :=
    (ContDiff.of_le h (by norm_num)).contDiffAt
  have i : ContDiffAt ℝ 1 B (P 0 x) := by simpa [e] using b
  unfold signals
  simp only [pushField,density,Homeomorph.symm_apply_apply]
  exact (((u.abs n).inv (abs_ne_zero.mpr n)).smul
    ((gradient h).contDiffAt.clm_apply (b.comp _ contDiffAt_snd))).prodMk
    ((contDiffAt_const.mul ((u.inv n).rpow_const_of_ne (inv_ne_zero n))).prodMk (i.comp (f:=fun z : ℝ × Space => P z.1 z.2) (0,x) g))

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
