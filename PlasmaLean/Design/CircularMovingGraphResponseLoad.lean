/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRecoverGreen
public import PlasmaLean.Design.CircularMovingTangentialApprox

/-! # Surface gradients as scalar Green boundary data -/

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

variable (i : CurvedFace)

def derivAlong (e : Space) (φ : Space → ℝ) := fun y => ⟪gradient φ y,e⟫
def rotAlong (e : Space) (φ : Space → ℝ) := fun y => cross e (gradient φ y)

def responseLoad (A : Space → Space) (J : BoundaryCurrent 9 i) (e : Space) (φ : Space → ℝ) :=
  (∫ q, flux i (derivAlong e φ • A) q ∂cellMeasure) + J.pair (rotAlong e φ)

def coefficient (A : Space → Space) (J : BoundaryCurrent 9 i) (e : Space) (q : Plane) :=
  flux i A q • e + cross (J.J q) e

theorem coefficient_regular {A : Space → Space} (ca : ContDiff ℝ 9 A)
    (J : BoundaryCurrent 9 i) (e : Space) :
    ContDiff ℝ 9 (coefficient i A J e) := by
  have f : ContDiff ℝ 9 (flux i A) :=
    i.area_smooth.mul ((ca.comp i.ak.contDiff).inner ℝ i.normal_analytic.contDiff)
  exact (f.smul contDiff_const).add
    ((crossBilinear.contDiff.comp (show ContDiff ℝ 9 J.J by simpa using J.smooth)).clm_apply
      contDiff_const)

theorem coefficient_descends (A : Space → Space) (J : BoundaryCurrent 9 i) (e : Space)
    (p q : Plane) (h : i.toTestFace.map p = i.toTestFace.map q) :
    coefficient i A J e p = coefficient i A J e q := by
  have f := flux_periodic i A
  rw [coefficient,coefficient,J.descends p q h,i.descends f.first f.second p q h]

theorem responseLoad_eq {A : Space → Space} (ca : ContDiff ℝ 9 A)
    (J : BoundaryCurrent 9 i) (e : Space) {φ : Space → ℝ} (c : ContDiff ℝ 2 φ) :
    responseLoad i A J e φ = surfaceLoad i (coefficient i A J e) φ := by
  have dg := (gradient_test c).1.continuous
  have cp : Continuous (derivAlong e φ) := dg.inner continuous_const
  have cz : Continuous (rotAlong e φ) := (crossBilinear e).continuous.comp dg
  have m := cell_integrable (flux_cont i (cp.smul ca.continuous))
  have n : Integrable (fun q => ⟪rotAlong e φ (i.toTestFace.map q),J.J q⟫) cellMeasure := cell_integrable ((cz.comp i.ak.continuous).inner J.smooth.continuous)
  unfold responseLoad BoundaryCurrent.pair surfaceLoad
  rw [← integral_add m n]
  apply integral_congr_ae
  filter_upwards with q
  have cyc (u w : Space) : ⟪cross e u,w⟫ = ⟪u,cross w e⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  change i.area q * ⟪derivAlong e φ (i.toTestFace.map q) • A (i.toTestFace.map q),i.N q⟫ +
    ⟪cross e (gradient φ (i.toTestFace.map q)),J.J q⟫ = _
  rw [cyc,coefficient,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  unfold derivAlong SmoothBoundary.flux
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
