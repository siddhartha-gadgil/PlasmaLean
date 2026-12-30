/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Move
public import PlasmaLean.Design.CircularMovingGraphWallL2Multiplier

/-! # Pointwise Piola density as a smooth function of the chart jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

abbrev Shift := (Space →L[ℝ] Space) × Space

def areaJet (D : Plane →L[ℝ] Space) : ℝ :=
  √(⟪D (1,0),D (1,0)⟫ * ⟪D (0,1),D (0,1)⟫ - ⟪D (1,0),D (0,1)⟫ ^ 2)

theorem areaJet_continuous : Continuous areaJet := by
  have c : Continuous (fun L : Plane →L[ℝ] Space => L) := continuous_id
  have a := c.clm_apply (continuous_const (y := ((1,0) : Plane)))
  have b := c.clm_apply (continuous_const (y := ((0,1) : Plane)))
  exact (((a.inner a).mul (b.inner b)).sub ((a.inner b).pow 2)).sqrt

theorem areaJet_smooth {D : Plane →L[ℝ] Space} (inj : Function.Injective D) :
    ContDiffAt ℝ 1 areaJet D := by
  have c : ContDiff ℝ 1 (fun L : Plane →L[ℝ] Space => L) := contDiff_id
  have a := c.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := c.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact ((((a.inner ℝ a).mul (b.inner ℝ b)).sub ((a.inner ℝ b).pow 2)).contDiffAt.sqrt
    (surface_gram_pos inj).ne')

def densityDiff (i : CurvedFace) (A : Map3) (z : Plane × Shift) : Space :=
  let D := ContinuousLinearMap.id ℝ Space + z.2.1
  i.area z.1 • A z.1 -
    areaJet (D.comp (fderiv ℝ i.toTestFace.map z.1)) • D.inverse (A z.1 + z.2.2)

theorem densityDiff_zero (i : CurvedFace) (A : Map3) (q : Plane) :
    densityDiff i A (q,0) = 0 := by
  simp [densityDiff]
  exact sub_self _

theorem densityDiff_smooth (i : CurvedFace) (a : ContDiff ℝ 1 A) (q : Plane) :
    ContDiffAt ℝ 1 (densityDiff i A) (q,0) := by
  let D (z : Plane × Shift) := ContinuousLinearMap.id ℝ Space + z.2.1
  have d : ContDiff ℝ 1 D := contDiff_const.add contDiff_snd.fst
  have id : D (q,0) = ContinuousLinearMap.id ℝ Space := by simp [D]
  have inv : (D (q,0)).IsInvertible := by
    rw [id]
    exact ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩
  have e := d.clm_comp
    ((show ContDiff ℝ 1 (fderiv ℝ i.toTestFace.map) from i.ak.fderiv.contDiff).comp contDiff_fst)
  have inj : Function.Injective ((D (q,0)).comp (fderiv ℝ i.toTestFace.map q)) :=
    inv.injective.comp (i.emb.immersion q)
  have j := (areaJet_smooth inj).comp (q,0) e.contDiffAt
  have u := (inv.contDiffAt_map_inverse (n := 1)).comp (q,0) d.contDiffAt
  have x := a.comp (contDiff_fst (F := Shift))
  exact (((i.area_smooth.comp contDiff_fst).smul x).contDiffAt).sub
    (j.smul (u.clm_apply (x.add contDiff_snd.snd).contDiffAt))

theorem densityDiff_eq (i : CurvedFace) (A B : Map3) (c : ContDiff ℝ 2 Ψ) (q : Plane) :
    densityDiff i A (q,strain i Ψ q,(B-A) q) =
      i.area q • A q - piolaTrace Ψ i B q := by
  unfold densityDiff piolaTrace strain
  simp only [Pi.sub_apply,add_sub_cancel]
  rw [show faceJac (movedPoint Ψ i) q =
    areaJet (fderiv ℝ (movedPoint Ψ i) q) from rfl,moved_d i c]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
