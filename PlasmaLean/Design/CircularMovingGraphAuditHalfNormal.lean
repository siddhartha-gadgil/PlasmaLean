/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfProbe

/-! # The local balance kills the normal part of the given trace, even for L² heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

variable {i : CurvedFace} {N Ω : Set Space} {σ : ℝ}
    {X : Map3} {Q : Space → Space} {u : Space → ℝ}

open WallL2.Thin

theorem annihilate (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (bal : Balance i N Ω f X Q σ) {b : Label} (c : ContDiff ℝ 2 b) (p : Periodic b) :
    (∫ q, (f q * ⟪i.area q • X q,i.N q⟫) * b q ∂cellMeasure) = 0 := by
  obtain ⟨d,cd,kd,sd,inn⟩ := probe op sub c p
  have r := (vanishes (Ω := Ω) cd kd).const_mul (bulk Ω Q)
  rw [mul_zero] at r
  apply eq_zero_of_pow_eq_zero (n:=2)
  apply le_antisymm _ (sq_nonneg _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds r
  filter_upwards with n
  have fl : flatten n 0 = 0 := by simp [flatten]
  have z := bal.bound ((WallL2.Thin.smooth n).comp cd) (kd.comp_left fl)
    ((tsupport_comp_subset fl d).trans sd)
  convert z using 2
  unfold loadWork
  apply integral_congr_ae
  filter_upwards with q
  rw [on_face cd (inn q).1,(inn q).2,real_inner_smul_right,Pi.smul_apply']
  ring

theorem normal (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (h : Square f) (a : Continuous X) (bal : Balance i N Ω f X Q σ) :
    ∀ᵐ q ∂cellMeasure, f q * ⟪i.area q • X q,i.N q⟫ = 0 := by
  let g := fun q => f q * ⟪i.area q • X q,i.N q⟫
  have m : Square g := mul_mem h (((i.area_smooth (n:=1)).continuous.smul a).inner i.cn)
  have k := (tendsto_const_nhds (x := m.toLp g)).inner (𝕜:=ℝ) (converges m)
  have z : ⟪m.toLp g,m.toLp g⟫ = 0 := by
    refine tendsto_nhds_unique k ?_
    apply tendsto_const_nhds.congr'
    filter_upwards with S
    rw [WallL2.pairing]
    exact (annihilate op sub bal (b := approx g S)
      (facePoly_real_smooth _ _) (periodic _ _)).symm
  have e := inner_self_eq_zero.mp z
  have l := m.coeFn_toLp
  rw [e] at l
  exact l.symm.trans (Lp.coeFn_zero _ _ _)

/-- U is the component vector in the face chart of the orthogonal projection
of X. No tangency of the supplied field X is imposed. -/
def Projects (i : CurvedFace) (X : Map3) (U : Plane → Plane) :=
  ∀ q, fderiv ℝ i.toTestFace.map q (U q) = X q - ⟪X q,i.N q⟫ • i.N q

theorem read (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (h : Square f) (a : Continuous X) (bal : Balance i N Ω f X Q σ)
    (proj : Projects i X U) (c : ContDiff ℝ 2 u) :
    i.loadWork f (i.area • X) (_root_.gradient u) =
      WallL2.response (i.area • U) f (u ∘ i.toTestFace.map) := by
  have e (q) : fderiv ℝ i.toTestFace.map q ((i.area • U) q) =
      i.area q • X q - ⟪i.area q • X q,i.N q⟫ • i.N q := by
    rw [Pi.smul_apply',map_smul,proj,smul_sub,real_inner_smul_left,mul_smul]
  rw [← load_grad e c]
  unfold loadWork
  apply integral_congr_ae
  filter_upwards [normal op sub h a bal] with q hq
  rw [Pi.smul_apply',inner_sub_left,mul_sub,eq_comm,sub_eq_self,real_inner_smul_left,← mul_assoc (f q)
    ⟪i.area q • X q,i.N q⟫,hq,zero_mul]

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
