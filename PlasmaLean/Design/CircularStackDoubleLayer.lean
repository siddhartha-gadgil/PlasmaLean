/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackDouble
public import PlasmaLean.Design.CircularMovingDoubleFrame

/-! # Differentiation of the interior double layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

def squareMeasure : Measure ↥angularCell := Measure.comap Subtype.val volume

instance squareFinite : IsFiniteMeasure squareMeasure := by
  have me := MeasurableEmbedding.subtype_coe
    (show MeasurableSet angularCell from measurableSet_Icc.prod measurableSet_Icc)
  constructor
  rw [squareMeasure, Measure.comap_apply _ me.injective me.measurableSet_image'
    _ MeasurableSet.univ, image_univ, Subtype.range_coe]
  exact (show IsCompact angularCell from isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem double_cell {g : AnglePoint → ℝ} (cg : Continuous g) :
    cell g = ∫ q : ↥angularCell, g q ∂squareMeasure := by
  refine (cell_eq cg).trans (Eq.trans ?_ (integral_subtype (s := angularCell)
    (measurableSet_Icc.prod measurableSet_Icc) g).symm)
  rw [cellMeasure,
    Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
    Measure.volume_eq_prod ℝ ℝ]
  rfl

theorem double_pair (i : CurvedFace) {w : AnglePoint → ℝ} (cw : Continuous w)
    {h : Space → ℝ} {B : Space → Space}
    (grad : ∀ y ∈ core i.R i.z, HasFDerivAt h (innerSL ℝ (B y)) y)
    (eq : EqOn (fun y => cell (w * flux i (fun x => -inverseCube (x-y))))
      (fun y => -Newtonian.mass * h y) (core i.R i.z))
    {y : Space} (hy : y ∈ core i.R i.z) (v : Space) :
    (∫ q : ↥angularCell, w q * (i.area q * inner ℝ
      (fderiv ℝ inverseCube (i.toTestFace.map q-y) v) (i.N q)) ∂squareMeasure) =
        -Newtonian.mass * inner ℝ (B y) v := by
  have off : y ∉ range i.toTestFace.map := disjoint_left.mp i.core_off hy
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have dl : HasDerivAt (fun t : ℝ => y+t • v) v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have d := (grad y hy)
  have da : HasFDerivAt h (innerSL ℝ (B y)) (y + (0:ℝ) • v) := by simpa
  have der := (da.comp_hasDerivAt 0 dl).const_mul (-Newtonian.mass)
  have near := dl.continuousAt.eventually (op.mem_nhds
    (show y + (0:ℝ) • v ∈ core i.R i.z by simpa))
  have result := (double_deriv i cw off v).unique
    (der.congr_of_eventuallyEq (near.mono fun _ ht => eq ht))
  have dc : Continuous (fun q => fderiv ℝ inverseCube (i.toTestFace.map q-y) v) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have df := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (show i.toTestFace.map q ≠ y from
        fun e => off ⟨q,e⟩)))).continuousAt_fderiv (by simp)
    exact (df.comp (f := fun q => i.toTestFace.map q-y)
      (i.ak.continuous.continuousAt.sub continuousAt_const)).clm_apply continuousAt_const
  have ca : Continuous i.area := jac_cont i.toClockFace
  exact (double_cell (cw.mul (ca.mul (dc.inner i.cn)))).symm.trans result

theorem double_symm {x y : Space} (ne : x ≠ y) (v w : Space) :
    inner ℝ v (fderiv ℝ inverseCube (y-x) w) =
      inner ℝ (fderiv ℝ inverseCube (x-y) v) w := by
  rw [fderiv_inverseCube_symm (sub_ne_zero.mpr ne),fderiv_inverseCube_apply
    (sub_ne_zero.mpr ne.symm),fderiv_inverseCube_apply (sub_ne_zero.mpr ne),
    ← neg_sub x y,norm_neg,inner_neg_left]
  rw [mul_neg,neg_div,smul_neg,neg_smul,neg_neg]

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
