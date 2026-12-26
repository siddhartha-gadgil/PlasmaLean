/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCharge

/-! # Converting both Newtonian boundary terms to one dipole moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open Fields.QSRank Forms Vacuum SmoothBoundary
open Construction.Flow Construction.Flow.Persist Axis Construction.Flow.PhaseData

private theorem kernel_even {x y : Space} (ne : x ≠ y) (v : Space) :
    fderiv ℝ inverseCube (y-x) v = fderiv ℝ inverseCube (x-y) v := by
  rw [fderiv_inverseCube_apply (sub_ne_zero.mpr ne.symm),
    fderiv_inverseCube_apply (sub_ne_zero.mpr ne), ← neg_sub x y,norm_neg,
    inner_neg_left,mul_neg,neg_div,smul_neg,neg_smul,neg_neg]

theorem charge_moment (i : CurvedFace) (a : HarmonicSide (core i.R i.z))
    (zero : (∫ q, flux i a.Y q ∂cellMeasure) = 0)
    (green : ∀ {y : Space}, y ∈ core i.R i.z →
      mass • a.Y y = ∫ q, (a.u (i.toTestFace.map q) * i.area q) •
        fderiv ℝ inverseCube (i.toTestFace.map q - y) (i.N q) -
        flux i a.Y q • inverseCube (i.toTestFace.map q - y) ∂cellMeasure) :
    ∃ w : AnglePoint → Space, Continuous w ∧ ∀ y ∈ core i.R i.z, a.Y y =
      ∫ q, fderiv ℝ inverseCube (y-i.toTestFace.map q) (w q) ∂cellMeasure := by
  have cf := flux_cont i a.cy.continuous
  obtain ⟨b,c,cb,cc,parts⟩ := charge_parts cf zero
  let K := i.toTestFace.map
  let d := fun q => a.u (K q) * i.area q
  have cd : Continuous d := (a.cu.continuous.comp i.ak.continuous).mul (jac_cont i.toClockFace)
  have dk (v : AnglePoint) : Continuous (fun q => fderiv ℝ K q v) :=
    i.ak.fderiv.continuous.clm_apply continuous_const
  let w := fun q => mass⁻¹ • (d q • i.N q -
    (b q • fderiv ℝ K q (1,0) + c q • fderiv ℝ K q (0,1)))
  have cw : Continuous w := (continuous_const (y := mass⁻¹)).smul
    ((cd.smul i.cn).sub ((cb.smul (dk (1,0))).add (cc.smul (dk (0,1)))))
  refine ⟨w,cw,?_⟩
  intro y hy
  have ne (q) : K q ≠ y := fun e => pathComponentIn_subset hy ⟨q,e⟩
  let g := fun q => inverseCube (K q-y)
  have ck : ContDiff ℝ 1 K := i.ak.contDiff
  have cg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    exact ((inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ne q)))).of_le (m := 1) (by simp)).comp q (f := fun q => K q - y)
        (ck.sub contDiff_const).contDiffAt
  have dg (q v) : fderiv ℝ g q v = fderiv ℝ inverseCube (K q-y) (fderiv ℝ K q v) := by
    have dif := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ne q)))).differentiableAt (by simp)
    exact DFunLike.congr_fun (dif.hasFDerivAt.comp q
      ((ck.differentiable one_ne_zero q).hasFDerivAt.sub_const y)).fderiv v
  have ct : Continuous (fun q => fderiv ℝ inverseCube (K q-y) (i.N q)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have df := (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr (ne q)))).continuousAt_fderiv (by simp)
    exact (df.comp (f := fun q => K q-y)
      (ck.continuous.continuousAt.sub continuousAt_const)).clm_apply i.cn.continuousAt
  have cg' (v : AnglePoint) : Continuous (fun q => fderiv ℝ g q v) :=
    (cg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [← inv_smul_smul₀ mass_pos.ne' (a.Y y),green hy]
  erw [integral_sub (charge_integrable (cd.smul ct)) (charge_integrable (cf.smul cg.continuous)),
    parts g cg,← integral_sub (charge_integrable (cd.smul ct))
      (charge_integrable ((cb.smul (cg' (1,0))).add (cc.smul (cg' (0,1))))),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with q
  rw [kernel_even (ne q)]
  simp only [w,map_smul,map_sub,map_add,dg]
  rfl

end PlasmaLean.Circular.CoilControl.Newtonian
