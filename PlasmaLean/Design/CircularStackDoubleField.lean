/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackDoubleLayer

/-! # Differentiation of the interior double layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem double_layer (i : CurvedFace) {K : Set Space} (sub : K ⊆ core i.R i.z)
    {w : AnglePoint → ℝ} (cw : Continuous w)
    {h : Space → ℝ} {B : Space → Space}
    (grad : ∀ y ∈ core i.R i.z, HasFDerivAt h (innerSL ℝ (B y)) y)
    (eq : EqOn (fun y => cell (w * flux i (fun x => -inverseCube (x-y))))
      (fun y => -Newtonian.mass * h y) (core i.R i.z))
    {μ : ℝ} (pm : 0 < μ) :
    ∃ (F : ↥angularCell → Frame K) (c : ↥angularCell → ℝ),
      Continuous (fun q => (F q).centre) ∧ Continuous (fun q => (F q).u) ∧
      Continuous (fun q => (F q).v) ∧ Continuous c ∧
      EqOn B (fun y => ∫ q, c q • dipole μ (F q).centre (F q).u (F q).v y ∂squareMeasure)
        (core i.R i.z) := by
  obtain ⟨u,v,cu,cv,ind,area⟩ := i.double_frame
  let F : ↥angularCell → Frame K := fun q => ⟨i.toTestFace.map q, u q, v q,
    fun hq => disjoint_left.mp i.core_off (sub hq) (mem_range_self _), ind q⟩
  let c : ↥angularCell → ℝ := fun q => 4 / (μ * Newtonian.mass) * w q
  have cc : Continuous c := continuous_const.mul (cw.comp continuous_subtype_val)
  refine ⟨F,c,i.ak.continuous.comp continuous_subtype_val,cu.comp continuous_subtype_val,
    cv.comp continuous_subtype_val,cc,?_⟩
  intro y hy
  have off (q : ↥angularCell) : i.toTestFace.map q ≠ y :=
    fun e => disjoint_left.mp i.core_off hy ⟨q,e⟩
  let G := fun q : ↥angularCell => c q • dipole μ (F q).centre (F q).u (F q).v y
  have form (q : ↥angularCell) : G q =
      c q • (-μ/4) • fderiv ℝ inverseCube (y-i.toTestFace.map q) (i.area q • i.N q) := by
    unfold G F
    dsimp only
    rw [dipole_value μ _ _ _ (off q).symm,area]
  have cg : Continuous G := by
    have cf : Continuous (fun q : ↥angularCell => fderiv ℝ inverseCube (y-i.toTestFace.map q)) := by
      apply continuous_iff_continuousAt.mpr
      intro q
      have df := (inverseCube_contDiffOn.contDiffAt
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr (off q).symm))).continuousAt_fderiv (by simp)
      exact df.comp (f := fun q : ↥angularCell => y-i.toTestFace.map q)
        ((continuous_const.sub (i.ak.continuous.comp continuous_subtype_val)).continuousAt)
    have ca : Continuous i.area := jac_cont i.toClockFace
    rw [funext form]
    exact cc.smul ((continuous_const (y := -μ/4)).smul (cf.clm_apply ((ca.smul i.cn).comp continuous_subtype_val)))
  have : CompactSpace ↥angularCell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have ig : Integrable G squareMeasure := cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change B y = ∫ q, G q ∂squareMeasure
  apply ext_inner_left ℝ
  intro d
  rw [← integral_inner ig,real_inner_comm (B y) d]
  have mass := Newtonian.mass_pos
  calc
    _ = (-Newtonian.mass)⁻¹ * (-Newtonian.mass * inner ℝ (B y) d) := by
      rw [inv_mul_cancel_left₀ (neg_ne_zero.mpr mass.ne')]
    _ = _ := by
      rw [← double_pair i cw grad eq hy d, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      rw [form,real_inner_smul_right,real_inner_smul_right,map_smul,
        real_inner_smul_right,double_symm (off q)]
      unfold c
      field_simp

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
