/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeRegion

/-! # Compactly supported primitives for closed one-forms in space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

private theorem outside_connected {r : ℝ} (pr : 0 < r) :
    IsPreconnected {x : Space | r < ‖x‖} := by
  have dim : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank]
    simp [Space,finrank_euclideanSpace]
  let g := fun z : ℝ × Space => z.1 • z.2
  have e : {x : Space | r < ‖x‖} = g '' (Ioi r ×ˢ sphere (0:Space) 1) := by
    ext x
    constructor
    · intro hx
      have p : 0 < ‖x‖ := pr.trans hx
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨hx,?_⟩,smul_inv_smul₀ p.ne' x⟩
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
        inv_mul_cancel₀ p.ne']
    rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
    rw [mem_sphere,dist_zero_right] at hy
    change r < ‖t • y‖
    rwa [norm_smul,Real.norm_of_nonneg (pr.trans ht).le,hy,mul_one]
  rw [e]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere dim (0:Space) 1)).image g
    (continuous_fst.smul continuous_snd).continuousOn

/-- Poincaré's primitive is constant on the connected exterior of a large ball. -/
theorem compact_primitive {Y : Space → Space} (c : ContDiff ℝ 1 Y)
    (k : HasCompactSupport Y) (h : ∀ x, fieldCurl Y x = 0) :
    ∃ f : Space → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      ∀ x, fderiv ℝ f x = innerSL ℝ (Y x) := by
  let form := (innerSL ℝ (E:=Space)) ∘ Y
  have cw : ContDiff ℝ 1 form := (innerSL ℝ).contDiff.comp c
  have symm (x) (_ : x ∈ (univ : Set Space)) (u v : Space) :
      fderiv ℝ form x u v = fderiv ℝ form x v u := by
    unfold form
    rw [fderiv_comp x
      (innerSL ℝ).differentiableAt (c.differentiable one_ne_zero x),(innerSL ℝ).fderiv]
    exact inner_apply_symm_of_curlOp_eq_zero (h x) u v
  obtain ⟨g,d⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (cw.differentiable one_ne_zero).differentiableOn symm
  have dg : Differentiable ℝ g := fun x => (d x trivial).differentiableAt
  have eg : fderiv ℝ g = form := funext fun x => (d x trivial).fderiv
  have cg : ContDiff ℝ 1 g := by
    apply contDiff_one_iff_fderiv.mpr
    exact ⟨dg,eg.symm ▸ cw.continuous⟩
  obtain ⟨R,p,sub⟩ := k.isCompact.isBounded.subset_ball_lt 0 0
  have op : IsOpen {x : Space | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have zero : EqOn (fderiv ℝ g) 0 {x : Space | R < ‖x‖} := by
    intro x hx
    have e : x ∉ tsupport Y := fun z => (show R < ‖x‖ from hx).not_ge
      (mem_ball_zero_iff.mp (sub z)).le
    simp [eg,form,image_eq_zero_of_notMem_tsupport e]
  obtain ⟨a,eq⟩ := op.exists_is_const_of_fderiv_eq_zero (outside_connected p)
    dg.differentiableOn zero
  refine ⟨fun x => g x - a,cg.sub contDiff_const,?_,fun x => ((d x trivial).sub_const a).fderiv⟩
  refine hasCompactSupport_of_vanish (isCompact_closedBall 0 R) (fun x hx => sub_eq_zero.mpr ?_)
  exact eq x (by simpa [mem_closedBall] using hx)

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
