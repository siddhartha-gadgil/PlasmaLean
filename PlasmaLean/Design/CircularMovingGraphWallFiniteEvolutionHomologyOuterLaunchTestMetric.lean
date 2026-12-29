/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchProjected

/-! # The multiplier for the vacuum Maxwell stress against an independent test -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


/-- The material stress test is the quadratic form of a bounded multiplier
on the reference gap. The test gradient is kept independent of the motion. -/
def stressMetric (R : ℝ → Space ≃ₜ Space) (Z : Space → Space) (t : ℝ) (x : Space) : Matrix :=
  let A := Material.F R t x
  let L := fderiv ℝ Z x
  (A.det⁻¹) • (A.adjoint.comp L - (divOp (L.comp A.inverse)/2) • A.adjoint.comp A)

theorem stress_metric_pair (R : ℝ → Space ≃ₜ Space) (Z : Space → Space)
    (t : ℝ) (x a b : Space) :
    let A := Material.F R t x
    let L := fderiv ℝ Z x
    ⟪stressMetric R Z t x a,b⟫ =
      A.det⁻¹ * (⟪L a,A b⟫ - divOp (L.comp A.inverse)/2*⟪A a,A b⟫) := by
  dsimp only [stressMetric]
  let A := Material.F R t x
  let L := fderiv ℝ Z x
  change ⟪A.det⁻¹ • (A.adjoint (L a) - (divOp (L.comp A.inverse)/2) • A.adjoint (A a)),b⟫ = _
  rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]

theorem stress_metric_law (Z : Space → Space) (b : Space) (j : 0 < Material.J R t x) :
    ⟪stressMetric R Z t x b,b⟫ =
      Material.contract (law b 0 (Material.F R t x)) (fderiv ℝ Z x) := by
  rw [stress_metric_pair,law,contract_piola,contract_cauchy,ContinuousLinearMap.comp_apply,
    map_smul,(invertible j).inverse_apply_self,map_smul,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq,
    real_inner_comm (fderiv ℝ Z x b),zero_mul,add_zero]
  have d : (Material.F R t x).det ≠ 0 := j.ne'
  field_simp

theorem stress_metric_zero (z : R 0 = Homeomorph.refl _) (Z : Space → Space) (x b d : Space) :
    ⟪stressMetric R Z 0 x b,d⟫ + ⟪stressMetric R Z 0 x d,b⟫ =
      ⟪-(firstVariation Z x b),d⟫ := by
  rw [stress_metric_pair,stress_metric_pair,first_F z,
    show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id,
    ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,inv_one]
  change _ = ⟪-(fieldDiv Z x • b - fderiv ℝ Z x b - (fderiv ℝ Z x).adjoint b),d⟫
  rw [inner_neg_left,inner_sub_left,inner_sub_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,fieldDiv,real_inner_comm (fderiv ℝ Z x d),
    real_inner_comm b d]
  ring

variable (c : Regular R) (z : R 0 = Homeomorph.refl _)
include c z

theorem stress_metric_smooth (g : ContDiff ℝ 2 Z) (x : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (stressMetric R Z)) (0,x) := by
  have a := (smooth_F c).contDiffAt (x:=(0,x))
  have j : 0 < Material.J R 0 x := by rw [first_J z]; exact zero_lt_one
  have b := adjoint_smooth.contDiffAt.comp _ a
  have d := ((invertible j).contDiffAt_map_inverse (n:=1)).comp (0,x) a
  have k : ContDiffAt ℝ 1 (fun y : ℝ × Space => fderiv ℝ Z y.2) (0,x) :=
    ((g.fderiv_right (by norm_num)).comp contDiff_snd).contDiffAt
  have l : ContDiffAt ℝ 1 (fun y : ℝ × Space =>
      divOp ((fderiv ℝ Z y.2).comp (Material.F R y.1 y.2).inverse)) (0,x) := by
    simp_rw [← trace_eq_div]
    exact (TauCeti.traceCLM ℝ Space).contDiff.contDiffAt.comp _ (k.clm_comp d)
  exact (((smooth_J c).contDiffAt (x:=(0,x))).inv j.ne').smul
    ((b.clm_comp k).sub ((l.div_const _).smul (b.clm_comp a)))

theorem stress_metric_rate (Z : Space → Space) (x b : Space) :
    ⟪deriv (fun t => stressMetric R Z t x) 0 b,b⟫ =
      Material.contract (stressRate b 0 (fderiv ℝ (Material.velocity R 0) x)) (fderiv ℝ Z x) := by
  let W := fun t => stressMetric R Z t x
  let L := fderiv ℝ Z x
  have j : 0 < Material.J R 0 x := by rw [first_J z]; exact zero_lt_one
  have q := rate_F c 0 x
  have k : DifferentiableAt ℝ (law b 0) (Material.F R 0 x) := by rw [first_F z]; exact law_diff _ _
  have e := (pairing L).hasFDerivAt.comp_hasDerivAt 0 (k.hasFDerivAt.comp_hasDerivAt 0 q)
  have u : DifferentiableAt ℝ W 0 := by
    let V := fun y => L y
    have h : ContDiff ℝ 2 V := L.contDiff
    have w : W = fun t => stressMetric R V t x := by
      funext t
      rw [stressMetric,show fderiv ℝ V x = L from L.hasFDerivAt.fderiv]
      rfl
    rw [w]
    exact ((stress_metric_smooth c z h x).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have r := (u.hasDerivAt.clm_apply (hasDerivAt_const 0 b)).inner ℝ (hasDerivAt_const 0 b)
  have l := r.unique (e.congr_of_eventuallyEq
    (((rate_J c 0 x).continuousAt.eventually (lt_mem_nhds j)).mono fun _ i =>
      stress_metric_law Z b i))
  rw [map_zero,add_zero,inner_zero_right,zero_add,first_F z,Fdot_eq c] at l
  exact l

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
