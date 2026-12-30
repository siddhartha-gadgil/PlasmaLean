/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressPatch

/-! # Classical momentum by a divergence identity -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Q V v : Space → Space} {d : Space → ℝ}
    {μ τ ρ : ℝ}

/-- The sign is that of the physical force. In a plasma τ is γ times the
equilibrium pressure and d is the divergence of the displacement. -/
def force (B Q : Space → Space) (d : Space → ℝ) (μ τ : ℝ) (x : Space) :=
  μ⁻¹ • cross (fieldCurl Q x) (B x) + τ • _root_.gradient d x

/-- The bulk divergence term for a test displacement. -/
def workField (B Q : Space → Space) (d : Space → ℝ) (μ τ : ℝ) (V : Space → Space) (x : Space) :=
  μ⁻¹ • cross (cross (V x) (B x)) (Q x) + τ • d x • V x

theorem work_cont (a : ContDiff ℝ 1 B) (b : ContDiff ℝ 1 Q) (c : ContDiff ℝ 1 d)
    (k : ContDiff ℝ 1 V) : ContDiff ℝ 1 (workField B Q d μ τ V) :=
  (((crossBilinear.contDiff.comp ((crossBilinear.contDiff.comp k).clm_apply a)).clm_apply b).const_smul
    _).add ((c.smul k).const_smul _)

theorem triple (A B V : Space) : ⟪A,cross V B⟫ = -⟪cross A B,V⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem force_cont (a : Continuous B) (b : ContDiff ℝ 1 Q) (c : ContDiff ℝ 1 d) :
    Continuous (force B Q d μ τ) :=
  ((continuous_const (y := μ⁻¹)).smul ((crossBilinear.continuous.comp (Audit.curl_cont b)).clm_apply a)).add
    ((continuous_const (y := τ)).smul ((InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      (c.continuous_fderiv one_ne_zero)))

theorem two_fields {u w : Space → Space} (a : ContDiff ℝ 1 u) (b : ContDiff ℝ 1 w)
    (p q : ℝ) (x : Space) :
    fieldDiv (fun z => p • u z + q • w z) x = p * fieldDiv u x + q * fieldDiv w x := by
  have e := (((a.differentiable one_ne_zero x).hasFDerivAt.const_smul p).add
    ((b.differentiable one_ne_zero x).hasFDerivAt.const_smul q)).fderiv
  change fieldDiv (p • u + q • w) x = _
  rw [fieldDiv,e]
  simp [fieldDiv,divOp,Finset.sum_add_distrib,Finset.mul_sum]

theorem work_rate (a : ContDiff ℝ 1 B) (b : ContDiff ℝ 1 Q) (c : ContDiff ℝ 1 d)
    (k : ContDiff ℝ 1 V) (x : Space) :
    fieldDiv (workField B Q d μ τ V) x = μ⁻¹ * ⟪Q x,frozen V B x⟫ +
      τ * ⟪d x,fieldDiv V x⟫ + ⟪force B Q d μ τ x,V x⟫ := by
  have v : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp k).clm_apply a
  have w : ContDiff ℝ 1 (fun y => cross (cross (V y) (B y)) (Q y)) :=
    (crossBilinear.contDiff.comp v).clm_apply b
  unfold workField
  rw [two_fields w (show ContDiff ℝ 1 (fun y => d y • V y) from c.smul k),curl_div_pair v b,fieldDiv_smul
    (c.differentiable one_ne_zero x) (k.differentiable one_ne_zero x),
    triple,force,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left,Real.inner_apply,frozen,real_inner_comm (Q x)]
  unfold QSRank.along
  ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
