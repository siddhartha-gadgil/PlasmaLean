/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCurl

/-! # The skew part of surface pressure work is an exact curl -/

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
    {t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


theorem cross_curl (db : DifferentiableAt ℝ B x) (dv : DifferentiableAt ℝ V x) :
    fieldCurl (fun y => cross (B y) (V y)) x =
      fieldDiv V x • B x - fieldDiv B x • V x - fderiv ℝ V x (B x) + fderiv ℝ B x (V x) := by
  have d := crossBilinear.hasFDerivAt_of_bilinear db.hasFDerivAt dv.hasFDerivAt
  have decomp (L : Space →L[ℝ] Space) (u : Space) : L u = u 0 • L (Vacuum.coordVec 0) +
      u 1 • L (Vacuum.coordVec 1) + u 2 • L (Vacuum.coordVec 2) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    congr 1
    ext j
    fin_cases j <;> simp [Vacuum.coordVec]
  rw [decomp (fderiv ℝ V x) (B x),decomp (fderiv ℝ B x) (V x),fieldCurl]
  erw [d.fderiv]
  ext j
  fin_cases j <;> simp [curlOp,fieldDiv,divOp,Fin.sum_univ_three,crossBilinear_apply,
    Fields.cross,crossProduct] <;> ring

theorem static_formula (B V : Space → Space) (p γ : ℝ) (x z : Space) :
    tractionRate B 0 V p γ x z = WallPath.total B p x • fderiv ℝ V x z -
      (fieldDiv V x * WallPath.total B p x + ⟪fderiv ℝ B x (V x),B x⟫) • z := by
  change (-(‖B x‖^2/2+p)) • (-(fderiv ℝ V x z)) +
    (fieldDiv V x * (-(‖B x‖^2/2+p)) - pressureRate B 0 V p γ x) • z = _
  rw [zero_pressure,neg_smul,smul_neg,neg_neg,WallPath.total,real_inner_self_eq_norm_sq,
    real_inner_comm (B x) (fderiv ℝ B x (V x)),mul_neg,sub_eq_add_neg,← neg_add,neg_smul,sub_eq_add_neg]

theorem traction_curl (c : ContDiff ℝ 1 B) (v : DifferentiableAt ℝ V x)
    (e : DifferentiableAt ℝ Z x) (p γ : ℝ) :
    tractionRate B 0 V p γ x (Z x) - tractionRate B 0 Z p γ x (V x) =
      fieldCurl (fun y => cross (WallPath.total B p y • V y) (Z y)) x := by
  have d := (total_smooth c p).differentiable one_ne_zero x
  have b := c.differentiable one_ne_zero x
  have g : fderiv ℝ (fun y => WallPath.total B p y • V y) x (Z x) =
      WallPath.total B p x • fderiv ℝ V x (Z x) + ⟪fderiv ℝ B x (Z x),B x⟫ • V x := by
    rw [fderiv_fun_smul d v]
    change WallPath.total B p x • fderiv ℝ V x (Z x) + fderiv ℝ (WallPath.total B p) x (Z x) • V x = _
    rw [total_rate b]
  rw [static_formula,static_formula,cross_curl (B:=fun y => WallPath.total B p y • V y) (d.smul v) e,fieldDiv_smul d v,
    QSRank.along,total_rate b,g,map_smul,smul_smul,mul_comm (WallPath.total B p x) (fieldDiv V x),
    add_comm ⟪fderiv ℝ B x (V x),B x⟫]
  simp only [_root_.add_smul]
  abel

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
