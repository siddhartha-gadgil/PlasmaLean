/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorLaunch

/-! # From the pointwise Lorentz and pressure force to virtual work -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

/-- Gas pressure is measured in magnetic units, so it includes μ. -/
def traction (V G : Space → Space) (Q : Space → ℝ) (x : Space) :=
  stress V G (Q x) x

/-- The magnetic tension minus the gradient of total pressure. -/
def force (G : Space → Space) (Q : Space → ℝ) (x : Space) :=
  fderiv ℝ G x (G x) - (fderiv ℝ G x).adjoint (G x) - _root_.gradient Q x

variable {G : Space → Space} {Q : Space → ℝ}

theorem div_traction (v : DifferentiableAt ℝ V x) (g : DifferentiableAt ℝ G x)
    (q : DifferentiableAt ℝ Q x) (d : fieldDiv G x = 0) :
    fieldDiv (traction V G Q) x = first V G (Q x) x + ⟪V x,force G Q x⟫ := by
  let r := total G 0 + Q
  have dg : DifferentiableAt ℝ (fun y => ⟪G y,G y⟫) x := g.inner ℝ g
  have da : DifferentiableAt ℝ (total G 0) x := by
    unfold total
    simp only [div_eq_mul_inv]
    exact (dg.mul_const _).add_const _
  have dr : DifferentiableAt ℝ r x := da.add q
  have a : DifferentiableAt ℝ (fun y => ⟪G y,V y⟫ • G y) x := (g.inner ℝ v).smul g
  have b : DifferentiableAt ℝ (fun y => r y • V y) x := dr.smul v
  have e : traction V G Q =
      (fun y => ⟪G y,V y⟫ • G y) - (fun y => r y • V y) := by
    funext y
    simp [traction,stress,r,total]
  have h : fderiv ℝ r x (V x) = ⟪fderiv ℝ G x (V x),G x⟫ + fderiv ℝ Q x (V x) := by
    rw [show r = total G 0 + Q from rfl,
      fderiv_add da q,
      add_apply,total_rate g]
  rw [e,fieldDiv,fderiv_sub a b,divOp_sub,← fieldDiv,← fieldDiv,
    fieldDiv_smul (g.inner ℝ v) g,fieldDiv_smul dr v,d,QSRank.along,QSRank.along,
    fderiv_inner_apply ℝ g v,h,first,force,inner_sub_right,inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right,inner_gradient_right,starRingEnd_apply,star_trivial,
    real_inner_comm (fderiv ℝ V x (G x)),real_inner_comm (V x)]
  simp only [r,total,Pi.add_apply]
  ring

theorem traction_smooth (op : IsOpen Ω) (v : ContDiff ℝ 1 V)
    (a : tsupport V ⊆ Ω) (g : ContDiffOn ℝ 1 G Ω) (q : ContDiffOn ℝ 1 Q Ω) :
    ContDiff ℝ 1 (traction V G Q) ∧ tsupport (traction V G Q) ⊆ tsupport V := by
  have s : tsupport (traction V G Q) ⊆ tsupport V := by
    apply closure_mono
    intro y m n
    exact m (by simp [traction,stress,show V y = 0 from n])
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,s⟩
  intro y
  by_cases m : y ∈ Ω
  · have cg := g.contDiffAt (op.mem_nhds m)
    have cq := q.contDiffAt (op.mem_nhds m)
    have cv := v.contDiffAt (x:=y)
    exact ((cg.inner ℝ cv).smul cg).sub ((((cg.inner ℝ cg).div_const (2:ℝ)).add cq).smul cv)
  exact (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun k => m (a (s k))))

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
