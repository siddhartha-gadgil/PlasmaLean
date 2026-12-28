/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialJacobi

/-! # Maxwell stress, adiabatic pressure and the first Piola stress -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

/-- Frobenius contraction of two endomorphisms, with the first argument
regarded as stress and the second as a velocity gradient. -/
def contract (S A : Space →L[ℝ] Space) :=
  TauCeti.traceCLM ℝ Space (S.adjoint.comp A)

/-- The Cauchy stress in magnetic units. Its pressure argument includes
the permeability and is the instantaneous pressure. -/
def cauchy (b : Space) (P : ℝ) : Space →L[ℝ] Space :=
  InnerProductSpace.rankOne ℝ b b - (‖b‖^2/2+P) • ContinuousLinearMap.id ℝ Space

/-- The first Piola stress corresponding to the current Cauchy stress
and a deformation gradient. -/
def piola (G S : Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  G.det • S.comp G.inverse.adjoint

theorem cauchy_apply (b : Space) (P : ℝ) (u : Space) :
    cauchy b P u = ⟪b,u⟫ • b - (‖b‖^2/2+P) • u := by
  simp [cauchy,InnerProductSpace.rankOne_apply]

theorem cauchy_symm (b : Space) (P : ℝ) : (cauchy b P).adjoint = cauchy b P := by
  simp [cauchy,InnerProductSpace.adjoint_rankOne]

theorem rank_trace (b : Space) (A : Space →L[ℝ] Space) :
    TauCeti.traceCLM ℝ Space ((InnerProductSpace.rankOne ℝ b b).comp A) = ⟪b,A b⟫ := by
  rw [TauCeti.traceCLM_apply,InnerProductSpace.rankOne_def]
  exact LinearMap.trace_smulRight ((innerSL ℝ b).toLinearMap.comp A.toLinearMap) b

theorem contract_cauchy (b : Space) (P : ℝ) (A : Space →L[ℝ] Space) :
    contract (cauchy b P) A = ⟪b,A b⟫ - (‖b‖^2/2+P)*divOp A := by
  rw [contract,cauchy_symm,cauchy,ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.id_comp,map_sub,
    rank_trace,map_smul,smul_eq_mul,trace_eq_div]

theorem contract_first (B V : Space → Space) (P : ℝ) (y : Space) :
    contract (cauchy (B y) P) (fderiv ℝ V y) = first V B P y := by
  rw [contract_cauchy,first,total,real_inner_self_eq_norm_sq,fieldDiv,real_inner_comm]

theorem contract_piola (G S A : Space →L[ℝ] Space) :
    contract (piola G S) A = G.det * contract S (A.comp G.inverse) := by
  unfold contract piola
  rw [map_smulₛₗ,starRingEnd_apply,star_trivial,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.smul_comp,map_smul,smul_eq_mul,
    ContinuousLinearMap.comp_assoc,trace_cycle G.inverse,ContinuousLinearMap.comp_assoc]

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
