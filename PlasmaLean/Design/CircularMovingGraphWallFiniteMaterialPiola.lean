/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialStress

/-! # Material virtual work in first Piola form -/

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

/-- Eulerian Cauchy stress at the current density. -/
def stressAt (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p γ t : ℝ) (y : Space) :=
  cauchy (pushField (R t) B y) (μ*p*(density (R t) y)^γ)

/-- First Piola stress on the reference volume. -/
def piolaAt (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p γ t : ℝ) (x : Space) :=
  piola (F R t x) (stressAt B R μ p γ t (R t x))

/-- The reference test field W is the material pullback of the virtual
velocity. Its spatial derivative here is with respect to the reference cell. -/
def piolaWork (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ)
    (W : Space → Space) (x : Space) :=
  contract (piolaAt B R μ p γ t x) (fderiv ℝ W x) +
    μ*ρ*⟪W x,acceleration R t x⟫

theorem stress_image {x : Space} (j : 0 < J R t x) (B : Space → Space) (μ p γ : ℝ) :
    stressAt B R μ p γ t (R t x) =
      cauchy ((J R t x)⁻¹ • F R t x (B x)) (μ*p*(J R t x)^(-γ)) := by
  have q : 0 < (fderiv ℝ (R t) x).det := j
  rw [stressAt,pushField,density,(R t).symm_apply_apply,abs_of_pos q,
    Real.inv_rpow q.le,Real.rpow_neg j.le]
  rfl

private theorem piola_reduction (G A : Space →L[ℝ] Space) (b : Space)
    (inv : G.IsInvertible) {j : ℝ} (pj : 0 < j) (P : ℝ) :
    j * contract (cauchy (j⁻¹ • G b) P) (A.comp G.inverse) =
      ⟪G b,A b⟫/j - ‖G b‖^2*(j*divOp (A.comp G.inverse))/(2*j^2) -
      P*(j*divOp (A.comp G.inverse)) := by
  rw [contract_cauchy,map_smul,ContinuousLinearMap.comp_apply,inv.inverse_apply_self,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pj)]
  field_simp
  ring

theorem power_piola_point (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    {x : Space} (j : 0 < J R t x) (B : Space → Space) (μ p ρ γ : ℝ) :
    powerAt B R μ p ρ γ t x = piolaWork B R μ p ρ γ t (velocity R t) x := by
  have e : Jdot R t x = J R t x * divOp ((Fdot R t x).comp (F R t x).inverse) := by
    rw [Jdot_eq c j,trace_cycle,trace_eq_div]
  rw [powerAt,piolaWork,piolaAt,contract_piola,stress_image j,← Fdot_eq c,e]
  exact congrArg (· + μ*ρ*⟪velocity R t x,acceleration R t x⟫)
    (piola_reduction _ _ _ (invertible j) j _).symm

theorem power_piola (md : MeasurableSet D)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (B : Space → Space) (μ p ρ γ : ℝ) :
    power D B R μ p ρ γ t = ∫ x in D, piolaWork B R μ p ρ γ t (velocity R t) x :=
  setIntegral_congr_fun md fun _ hx => power_piola_point c (j _ (subset_closure hx)) B μ p ρ γ

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
