/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressTime

/-! # Cartesian rows of the linearized stress tensor -/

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


variable {D : Set Space} {B Q Y v : Space → Space} {d : Space → ℝ}
    {μ τ ρ : ℝ} {x : Space}

/-- The Eulerian pressure variation including the magnetic part.
Here τ is γ times the equilibrium pressure in plasma, zero in vacuum. -/
def pressure (B Q : Space → Space) (d : Space → ℝ) (μ τ : ℝ) (x : Space) : ℝ :=
  -τ * d x + μ⁻¹ * ⟪B x,Q x⟫

/-- Cartesian row of the tensor μ⁻¹ Q ⊗ B − P' Id. -/
def row (B Q : Space → Space) (d : Space → ℝ) (μ τ : ℝ) (i : Fin 3) (x : Space) : Space :=
  (μ⁻¹ * Q x i) • B x - pressure B Q d μ τ x • coordVec i

/-- Magnetic lower-order term μ⁻¹ (Q · ∇)B. -/
def body (B Q : Space → Space) (μ : ℝ) (x : Space) : Space :=
  μ⁻¹ • fderiv ℝ B x (Q x)

/-- Candidate distributional row divergence. The represented displacement w
is the negative of acceleration after time testing. -/
def source (B Q v : Space → Space) (μ ρ : ℝ) (x : Space) : Space :=
  -(body B Q μ x) - ρ • v x

/-- Row contraction with a Cartesian derivative matrix. -/
def pairing (T : Fin 3 → Space → Space) (Y : Space → Space) (x : Space) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ Y x (T j x) j

/-- Contraction in rank-one form. -/
theorem contraction :
    pairing (row B Q d μ τ) Y x =
      μ⁻¹ * ⟪Q x,fderiv ℝ Y x (B x)⟫ - pressure B Q d μ τ x * fieldDiv Y x := by
  simp only [pairing,row,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    fieldDiv,divOp,PiLp.inner_apply,Real.inner_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The full local identity. The equilibrium curl condition is used exactly
once, in moving the derivative of B to the other argument. -/
theorem local_green (s : WallPath.Side D B) (c : ContDiff ℝ 1 Y) (hx : x ∈ D) :
    pairing (row B Q d μ τ) Y x + ⟪source B Q v μ ρ x,Y x⟫ =
      μ⁻¹ * ⟪Q x,frozen Y B x⟫ + τ*⟪d x,fieldDiv Y x⟫ - ρ*⟪v x,Y x⟫ := by
  obtain ⟨_,_,h⟩ := background_bound s
  have t := WallPath.transport_eq (c.differentiable one_ne_zero x) (h x hx).1 (s.div x hx)
  have z := PlasmaLean.Forms.inner_apply_symm_of_curlOp_eq_zero (s.curl x hx) (Q x) (Y x)
  rw [contraction,eq_sub_of_add_eq t.symm,WallPath.transport,source,body,pressure,inner_sub_left,
    inner_neg_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,z,real_inner_comm (B x),real_inner_comm (fderiv ℝ B x (Y x)),
    Real.inner_apply]
  ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
