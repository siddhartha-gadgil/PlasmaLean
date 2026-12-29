/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressBulk

/-! # C¹ work fields recover the classical total pressure on a material face -/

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


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

variable {i : CurvedFace} {Ψ : Space ≃ₜ Space}

theorem tangency {V B Q n : Space} (h : ⟪B,n⟫ = 0) :
    ⟪cross (cross V B) Q,n⟫ = -⟪B,Q⟫*⟪V,n⟫ := by
  have a : ⟪cross (cross V B) Q,n⟫ = ⟪V,Q⟫*⟪B,n⟫ - ⟪B,Q⟫*⟪V,n⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [a,h,mul_zero,zero_sub,neg_mul]

def tangentFace (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B : Space → Space) :=
  ∀ z, ⟪B (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0

def traceP (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B : Space → Space) (A : Regular Q d)
    (μ τ : ℝ) := pressure B A.q A.div μ τ ∘ movedPoint Ψ i

theorem trace_work (r : RegularMove Ψ) (e : Extension D B Z)
    (j : range (movedPoint Ψ i) ⊆ closure D) (h : tangentFace Ψ i B)
    (A : Regular Q d) (μ τ : ℝ) {f : Label}
    (c : Audit.component Ψ i V = f) :
    movedFlux Ψ i (workField Z A.q A.div μ τ V) =
      -boundary Ψ i (traceP Ψ i B A μ τ) f := by
  subst f
  rw [boundary,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  rw [r.flux_eq,workField,e.eq (j (mem_range_self z)),inner_add_left,
    real_inner_smul_left,tangency (h z),real_inner_smul_left,real_inner_smul_left]
  simp only [traceP,Function.comp_apply,pressure,Audit.component]
  ring

theorem trace_cont (r : RegularMove Ψ) (s : WallPath.Side D B)
    (j : range (movedPoint Ψ i) ⊆ closure D) (A : Regular Q d) (μ τ : ℝ) :
    Continuous (traceP Ψ i B A μ τ) := by
  obtain ⟨Z,e⟩ := extend s
  have p : traceP Ψ i B A μ τ = pressure Z A.q A.div μ τ ∘ movedPoint Ψ i := by
    funext x
    simp only [traceP,Function.comp_apply,pressure,e.eq (j (mem_range_self x))]
  rw [p]
  refine Continuous.comp ?_ (r.point_smooth i).continuous
  unfold pressure
  exact (continuous_const.mul A.smooth.continuous).add
    (continuous_const.mul (e.smooth.continuous.inner A.magnetic.continuous))

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
