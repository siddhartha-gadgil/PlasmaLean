/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditMeridian
public import PlasmaLean.Design.CircularMovingGraphPiola
public import PlasmaLean.Design.CircularMovingGraphClosedSides

/-! # Pulling back the corrected one-sided vacuum fields -/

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

namespace Meridian

open scoped Classical

variable {Ψ : Space ≃ₜ Space} {F A : Space → Space} {Ω D : Set Space}

/-- Extend only the C¹ representative, then pull the one-form back.
Continuity gives zero curl up to the boundary, including both traces
of the open shell. -/
theorem pull (r : RegularMove Ψ) (cp : IsCompact (closure D))
    (sub : closure (Ψ '' D) ⊆ Ω) (vac : SideVacuum Ω (Ψ '' D) F) :
    ∃ A : Space → Space, ContDiff ℝ 1 A ∧
      (∀ x ∈ closure D, fieldCurl A x = 0) ∧ EqOn A (covector Ψ F) (closure D) := by
  rw [← Ψ.image_closure] at sub
  obtain ⟨G,cg,_,eq⟩ := CurvedFace.cut_regular (cp.image Ψ.continuous) vac.isOpen sub
    (by norm_num) vac.contDiffOn
  have c : ContDiff ℝ 1 (covector Ψ G) :=
    covector_smooth (n := 1) (r.smooth.of_le (by norm_num)) cg
  refine ⟨_,c,?_,?_⟩
  · have ct : Continuous (fieldCurl (covector Ψ G)) := by
      have da := c.continuous_fderiv one_ne_zero
      unfold fieldCurl curlOp
      fun_prop
    apply closure_minimal _ (isClosed_eq ct continuous_const)
    intro x hx
    have g := eq (Ψ x) (mem_image_of_mem Ψ (subset_closure hx))
    change fieldCurl (covector Ψ G) x = 0
    have z : fieldCurl G (Ψ x) = 0 := by
      rw [fieldCurl,g.fderiv_eq]
      exact vac.curl_eq_zero _ (mem_image_of_mem Ψ hx)
    rw [curl_covector (r.smooth.of_le (by norm_num)) cg x (r.invert x),z,map_zero,smul_zero]
  · intro x hx
    rw [covector,covector,(eq _ (mem_image_of_mem Ψ hx)).self_of_nhds]

theorem read (r : RegularMove Ψ) (i : CurvedFace)
    (a : EqOn A (covector Ψ F) (range i.toTestFace.map)) (φ : ℝ) :
    Stress.meridional i.toTestFace.map A φ = Stress.meridional (movedPoint Ψ i) F φ := by
  unfold Stress.meridional
  apply intervalIntegral.integral_congr
  intro θ _
  have m : movedPoint Ψ i = Ψ ∘ i.toTestFace.map := rfl
  dsimp only
  erw [m,a (mem_range_self (θ,φ)),covector,ContinuousLinearMap.adjoint_inner_left,
    fderiv_comp _ (r.smooth.differentiable (by norm_num) _) ((i.ak _ trivial).differentiableAt)]
  rfl

end Meridian

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
