/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativeFlux

/-! # Interior closedness survives the change of lift -/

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

namespace Audit
open FiniteLift WallVacuum

variable {B V X Y Z : Space → Space} {Φ χ : Space ≃ₜ Space} {D W K : Set Space}

/-- Smoothness near the closed cell together with closedness only on the cell. -/
def PlasmaTest (D : Set Space) (Y : Space → Space) : Prop :=
  (∃ Ω, IsOpen Ω ∧ closure D ⊆ Ω ∧ ContDiffOn ℝ 1 Y Ω) ∧ ∀ x ∈ D, fieldCurl Y x = 0

/-- A test belongs to the Hilbert space on any bounded cell. -/
theorem PlasmaTest.mem (h : PlasmaTest D Y) (cp : IsCompact (closure D)) :
    MemLp Y 2 (volume.restrict D) := by
  obtain ⟨Ω,_,sub,e⟩ := h.1
  exact (shell_mem cp (e.continuousOn.mono sub)).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

/-- Test the derivative of the transformed one-form in two fixed directions. -/
theorem pull_pair (c : ContDiff ℝ 2 Φ) {x : Space}
    (h : ContDiffAt ℝ 1 Y (Φ x)) (u v : Space) :
    ⟪fderiv ℝ (fun z => (fderiv ℝ Φ z).adjoint (Y (Φ z))) x u,v⟫ =
      ⟪Y (Φ x),fderiv ℝ (fderiv ℝ Φ) x u v⟫ +
      ⟪fderiv ℝ Y (Φ x) (fderiv ℝ Φ x u),fderiv ℝ Φ x v⟫ := by
  let P := fun z => (fderiv ℝ Φ z).adjoint (Y (Φ z))
  have a : ContDiff ℝ 1 (fderiv ℝ Φ) := c.fderiv_right (by norm_num)
  have adj : ContDiff ℝ 1 (fun x => (fderiv ℝ Φ x).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Space) (F:=Space)).contDiff.comp a
  have b := h.comp x ((c.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt)
  have i : ContDiffAt ℝ 1 P x :=
    adj.contDiffAt.clm_apply b
  have e : (fun z => ⟪P z,v⟫) = fun z => ⟪(Y ∘ Φ) z,fderiv ℝ Φ z v⟫ := by
    funext z
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have eq := congrArg (fun f : Space → ℝ => fderiv ℝ f x u) e
  have j : DifferentiableAt ℝ (fun z => fderiv ℝ Φ z v) x :=
    (a.differentiable one_ne_zero x).clm_apply (differentiableAt_const v)
  rw [fderiv_inner_apply ℝ (i.differentiableAt one_ne_zero) (differentiableAt_const v),
    fderiv_inner_apply ℝ (b.differentiableAt one_ne_zero) j,
    fderiv_clm_apply (a.differentiable one_ne_zero x) (differentiableAt_const v),
    fderiv_comp x (h.differentiableAt one_ne_zero) (c.differentiable (by norm_num) x)] at eq
  simpa [P] using eq

/-- Hessian symmetry gives closedness on the actual plasma region, including
points where no closed extension outside the cell was imposed. -/
theorem PlasmaTest.pull (h : PlasmaTest (Φ '' D) Y) (c : ContDiff ℝ 2 Φ) :
    PlasmaTest D (fun x => (fderiv ℝ Φ x).adjoint (Y (Φ x))) := by
  obtain ⟨Ω,op,sub,a⟩ := h.1
  rw [← Φ.image_closure] at sub
  have b : ContDiff ℝ 1 (fderiv ℝ Φ) := c.fderiv_right (by norm_num)
  have adj : ContDiff ℝ 1 (fun x => (fderiv ℝ Φ x).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=Space) (F:=Space)).contDiff.comp b
  have k (x : Space) (hx : x ∈ Φ ⁻¹' Ω) := a.contDiffAt (op.mem_nhds hx)
  refine ⟨⟨Φ ⁻¹' Ω,op.preimage Φ.continuous,
    fun _ hx => sub (mem_image_of_mem Φ hx),?_⟩,?_⟩
  · intro x hx
    exact (adj.contDiffAt.clm_apply
      ((k x hx).comp x ((c.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt))).contDiffWithinAt
  intro x hx
  have e := k x (sub (mem_image_of_mem Φ (subset_closure hx)))
  have z := h.2 (Φ x) (mem_image_of_mem Φ hx)
  apply QSLinear.curlOp_eq_zero_of_symm
  intro u v
  rw [real_inner_comm _ u,pull_pair c e,pull_pair c e,
    c.contDiffAt.isSymmSndFDerivAt (by norm_num) u v,
    inner_apply_symm_of_curlOp_eq_zero z _ _]

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
