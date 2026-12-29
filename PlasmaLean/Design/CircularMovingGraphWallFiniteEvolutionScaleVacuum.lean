/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleChart

/-! # Transported fluxes and variational Maxwell under spatial dilation -/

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

namespace Scale


variable {L : ℝ} (pl : 0 < L) {D W : Set Space} {Φ : Space ≃ₜ Space}
    {R : ℝ → Space ≃ₜ Space} {t : ℝ} {B Y : Space → Space}

include pl

theorem paired_integral (md : MeasurableSet D) (Y A : Space → Space) :
    (∫ x in Dilation.back L ⁻¹' D, ⟪(Y ∘ Dilation.back L) x,A x⟫) =
      L^3 * ∫ x in D, ⟪Y x,(A ∘ fun z => L • z) x⟫ := by
  rw [← Dilation.pull_volume pl md]
  simp [Dilation.back,smul_inv_smul₀ pl.ne']

theorem null (md : MeasurableSet D) (h : NullFlux D Y) :
    NullFlux (Dilation.back L ⁻¹' D) (Y ∘ Dilation.back L) := by
  refine ⟨Dilation.memLp_back pl md h.mem,?_⟩
  intro A c
  rw [paired_integral pl md,h.test _ (Dilation.closed_scale pl c),mul_zero]

theorem unscale_null (md : MeasurableSet D) (h : NullFlux (Dilation.back L ⁻¹' D) Y) :
    NullFlux D (Y ∘ fun z => L • z) := by
  have k : Measurable (Dilation.back L) := by unfold Dilation.back; fun_prop
  have g := null (inv_pos.mpr pl) (md.preimage k) h
  rw [Dilation.scale_preimage pl] at g
  have e : Dilation.back L⁻¹ = (fun z => L • z) := by funext z; rw [Dilation.back,inv_inv]
  rwa [e] at g

omit pl in
theorem region_measurable (Φ : Space ≃ₜ Space) (md : MeasurableSet D) :
    MeasurableSet (Φ '' D) := by
  rw [Φ.image_eq_preimage_symm]
  exact md.preimage Φ.symm.continuous.measurable

/-- All closed test moments are transported, including the nontrivial
periods of the moving multiply connected domain. -/
theorem allowed (md : MeasurableSet D) (h : Allowed D Φ B Y) :
    Allowed (Dilation.back L ⁻¹' D) (conjugate pl Φ) (B ∘ Dilation.back L)
      (Y ∘ Dilation.back L) := by
  have q := region_measurable Φ md
  rw [Allowed,image]
  refine ⟨Dilation.memLp_back pl q h.1,?_⟩
  intro A c
  dsimp only
  rw [show pushField (conjugate pl Φ) (B ∘ Dilation.back L) =
    pushField Φ B ∘ Dilation.back L from funext (push_eq pl Φ B)]
  rw [paired_integral pl q,paired_integral pl q,h.2 _ (Dilation.closed_scale pl c)]

/-- The orthogonality equation is valid for every scaled zero-flux
field, by pulling the test back through the inverse dilation. -/
theorem vacuum (md : MeasurableSet D) (h : Gap.Static D B Φ Y) :
    Gap.Static (Dilation.back L ⁻¹' D) (B ∘ Dilation.back L) (conjugate pl Φ)
      (Y ∘ Dilation.back L) := by
  refine ⟨allowed pl md h.flux,?_⟩
  rw [image]
  intro X k
  have q := region_measurable Φ md
  rw [paired_integral pl q,h.orth _ (unscale_null pl q k),mul_zero]

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
