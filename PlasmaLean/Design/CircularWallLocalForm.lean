/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumShellEndpoints
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # Local potentials of closed shell tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter Topology
open scoped RealInnerProductSpace

theorem ClosedTest.local_form {D : Set Space} {Y : Space → Space} (c : ClosedTest D Y)
    (x : Space) (hx : x ∈ D) :
    ∃ f : Space → ℝ, ∀ᶠ z in 𝓝 x, ∀ v : Space,
      fderiv ℝ f z v = inner ℝ (Y z) v ∧ DifferentiableAt ℝ f z := by
  obtain ⟨U,op,sub,cy,sym⟩ := c
  obtain ⟨r,pr,inc⟩ := Metric.isOpen_iff.mp op x (sub hx)
  let ω := fun z => innerSL ℝ (Y z)
  have d (z) (hz : z ∈ Metric.ball x r) :
      HasFDerivAt ω ((innerSL ℝ).comp (fderiv ℝ Y z)) z :=
    (innerSL ℝ).hasFDerivAt.comp z
      ((cy.contDiffAt (op.mem_nhds (inc hz))).differentiableAt one_ne_zero).hasFDerivAt
  have dw : DifferentiableOn ℝ ω (Metric.ball x r) :=
    fun z hz => (d z hz).differentiableAt.differentiableWithinAt
  have closed (z) (hz : z ∈ Metric.ball x r) (u v : Space) :
      fderiv ℝ ω z u v = fderiv ℝ ω z v u := by
    rw [(d z hz).fderiv]
    exact inner_apply_symm_of_curlOp_eq_zero (sym z (inc hz)) u v
  obtain ⟨f,hf⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball dw closed
  refine ⟨f,?_⟩
  filter_upwards [Metric.ball_mem_nhds x pr] with z hz v
  exact ⟨DFunLike.congr_fun (hf z hz).fderiv v,(hf z hz).differentiableAt⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
