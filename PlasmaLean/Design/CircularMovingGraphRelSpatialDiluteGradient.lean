/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteControl

/-! # Tests of unit gradient on the dilated vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


variable {k : ℝ} {W : Set Space} {ψ : Space → ℝ}

/-- Keep the gradient fixed under the change of coordinates, so
the weak force uses the same bound on the test direction. -/
def compress (k : ℝ) (ψ : Space → ℝ) (z : Space) := k⁻¹ * ψ (k • z)

theorem compress_gradient (p : 0 < k) (c : ContDiff ℝ 1 ψ) (x : Space) :
    _root_.gradient (compress k ψ) x = _root_.gradient ψ (k • x) := by
  have h : fderiv ℝ (compress k ψ) x = _ :=
    (((c.differentiable one_ne_zero (k • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k)).const_smul k⁻¹).fderiv
  refine ext_inner_right ℝ (fun y => ?_)
  rw [inner_gradient_left,inner_gradient_left,h]
  simp [inv_mul_cancel_left₀ p.ne']

theorem compressor (p : 0 < k) (c : ContDiff ℝ 1 ψ) (h : HasCompactSupport ψ)
    (s : tsupport ψ ⊆ region k W) (b : ∀ z, ‖_root_.gradient ψ z‖ ≤ 1) :
    ContDiff ℝ 1 (compress k ψ) ∧ HasCompactSupport (compress k ψ) ∧
    tsupport (compress k ψ) ⊆ W ∧ ∀ z, ‖_root_.gradient (compress k ψ) z‖ ≤ 1 := by
  refine ⟨by unfold compress;fun_prop,?_,?_,fun z => (compress_gradient p c z).symm ▸ b _⟩
  · exact (h.comp_homeomorph (Homeomorph.smulOfNeZero k p.ne' : Space ≃ₜ Space)).mul_left
  have a : tsupport (compress k ψ) ⊆ (fun x : Space => k • x) ⁻¹' tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage (by fun_prop))
    intro x hx
    exact subset_tsupport ψ (fun i => hx (by simp [compress,i]))
  intro x hx
  have y : k⁻¹ • k • x ∈ W := s (a hx)
  rwa [inv_smul_smul₀ p.ne'] at y

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
