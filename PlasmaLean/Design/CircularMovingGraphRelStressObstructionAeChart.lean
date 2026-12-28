/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeNull

/-! # A local signed coordinate along the actual outer edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum

/-- The first component of the inverse normal tube is a defining
function. Nonvanishing of its derivative follows from the left inverse. -/
theorem face_coordinate (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (q : Plane) :
    let z := i.toTestFace.map q
    ∃ f : Space → ℝ, DifferentiableAt ℝ f z ∧ f z = 0 ∧ fderiv ℝ f z ≠ 0 ∧
      ∀ᶠ x in 𝓝 z, x ∈ closure (core i.R i.z) ↔ f x ≤ 0 := by
  intro z
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have b : i.tube (0,q) = z := by simp [z,CurvedFace.tube,CurvedFace.ray]
  have a : D z = (0,q) := by rw [← b]; exact left.self_of_nhds
  let f (x : Space) := (D x).1
  have h : DifferentiableAt ℝ f z := an.differentiableAt.fst
  refine ⟨f,h,by simp [f,a],?_,?_⟩
  · have e : f ∘ i.tube =ᶠ[𝓝 ((0:ℝ),q)] Prod.fst :=
      left.mono fun _ hi => congrArg Prod.fst hi
    have v : DifferentiableAt ℝ i.tube (0,q) :=
      (i.tube_analytic i.normal_analytic _ trivial).differentiableAt
    have j : DifferentiableAt ℝ f (i.tube (0,q)) := by rw [b]; exact h
    intro w
    have y := e.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp _ j v,b,w,(hasFDerivAt_fst (𝕜:=ℝ)).fderiv] at y
    have k := DFunLike.congr_fun y ((1:ℝ),(0:Plane))
    simp at k
  have u : Tendsto D (𝓝 z) (𝓝 ((0:ℝ),q)) := by
    rw [← a]
    exact an.continuousAt
  filter_upwards [u.eventually (tube_sides i oi q),right] with x w hx
  have e := w.2
  rw [hx,interior_compl,mem_compl_iff] at e
  exact not_iff_not.mp (by rw [not_le]; exact e)

/-- A smooth change of variables with smooth inverse preserves a
noncritical signed coordinate and its chosen inside. -/
theorem change_coordinate {D : Set Space} {z : Space} (e : Space ≃ₜ Space)
    (c : Differentiable ℝ e) (m : Differentiable ℝ e.symm)
    {f : Space → ℝ} (h : DifferentiableAt ℝ f z) (b : f z = 0) (n : fderiv ℝ f z ≠ 0)
    (u : ∀ᶠ x in 𝓝 z, x ∈ D ↔ f x ≤ 0) :
    ∃ g : Space → ℝ, DifferentiableAt ℝ g (e z) ∧ g (e z) = 0 ∧ fderiv ℝ g (e z) ≠ 0 ∧
      ∀ᶠ x in 𝓝 (e z), x ∈ e '' D ↔ g x ≤ 0 := by
  let g := f ∘ e.symm
  have d : DifferentiableAt ℝ g (e z) := (show DifferentiableAt ℝ f (e.symm (e z)) by
    simpa using h).comp _ (m _)
  refine ⟨g,d,by simpa [g] using b,?_,?_⟩
  · intro q
    have a : g ∘ e = f := by ext x; simp [g]
    apply n
    rw [← a,fderiv_comp _ d (c z),q]
    simp
  have t : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by simpa using e.symm.continuous.tendsto (e z)
  rw [e.image_eq_preimage_symm]
  exact t.eventually u

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
