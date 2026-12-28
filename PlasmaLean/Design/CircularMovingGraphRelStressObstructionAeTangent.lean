/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeChart

/-! # The one-sided tangent half-space for the released physical region -/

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

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {H : Space → Space} {W : Set Space}

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V G W Ψ C₁)

/-- Almost every ray is transverse. On such a ray a noncritical signed
coordinate decides the side at all sufficiently small positive scales. -/
theorem tangent {D : Set Space} {z : Space} {f : Space → ℝ}
    (h : DifferentiableAt ℝ f z) (b : f z = 0) (n : fderiv ℝ f z ≠ 0)
    (u : ∀ᶠ x in 𝓝 z, x ∈ D ↔ f x ≤ 0) :
    ∃ X : Space, X ≠ 0 ∧ ∀ᵐ y ∂volume, ∀ᶠ a : ℝ in 𝓝[>] 0,
      z + a • y ∈ D ↔ ⟪X,y⟫ ≤ 0 := by
  have j : gradient f z ≠ 0 := by
    intro e
    apply n
    ext y
    rw [← inner_gradient_left,e,inner_zero_left]
    rfl
  refine ⟨_,j,?_⟩
  filter_upwards [PlanarCap.nonzero_ae _ 0 j] with y hy
  rw [zero_add,inner_gradient_left] at hy
  let l (a : ℝ) := z + a • y
  have lz : l 0 = z := by simp [l]
  have d : HasDerivAt l y 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add z)
  have s := (show HasFDerivAt f (fderiv ℝ f z) (l 0) by rw [lz]; exact h.hasFDerivAt)
    |>.comp_hasDerivAt (0:ℝ) d
  have c := s.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  simp only [Function.comp_apply,zero_add,lz,b,sub_zero,smul_eq_mul] at c
  have e : Tendsto l (𝓝[>] 0) (𝓝 z) := by
    rw [← lz]
    exact d.continuousAt.continuousWithinAt
  have a := e.eventually u
  have p := eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi (0:ℝ))
  rcases lt_or_gt_of_ne hy with j|j
  · filter_upwards [a,p,c.eventually (gt_mem_nhds j)] with w i v q
    have g : f (l w) < 0 := by
      by_contra! x
      exact q.not_ge (mul_nonneg (inv_pos.mpr (mem_Ioi.mp v)).le x)
    rw [inner_gradient_left]
    exact iff_of_true (i.mpr g.le) j.le
  filter_upwards [a,p,c.eventually (lt_mem_nhds j)] with w i v q
  have g := (pos_of_mul_pos_right q (inv_pos.mpr (mem_Ioi.mp v)).le)
  rw [inner_gradient_left]
  exact iff_of_false (fun x => g.not_ge (i.mp x)) j.not_ge

include wall in
/-- The tangent conclusion holds at every outer boundary point of the
moved and physically dilated support. -/
theorem physical_tangent {d : ℝ} (p : 0 < d) {z : Space}
    (b : z ∈ frontier (Dilation.back d ⁻¹' closure (core v.S v.w))) :
    ∃ X : Space, X ≠ 0 ∧ ∀ᵐ y ∂volume, ∀ᶠ a : ℝ in 𝓝[>] 0,
      z + a • y ∈ Dilation.back d ⁻¹' closure (core v.S v.w) ↔ ⟪X,y⟫ ≤ 0 := by
  let g := (Homeomorph.smulOfNeZero d p.ne' : Space ≃ₜ Space)
  let e := Ψ.trans g
  have eq : Dilation.back d ⁻¹' closure (core v.S v.w) = e '' closure (core o.R o.z) := by
    rw [show e '' closure (core o.R o.z) = g '' (Ψ '' closure (core o.R o.z))
      by rw [← image_comp]; rfl,Ψ.image_closure,wall.outer,g.image_eq_preimage_symm]
    rfl
  rw [eq,← e.image_frontier] at b
  obtain ⟨y,k,rfl⟩ := b
  obtain ⟨q,rfl⟩ := frontier_core wall.ref.oo (frontier_closure_subset k)
  have c : Differentiable ℝ e := by
    change Differentiable ℝ (fun x => d • Ψ x)
    exact (wall.reg.smooth.differentiable (by norm_num)).const_smul d
  have m : Differentiable ℝ e.symm := by
    change Differentiable ℝ (fun x => Ψ.symm (d⁻¹ • x))
    exact (wall.reg.backward.differentiable (by norm_num)).comp (by fun_prop)
  obtain ⟨f,h,a,n,w⟩ := face_coordinate o wall.ref.oo q
  obtain ⟨_,j,y,l,u⟩ := change_coordinate e c m h a n w
  rw [eq]
  exact tangent j y l u

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
