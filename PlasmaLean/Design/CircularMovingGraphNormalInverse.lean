/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalProduct

/-! # Reconstruction of Cartesian weak derivatives on a collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff

variable {U K : Set Space} {v : gradientSpace U} {T : Space}

/-- Recover all Cartesian components from their contractions with three C²
vector fields which form a frame on the closed collar. -/
theorem invert_derivatives (mu : MeasurableSet U) (cp : IsCompact K)
    {X Y Z : Space → Space} (cx : ContDiff ℝ 2 X) (cy : ContDiff ℝ 2 Y)
    (cz : ContDiff ℝ 2 Z) (nz : ∀ x ∈ K, ⟪cross (X x) (Y x),Z x⟫ ≠ 0)
    (dx : EnergyDerivative U (fun x => ⟪X x,v.val x⟫) T)
    (dy : EnergyDerivative U (fun x => ⟪Y x,v.val x⟫) T)
    (dz : EnergyDerivative U (fun x => ⟪Z x,v.val x⟫) T)
    (e : Space) : EnergyDerivative (U ∩ K) (fun x => ⟪e,v.val x⟫) T := by
  let d := fun x => ⟪cross (X x) (Y x),Z x⟫
  have cd : ContDiff ℝ 2 d :=
    ((crossBilinear.contDiff.comp cx).clm_apply cy).inner ℝ cz
  let V := {x | d x ≠ 0}
  have op : IsOpen V := isOpen_ne_fun cd.continuous continuous_const
  have sub : K ⊆ V := fun x hx => nz x hx
  have ci : ContDiffOn ℝ 2 (fun x => (d x)⁻¹) V :=
    cd.contDiffOn.inv (fun _ hx => hx)
  obtain ⟨b,cb,_,eq⟩ := CurvedFace.cut_regular cp op sub le_rfl ci
  let a := fun x => b x * ⟪cross (Y x) (Z x),e⟫
  let r := fun x => b x * ⟪cross (Z x) (X x),e⟫
  let s := fun x => b x * ⟪cross (X x) (Y x),e⟫
  have ca : ContDiff ℝ 2 a := cb.mul
    (((crossBilinear.contDiff.comp cy).clm_apply cz).inner ℝ contDiff_const)
  have cr : ContDiff ℝ 2 r := cb.mul
    (((crossBilinear.contDiff.comp cz).clm_apply cx).inner ℝ contDiff_const)
  have cs : ContDiff ℝ 2 s := cb.mul
    (((crossBilinear.contDiff.comp cx).clm_apply cy).inner ℝ contDiff_const)
  have mx : WindowL2 U (fun x => ⟪X x,v.val x⟫) := fun _ ck => row_mem ck cx.continuous v
  have my : WindowL2 U (fun x => ⟪Y x,v.val x⟫) := fun _ ck => row_mem ck cy.continuous v
  have mz : WindowL2 U (fun x => ⟪Z x,v.val x⟫) := fun _ ck => row_mem ck cz.continuous v
  have d1 := (dx.mul mx ca).add (dy.mul my cr)
    (mx.mul ca.continuous) (my.mul cr.continuous)
  have d2 := d1.add (dz.mul mz cs) ((mx.mul ca.continuous).add (my.mul cr.continuous))
    (mz.mul cs.continuous)
  apply d2.restrict_eq mu inter_subset_left
  intro x hx
  have h := congrArg (fun z => ⟪z,v.val x⟫) (frame_decompose (X x) (Y x) (Z x) e)
  simp only [inner_add_left,real_inner_smul_left] at h
  simp only [Pi.add_apply,Pi.mul_apply,a,r,s,(eq x hx.2).self_of_nhds,mul_assoc,
    ← mul_add,← h]
  exact (inv_mul_cancel_left₀ (nz x hx.2) _).symm

/-- The conormal frame matrix is invertible whenever its normal quadratic form
is nonzero throughout the compact collar. -/
theorem invert_conormal (P Q : AmbientShift) (mu : MeasurableSet U) (cp : IsCompact K)
    {A : Space → Space →L[ℝ] Space} (ca : ContDiff ℝ 2 A)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,A x (P.angularNormal Q x)⟫ ≠ 0)
    (dx : EnergyDerivative U (fun x => ⟪P.generator x,v.val x⟫) T)
    (dy : EnergyDerivative U (fun x => ⟪Q.generator x,v.val x⟫) T)
    (dz : EnergyDerivative U (fun x => ⟪P.angularNormal Q x,A x (v.val x)⟫) T)
    (e : Space) : EnergyDerivative (U ∩ K) (fun x => ⟪e,v.val x⟫) T := by
  have cx : ContDiff ℝ 2 P.generator := P.generator_regular.of_le (by simp)
  have cy : ContDiff ℝ 2 Q.generator := Q.generator_regular.of_le (by simp)
  have cn : ContDiff ℝ 2 (P.angularNormal Q) :=
    (crossBilinear.contDiff.comp cx).clm_apply cy
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have cz : ContDiff ℝ 2 (dualRow A (P.angularNormal Q)) :=
    (adj.contDiff.comp ca).clm_apply cn
  refine invert_derivatives mu cp cx cy cz ?_ dx dy ?_ e
  · intro x hx
    rw [real_inner_comm,dualRow_pair]
    exact nz x hx
  · simp only [dualRow_pair]
    exact dz

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
