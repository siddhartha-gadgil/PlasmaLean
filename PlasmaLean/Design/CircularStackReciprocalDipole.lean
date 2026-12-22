/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalBoundary

/-! # Scalar potential and correction for the normalized physical dipole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

def dipolePotential (μ : ℝ) (y u v x : Space) :=
  (-μ/4) * inner ℝ (inverseCube (x-y)) (cross u v)

theorem dipole_regular (μ : ℝ) (y u v : Space) {x : Space} (off : x ≠ y) :
    ContDiffAt ℝ 1 (dipolePotential μ y u v) x := by
  have c : ContDiffAt ℝ 1 inverseCube (x-y) :=
    (inverseCube_contDiffOn.contDiffAt
      (isOpen_ne.mem_nhds (sub_ne_zero.mpr off))).of_le (by simp)
  exact contDiffAt_const.mul ((c.comp x (contDiffAt_id.sub contDiffAt_const)).inner ℝ
    contDiffAt_const)

theorem dipole_gradient (μ : ℝ) (y u v : Space) {x : Space} (off : x ≠ y) (w : Space) :
    fderiv ℝ (dipolePotential μ y u v) x w = inner ℝ (dipole μ y u v x) w := by
  have d := (inverseCube_contDiffOn.contDiffAt
    (isOpen_ne.mem_nhds (sub_ne_zero.mpr off))).differentiableAt (by simp)
  have der := d.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  let f := inverseCube ∘ (fun z => id z - y)
  have df : DifferentiableAt ℝ f x := der.differentiableAt
  change fderiv ℝ (fun z => (-μ/4)*inner ℝ (f z) (cross u v)) x w = _
  rw [fderiv_const_mul (df.inner ℝ (differentiableAt_const _)),smul_apply,
    fderiv_inner_apply ℝ df (differentiableAt_const _) w,fderiv_const_apply,zero_apply,inner_zero_right,
    zero_add,dipole_value μ y u v off,real_inner_smul_left,smul_eq_mul]
  unfold f
  rw [der.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    fderiv_inverseCube_symm (sub_ne_zero.mpr off),real_inner_comm]

structure Correction (i : CurvedFace) (μ : ℝ) (y u v : Space) where
  off : y ∉ range i.toTestFace.map
  b : HarmonicSide (core i.R i.z)ᶜ
  finite : MemLp b.Y 2 (volume.restrict (core i.R i.z)ᶜ)
  neumann : flux i b.Y = -flux i (dipole μ y u v)

namespace Correction

variable {i : CurvedFace} {μ : ℝ} {y u v : Space} (c : Correction i μ y u v)

def potential := (dipolePotential μ y u v ∘ i.toTestFace.map) + (c.b.u ∘ i.toTestFace.map)

theorem regular : ContDiff ℝ 1 c.potential ∧ SmoothBoundary.Periodic c.potential := by
  refine ⟨?_,?_,?_⟩
  · have d : ContDiff ℝ 1 (dipolePotential μ y u v ∘ i.toTestFace.map) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        (dipole_regular μ y u v (fun e => c.off ⟨q,e⟩)).comp q (i.ak q trivial).contDiffAt
    exact d.add (c.b.cu.comp i.ak.contDiff)
  · intro x t
    have e : i.toTestFace.map (x+2*π,t) = i.toTestFace.map (x,t) := by
      simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,t)
    simp [potential,e]
  · intro x t
    have e : i.toTestFace.map (x,t+2*π) = i.toTestFace.map (x,t) := by
      simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,t)
    simp [potential,e]

theorem pull (q : AnglePoint) :
    torusForm (dipole μ y u v + c.b.Y) i.R i.z q = fderiv ℝ c.potential q := by
  have off : i.toTestFace.map q ≠ y := fun e => c.off ⟨q,e⟩
  have dd := (dipole_regular μ y u v off).differentiableAt one_ne_zero
  have db := c.b.cu.differentiable one_ne_zero (i.toTestFace.map q)
  have dk := (i.ak q trivial).differentiableAt
  have mem : i.toTestFace.map q ∈ (core i.R i.z)ᶜ := fun h =>
    disjoint_left.mp i.core_off h (mem_range_self _)
  unfold potential
  rw [fderiv_add (dd.comp q dk) (db.comp q dk),fderiv_comp q dd dk,fderiv_comp q db dk]
  apply ContinuousLinearMap.ext
  intro w
  change inner ℝ (dipole μ y u v (i.toTestFace.map q) + c.b.Y (i.toTestFace.map q))
    (fderiv ℝ i.toTestFace.map q w) = _
  rw [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,inner_add_left,
    dipole_gradient μ y u v off,c.b.grad _ mem]

end Correction

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
