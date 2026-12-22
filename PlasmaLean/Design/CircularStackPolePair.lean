/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackPoleBoundary

/-! # The corrected dipole pairing evaluates a directional derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

def Represents (i : CurvedFace) (a : HarmonicSide (core i.R i.z)ᶜ) (M : ℝ) : Prop :=
  EqOn (fun y =>
    cell ((a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-y))) -
    cell (((fun x => 1 / ‖x-y‖) ∘ i.toTestFace.map) * flux i a.Y))
    (fun y => -M * a.u y) (closure (core i.R i.z))ᶜ

theorem Represents.bare {i : CurvedFace} {a : HarmonicSide (core i.R i.z)ᶜ} {M : ℝ}
    (h : Represents i a M) {y : Space} (hy : y ∈ (closure (core i.R i.z))ᶜ)
    (off : y ∉ range i.toTestFace.map) (μ : ℝ) (u v : Space) :
    cell (flux i a.Y * (dipolePotential μ y u v ∘ i.toTestFace.map)) -
      cell ((a.u ∘ i.toTestFace.map) * flux i (dipole μ y u v)) =
    (-μ/4)*M*inner ℝ (a.Y y) (cross u v) := by
  have e : poleLine μ y u v 0 = y := by simp [poleLine]
  have der := pole_deriv μ y u v 0
  have da : HasFDerivAt a.u (fderiv ℝ a.u y) (poleLine μ y u v 0) := by
    rw [e]
    exact (a.cu.differentiable one_ne_zero y).hasFDerivAt
  have rhs := (da.comp_hasDerivAt (f := poleLine μ y u v) 0 der).const_mul (-M)
  have near := der.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds
    (show poleLine μ y u v 0 ∈ (closure (core i.R i.z))ᶜ by rw [e]; exact hy))
  have eq := (boundary_deriv i a μ y u v off).unique
    (rhs.congr_of_eventuallyEq (near.mono fun _ ht => h ht))
  rw [a.grad y (fun h => hy (subset_closure h)),poleDirection,real_inner_smul_right] at eq
  rw [mul_comm (flux i a.Y)]
  linear_combination -eq

theorem Correction.evaluate {i : CurvedFace} {μ : ℝ} {y u v : Space}
    (c : Correction i μ y u v) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    {M : ℝ} (h : Represents i a M) (hy : y ∈ (closure (core i.R i.z))ᶜ) :
    cell (flux i a.Y * c.potential) = (-μ/4)*M*inner ℝ (a.Y y) (cross u v) :=
  (c.pair out axis cp a ma).trans (h.bare hy c.off μ u v)

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
