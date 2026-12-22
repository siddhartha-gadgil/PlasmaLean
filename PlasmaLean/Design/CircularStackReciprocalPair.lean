/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalDipole

/-! # Corrected dipole responses by exterior reciprocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

namespace Correction

variable {i : CurvedFace} {μ : ℝ} {y u v : Space} (c : Correction i μ y u v)

theorem pair (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z))) (a : HarmonicSide (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ)) :
    cell (flux i a.Y * c.potential) =
      cell (flux i a.Y * (dipolePotential μ y u v ∘ i.toTestFace.map)) -
      cell ((a.u ∘ i.toTestFace.map) * flux i (dipole μ y u v)) := by
  have recip := reciprocal_on i out axis cp a c.b ma c.finite
  rw [c.neumann,mul_neg] at recip
  have neg (f : AnglePoint → ℝ) : cell (-f) = -cell f := by
    simp [cell,intervalIntegral.integral_neg]
  rw [neg] at recip
  have d : Continuous (dipolePotential μ y u v ∘ i.toTestFace.map) :=
    continuous_iff_continuousAt.mpr fun q =>
      (dipole_regular μ y u v (fun e => c.off ⟨q,e⟩)).continuousAt.comp
        (i.ak q trivial).continuousAt
  have cf := flux_cont i a.cy.continuous
  have ca : Continuous (flux i a.Y * (dipolePotential μ y u v ∘ i.toTestFace.map)) := cf.mul d
  have cb : Continuous (flux i a.Y * (c.b.u ∘ i.toTestFace.map)) :=
    cf.mul (c.b.cu.continuous.comp i.ak.continuous)
  rw [potential,mul_add,sub_eq_add_neg,recip,mul_comm (c.b.u ∘ i.toTestFace.map),
    cell_eq (ca.add cb),cell_eq ca,cell_eq cb]
  simp only [Pi.add_apply]
  exact integral_add (cell_integrable ca) (cell_integrable cb)

end Correction

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
