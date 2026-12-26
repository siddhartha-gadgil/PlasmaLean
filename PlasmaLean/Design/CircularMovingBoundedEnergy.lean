/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetryPair

/-! # Green energy for the core and the bounded shell

The face normals point into their respective cores. The normal on the inner
face thus agrees with the outward shell normal.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace

variable {D : Set Space}

theorem green_flux (i : CurvedFace) (a b : HarmonicSide D) :
    (∫ q, flux i (a.u • b.Y) q ∂cellMeasure) = greenTrace i a b := by
  have c : Continuous ((a.u ∘ i.toTestFace.map) * flux i b.Y) :=
    (a.cu.continuous.comp i.ak.continuous).mul (flux_cont i b.cy.continuous)
  rw [greenTrace,cell_eq c]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Pi.mul_apply,Function.comp_apply,
    show (a.u • b.Y) (i.toTestFace.map q) = a.u (i.toTestFace.map q) • b.Y (i.toTestFace.map q) from rfl,
    real_inner_smul_left]
  ring

theorem green_volume {U : Set Space} (meas : MeasurableSet U) (sub : U ⊆ D)
    (a b : HarmonicSide D) :
    (∫ x in U, fieldDiv (a.u • b.Y) x) = ∫ x in U, ⟪a.Y x,b.Y x⟫ := by
  apply setIntegral_congr_fun meas
  intro x hx
  change fieldDiv (fun y => a.u y • b.Y y) x = _
  rw [fieldDiv_smul (a.cu.differentiable one_ne_zero x)
    (b.cy.differentiable one_ne_zero x),b.harm x (sub hx),mul_zero,add_zero,
    QSRank.along,a.grad x (sub hx)]

theorem core_energy (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (a b : HarmonicSide (closure (core i.R i.z))) :
    (∫ x in core i.R i.z, ⟪a.Y x,b.Y x⟫) = -greenTrace i a b := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  rw [← green_volume op.measurableSet subset_closure a b,
    core_gauss i oi axis ci (show ContDiff ℝ 1 (a.u • b.Y) from a.cu.smul b.cy),green_flux]

theorem shell_energy (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a b : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)) :
    (∫ x in core o.R o.z \ core i.R i.z, ⟪a.Y x,b.Y x⟫) =
      greenTrace i a b - greenTrace o a b := by
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have sub : core o.R o.z \ core i.R i.z ⊆ closure (core o.R o.z) \ core i.R i.z :=
    fun _ hx => ⟨subset_closure hx.1,hx.2⟩
  rw [← green_volume ((op o).measurableSet.diff (op i).measurableSet) sub a b,
    shell_gauss i o oi oo ci co axis nest
      (show ContDiff ℝ 1 (a.u • b.Y) from a.cu.smul b.cy),green_flux,green_flux]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
