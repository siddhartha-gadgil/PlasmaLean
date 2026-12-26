/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSheetDivergence

/-! # Gauss law for nested cores with an inward unit normal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical
open CurvedFace Design.RationalStellarator

theorem shell_gauss (j i : CurvedFace)
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (cj : IsCompact (closure (core j.R j.z))) (ci : IsCompact (closure (core i.R i.z)))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    {Y : Space → Space} (c : ContDiff ℝ 1 Y) :
    (∫ x in core i.R i.z \ core j.R j.z, fieldDiv Y x) =
      (∫ q, flux j Y q ∂cellMeasure) - ∫ q, flux i Y q ∂cellMeasure := by
  have op : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have integ : IntegrableOn (fieldDiv Y) (core i.R i.z) :=
    ((continuous_fieldDiv c).continuousOn.integrableOn_compact ci).mono_set subset_closure
  have inc := subset_closure.trans nest
  rw [setIntegral_sdiff op.measurableSet integ inc,
    core_gauss i oi (inc axis) ci c,core_gauss j oj axis cj c]
  ring

end PlasmaLean.Circular.CoilControl.SmoothBoundary
