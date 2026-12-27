/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveResponse

/-! # Finite energy of the reference field on the active set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

theorem reference_support {C U L W : Set Space} {B : Space → Space}
    (h : Reference19 C W B) (hc : closure U ⊆ C) (hl : L ⊆ W) (cp : IsCompact L) :
    Reference19 (closure U) L B ∧ MemLp B 2 (volume.restrict (U ∩ L)) := by
  obtain ⟨Ω,op,sub,c⟩ := h
  have inc := (inter_subset_inter hc hl).trans sub
  refine ⟨⟨Ω,op,inc,c⟩,?_⟩
  have co : IsCompact (closure U ∩ L) := cp.inter_left isClosed_closure
  have ct := c.continuousOn.mono inc
  have m : MemLp B 2 (volume.restrict (closure U ∩ L)) :=
    (memLp_two_iff_integrable_sq_norm
      (ct.aestronglyMeasurable co.isClosed.measurableSet)).mpr
        ((ct.norm.pow 2).integrableOn_compact co)
  exact m.mono_measure (Measure.restrict_mono (inter_subset_inter subset_closure (Subset.refl L)) le_rfl)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
