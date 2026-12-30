/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFMirror

/-! # L² extensions on a reflected half-space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

theorem off_plane : ∀ᵐ x : Space, x 2 ≠ 0 := by
  rw [ae_iff]
  simpa using plane_null

theorem mirror_out : MeasurePreserving mirror (volume.restrict H) (volume.restrict Hᶜ) := by
  have h := mirror.measurePreserving.restrict_preimage open_H.measurableSet.compl
  rw [show volume.restrict (mirror ⁻¹' Hᶜ) = volume.restrict H from
    Measure.restrict_congr_set (by
      filter_upwards [off_plane] with x hx
      change (¬ 0 < mirror x 2) ↔ (0 < x 2)
      rw [mirror_axis]
      grind)] at h
  exact h

theorem mirror_in : MeasurePreserving mirror (volume.restrict Hᶜ) (volume.restrict H) := by
  have h := mirror.measurePreserving.restrict_preimage open_H.measurableSet
  rw [show volume.restrict (mirror ⁻¹' H) = volume.restrict Hᶜ from
    Measure.restrict_congr_set (by
      filter_upwards [off_plane] with x hx
      change (0 < mirror x 2) ↔ (¬ 0 < x 2)
      rw [mirror_axis]
      grind)] at h
  exact h

theorem pair_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (p : (∫ x in H, f x) = 0) (n : (∫ x in H, f (mirror x)) = 0) :
    (∫ x, f x) = 0 := by
  by_cases h : Integrable f
  · rw [← integral_add_compl open_H.measurableSet h,← mirror_out.integral_comp mirror_emb,
      p,n,zero_add]
  · exact integral_undef h

def flip (u : Space → Space) (x : Space) :=
  if 0 ≤ x 2 then u x else mirror (u (mirror x))

def even (u : Space → ℝ) (x : Space) :=
  if 0 ≤ x 2 then u x else u (mirror x)

variable {x : Space} {d : Space → ℝ} {u : Space → Space}

theorem flip_in (h : x ∈ H) (u : Space → Space) : flip u x = u x :=
  ite_eq_left (le_of_lt h)

theorem flip_out (h : x ∈ H) (u : Space → Space) :
    flip u (mirror x) = mirror (u x) := by
  have p : 0 < x 2 := h
  simp [flip,not_le.mpr p]

theorem even_in (h : x ∈ H) (d : Space → ℝ) : even d x = d x :=
  ite_eq_left (le_of_lt h)

theorem even_out (h : x ∈ H) (d : Space → ℝ) : even d (mirror x) = d x := by
  have p : 0 < x 2 := h
  simp [even,not_le.mpr p]

theorem even_mem (m : MemLp d 2 (volume.restrict H)) : MemLp (even d) 2 volume := by
  rw [← Measure.restrict_add_restrict_compl open_H.measurableSet (μ := volume)]
  refine MemLp.add_measure (m.ae_eq ?_) ((m.comp_measurePreserving mirror_in).ae_eq ?_)
  · filter_upwards [ae_restrict_mem open_H.measurableSet] with x h
    exact (even_in h d).symm
  · filter_upwards [ae_restrict_mem open_H.measurableSet.compl,ae_restrict_of_ae off_plane]
      with x h hx
    have p : x 2 < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    simp [even,not_le.mpr p]

theorem flip_mem (m : MemLp u 2 (volume.restrict H)) : MemLp (flip u) 2 volume := by
  rw [← Measure.restrict_add_restrict_compl open_H.measurableSet (μ := volume)]
  have a := (m.comp_measurePreserving mirror_in).continuousLinearMap_comp
    mirror.toContinuousLinearEquiv.toContinuousLinearMap
  refine MemLp.add_measure (m.ae_eq ?_) (a.ae_eq ?_)
  · filter_upwards [ae_restrict_mem open_H.measurableSet] with x h
    exact (flip_in h u).symm
  · filter_upwards [ae_restrict_mem open_H.measurableSet.compl,ae_restrict_of_ae off_plane]
      with x h hx
    have p : x 2 < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    exact (ite_eq_right (not_le.mpr p)).symm

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
