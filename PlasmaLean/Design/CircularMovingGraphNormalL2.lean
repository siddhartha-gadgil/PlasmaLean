/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalFlux

/-! # Square integrability of the recovered derivative up to the boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

variable (Q : AmbientShift) (T : Space) {A : Space → Space →L[ℝ] Space}

variable {φ g : Space → ℝ} {v w z : gradientSpace U}

variable {K : Set Space} (cp : IsCompact K)

/-- Local bounded coefficients preserve the L² estimate on every compact window. -/
theorem row_mem {Z : Space → Space} (cp : IsCompact K) (c : Continuous Z)
    (v : gradientSpace U) :
    MemLp (fun x => ⟪Z x,v.val x⟫) 2 (volume.restrict (U ∩ K)) := by
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  have m := (Lp.memLp v.val).mono_measure
    (Measure.restrict_mono_set volume (inter_subset_left (s := U) (t := K)))
  refine MemLp.of_le_mul (c := C) m
    (c.aestronglyMeasurable.inner m.aestronglyMeasurable) ?_
  have a : ∀ᵐ x ∂volume.restrict (U ∩ K), x ∈ K :=
    ae_mono (Measure.restrict_mono_set volume inter_subset_right)
      (ae_restrict_mem cp.measurableSet)
  filter_upwards [a] with x hx
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b x hx) (norm_nonneg _))

include cp

/-- Angular scalar derivatives are L² up to the boundary on any compact window. -/
theorem scalarRate_mem {Z : Space → Space} (c : ContDiff ℝ 1 Z) (v w : gradientSpace U) :
    MemLp (P.scalarRate Z v w) 2 (volume.restrict (U ∩ K)) :=
  (row_mem cp (P.transportTest_cont c) v).add (row_mem cp c.continuous w)

/-- The normal flux derivative belongs locally to L², including at the boundary. -/
theorem fluxRate_mem (ca : ContDiff ℝ 1 A) (cg : Continuous g)
    (v w z : gradientSpace U) :
    MemLp (P.fluxRate Q T A g v w z) 2 (volume.restrict (U ∩ K)) := by
  have cd : ContDiff ℝ 2 (P.frameVolume Q T) := (P.frameVolume_regular Q T).of_le (by simp)
  have da : ContDiff ℝ 1 (dualRow A (fun y => cross (Q.generator y) T)) :=
    dualRow_regular ca
      ((crossBilinear.contDiff.comp (Q.generator_regular.of_le (by simp))).clm_apply contDiff_const)
  have db : ContDiff ℝ 1 (dualRow A (fun y => cross T (P.generator y))) :=
    dualRow_regular ca
      ((crossBilinear.contDiff.comp contDiff_const).clm_apply (P.generator_regular.of_le (by simp)))
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr cp.measure_lt_top.ne
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn (cd.continuous.mul cg).continuousOn
  have m : MemLp (P.frameVolume Q T * g) 2 (volume.restrict (U ∩ K)) := by
    apply MemLp.mono_measure (Measure.restrict_mono_set volume inter_subset_right)
    exact MemLp.of_bound (cd.continuous.mul cg).aestronglyMeasurable C
      ((ae_restrict_mem cp.measurableSet).mono b)
  exact ((m.add (row_mem cp (dualRow_regular ca (gradient_test cd).1).continuous v)).sub
    (P.scalarRate_mem cp da v w)).sub (Q.scalarRate_mem cp db v z)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
