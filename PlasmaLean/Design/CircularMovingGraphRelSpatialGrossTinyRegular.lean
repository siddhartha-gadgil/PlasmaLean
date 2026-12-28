/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossResize

/-! # The small translated cells are regular in the cut contract -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross

variable {d : ℝ} {A : Set Space}

theorem regular (a : Space) (pd : 0 < d) (reg : Regular A) :
    Regular (resize a d '' A) := by
  obtain ⟨C,pc,h⟩ := reg.layer
  let T := resize a d '' A
  let F := thickening 1 (frontier T)
  have m : IsOpen T := (resizeMap a pd).isOpenMap _ reg.op
  have b : Bornology.IsBounded T :=
    (reg.bd.isCompact_closure.image (resizeMap a pd).continuous).isBounded.subset
      (image_mono subset_closure)
  have q : volume F ≠ ⊤ := ((b.closure.subset frontier_subset_closure).thickening).measure_lt_top.ne
  have pf : 0 ≤ volume.real F := measureReal_nonneg
  refine ⟨m,b,d^2*C + volume.real F / d,by positivity,?_⟩
  intro t ht
  have pt := ht.1
  have z : thickening t (frontier T) ⊆ F := thickening_mono ht.2 _
  rw [← ENNReal.ofReal_toReal (measure_ne_top_of_subset z q)]
  apply ENNReal.ofReal_le_ofReal
  change volume.real (thickening t (frontier T)) ≤ _
  by_cases e : t ≤ d
  · have lt : t/d ∈ Ioc (0:ℝ) 1 := ⟨div_pos pt pd,(div_le_one pd).mpr e⟩
    have l := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h _ lt)
    rw [ENNReal.toReal_ofReal (mul_pos pc lt.1).le] at l
    unfold T
    rw [resize_frontier a pd,resize_layer a pd,resize_volume a pd isOpen_thickening.measurableSet]
    refine le_trans (mul_le_mul_of_nonneg_left l (pow_pos pd 3).le) ?_
    have eq : d^3 * (C * (t/d)) = d^2*C*t := by field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) pt.le
  refine (measureReal_mono z q).trans ?_
  rw [add_mul]
  exact le_add_of_nonneg_of_le (by positivity)
    ((div_mul_cancel₀ (volume.real F) pd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge e) (by positivity)))

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
