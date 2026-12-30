/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatChart

/-! # Sharp area and volume bound for a single, possibly folded chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Forms Contract
namespace CrossingSize
namespace Shape
open MeasureTheory.Measure

variable {X : Gross.Angle → Space} {D : Set Space}

theorem surface (c : ContDiff ℝ 2 X) :
    μHE[2] (X '' angularCell) ≤ ENNReal.ofReal (Gross.area X) := by
  have k : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  let q := unwrap ⁻¹' angularCell
  have t : q = wrap '' angularCell := by
    ext z
    constructor
    · exact fun h => ⟨unwrap z,h,wrap_unwrap z⟩
    rintro ⟨a,h,rfl⟩
    exact h
  have kp : IsCompact q := t.symm ▸ k.image wrap_cont
  have h := chart_bound kp (c.comp unwrap.contDiff)
  have a : (X ∘ unwrap) '' q = X '' angularCell := by
    rw [image_comp, image_preimage_eq _ (show Function.Surjective unwrap from
      fun a => ⟨wrap a,unwrap_wrap a⟩)]
  rw [a] at h
  have eq : (fun z => factor 0 (fderiv ℝ (X ∘ unwrap) z)) =
      fun z => ‖Gross.normal X (unwrap z)‖ := by
    ext z
    rw [fderiv_comp z (c.differentiable (by norm_num) _) unwrap.differentiableAt,
      unwrap.fderiv,flat]
    rfl
  rw [eq] at h
  rw [area]
  have l : IntegrableOn (fun q => ‖Gross.normal X q‖) angularCell :=
    (Gross.normal_cont c).norm.continuousOn.integrableOn_compact k
  have p : Continuous (fun z => ‖Gross.normal X (unwrap z)‖) :=
    (Gross.normal_cont c).norm.comp unwrap.continuous
  rw [ofReal_integral_eq_lintegral_ofReal (p.continuousOn.integrableOn_compact kp)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)] at h
  rw [ofReal_integral_eq_lintegral_ofReal l (Filter.Eventually.of_forall fun _ => norm_nonneg _),
    ← preserving.setLIntegral_comp_preimage k.measurableSet
      ((Gross.normal_cont c).norm.measurable.ennreal_ofReal)]
  exact h

/-- The surface may have seams, folds and redundant covers. The enclosure
may have any topology. A sphere gives the sharp numerical constant. -/
theorem isoperimetric (c : ContDiff ℝ 2 X) (k : Bornology.IsBounded D)
    (m : frontier D ⊆ X '' angularCell) :
    36 * Real.pi * volume.real D ^ 2 ≤ Gross.area X ^ 3 := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  have h := TauCeti.finrank_pow_mul_volume_ball_mul_volume_pow_le_euclideanHausdorffMeasure_frontier_pow
    (E:=Space) (s:=D) (by rw [dim]; norm_num) k.measure_lt_top.ne
  rw [dim] at h
  have g : μHE[2] (frontier D) ≤ ENNReal.ofReal (Gross.area X) := (measure_mono m).trans (surface c)
  have b := h.trans (pow_le_pow_left₀ zero_le g 3)
  have u := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) b
  have n : 0 ≤ Gross.area X := integral_nonneg fun _ => norm_nonneg _
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal n,← measureReal_def,Gross.ball_volume _ zero_le_one] at u
  norm_num at u
  linarith only [u]

end Shape
end CrossingSize

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
