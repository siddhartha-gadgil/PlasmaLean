/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSurface

/-! # Transport of surface measure and the signed Gauss formula -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}
  {b : Surface O}

/-- Surface measure counts the parametrized torus exactly once over
the angular cell, with the physical area Jacobian. -/
def areaMeasure (b : Surface O) : Measure Space :=
  (cellMeasure.withDensity (fun q => ENNReal.ofReal (b.jac q))).map b.F

instance areaFinite (b : Surface O) : IsFiniteMeasure (areaMeasure b) := by
  constructor
  rw [areaMeasure,Measure.map_apply b.cf.measurable MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_eq_of_lt _ b.ij.hasFiniteIntegral
  apply lintegral_congr
  intro q
  rw [Real.eNorm_eq_ofReal_abs,abs_of_pos (b.positive q)]

theorem area_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (m : AEStronglyMeasurable f (areaMeasure b)) :
    ∫ x, f x ∂areaMeasure b = ∫ q, b.jac q • f (b.F q) ∂cellMeasure := by
  rw [areaMeasure,integral_map b.cf.measurable.aemeasurable m,
    integral_withDensity_eq_integral_toReal_smul₀ b.ij.aemeasurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with q
  rw [ENNReal.toReal_ofReal (b.positive q).le]

theorem Level.support (a : Level b d) : ∀ᵐ x ∂areaMeasure b, x ∈ frontier O := by
  apply (ae_map_iff b.cf.measurable.aemeasurable
    (p:=fun x => x ∈ frontier O) isClosed_frontier.measurableSet).mpr
  exact Eventually.of_forall fun q => by rw [a.front]; exact mem_range_self q

theorem Level.gauss (a : Level b d) {f : Space → ℝ} (c : ContDiff ℝ 1 f) (v : Space) :
    ∫ y in O, fderiv ℝ f y v =
      -(∫ y, ⟪gradient d y,v⟫ * f y ∂areaMeasure b) := by
  have t : Continuous (fun y => ⟪gradient d y,v⟫ * f y) := by
    simp only [inner_gradient_left]
    exact ((a.smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul c.continuous
  rw [b.gauss f c v,area_integral t.aestronglyMeasurable]
  simp only [a.normal,smul_eq_mul]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
