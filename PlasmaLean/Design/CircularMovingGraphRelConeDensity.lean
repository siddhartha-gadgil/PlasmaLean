/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeArea

/-! # Uniform squared-distance density bounds on surface charts -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry

/-- Upgrade bounds on intervals to domination on every measurable set. -/
theorem density {μ : Measure ℝ} [IsFiniteMeasure μ] {C : ℝ} (p : 0 ≤ C)
    (h : ∀ a b : ℝ, a ≤ b → μ.real (Ioc a b) ≤ C*(b-a)) :
    μ ≤ ENNReal.ofReal C • volume := by
  let f := fun x : ℝ => C*x - μ.real (Iic x)
  have eq : ∀ {a b : ℝ}, a ≤ b → f b - f a = C*(b-a) - μ.real (Ioc a b) := by
    intro a b hab
    have d : Ioc a b = Iic b \ Iic a := by ext x; simp [and_comm]
    rw [d,measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
    unfold f
    ring
  have m : Monotone f := fun a b hab => sub_nonneg.mp ((eq hab).symm ▸ sub_nonneg.mpr
    (h a b hab))
  have ct : ∀ x, ContinuousWithinAt f (Ici x) x := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h := fun y => f x + C*(y-x)) tendsto_const_nhds
    · simpa using ((show Continuous (fun y => f x + C*(y-x)) by fun_prop).continuousWithinAt
        (x := x) (s := Ici x)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with y hy using m hy
    filter_upwards [self_mem_nhdsWithin] with y hy
    linarith [eq (show x ≤ y from hy), measureReal_nonneg (μ := μ) (s := Ioc x y)]
  let g : StieltjesFunction ℝ := ⟨f,m,ct⟩
  have e : μ + g.measure = ENNReal.ofReal C • volume := by
    symm
    have : IsLocallyFiniteMeasure (ENNReal.ofReal C • (volume : Measure ℝ)) := by
      constructor
      intro x
      refine ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
      rw [smul_apply, smul_eq_mul,Real.volume_Icc]
      finiteness
    apply Measure.ext_of_Ioc
    intro a b hab
    symm
    rw [add_apply,g.measure_Ioc,smul_apply,Real.volume_Ioc,smul_eq_mul,
      ← ENNReal.ofReal_mul p,← ENNReal.ofReal_toReal (measure_ne_top μ (Ioc a b)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr (g.mono hab.le))]
    change ENNReal.ofReal (μ.real (Ioc a b) + (f b-f a)) = _
    rw [eq hab.le,add_sub_cancel]
  rw [← e]
  exact Measure.le_add_right le_rfl

/-- Squared distance from the observation point, with surface-area weighting. -/
def squared (F : Plane → Space) (X : Space) : Measure ℝ :=
  (cellMeasure.withDensity (fun z => ENNReal.ofReal (faceJac F z))).map
    (fun z => ‖F z-X‖^2)

theorem squared_apply {F : Plane → Space} (c : ContDiff ℝ 2 F) (X : Space) (a b : ℝ) :
    squared F X (Ioc a b) =
      ENNReal.ofReal (∫ z in band F X a b, faceJac F z ∂cellMeasure) := by
  have cf := c.continuous
  have m : Measurable (fun z => ‖F z-X‖^2) := by fun_prop
  rw [squared, Measure.map_apply m measurableSet_Ioc,
    withDensity_apply _ (m measurableSet_Ioc),
    ofReal_integral_eq_lintegral_ofReal (cell_integrable (continuous_area c)).integrableOn
      (Eventually.of_forall (fun z => Real.sqrt_nonneg _))]
  rfl

theorem squared_finite {F : Plane → Space} (c : ContDiff ℝ 2 F) (X : Space) :
    IsFiniteMeasure (squared F X) := by
  have : IsFiniteMeasure (cellMeasure.withDensity (fun z => ENNReal.ofReal (faceJac F z))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (cell_integrable (continuous_area c))
        (Eventually.of_forall (fun z => Real.sqrt_nonneg _))]
    exact ENNReal.ofReal_lt_top
  unfold squared
  infer_instance

theorem AreaDensity.dominate {F : Plane → Space} {S : ℝ}
    (h : AreaDensity F S) (c : ContDiff ℝ 2 F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : Space,
      (squared (L • F) X).restrict (Iic (S^2)) ≤ ENNReal.ofReal C • volume := by
  obtain ⟨C,p,e⟩ := h
  refine ⟨C,p,?_⟩
  filter_upwards [e] with L g X
  have cl : ContDiff ℝ 2 (L • F) := contDiff_const.smul c
  have := squared_finite cl X
  apply density p
  intro a b ab
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,Ioc_inter_Iic]
  by_cases j : a ≤ b ⊓ S^2
  · rw [squared_apply cl]
    apply ENNReal.toReal_le_of_le_ofReal (by exact mul_nonneg p (sub_nonneg.mpr ab))
    exact ENNReal.ofReal_le_ofReal ((g X a _ j inf_le_right).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub inf_le_left le_rfl) p))
  rw [Ioc_eq_empty (not_lt.mpr (not_le.mp j).le), measure_empty, ENNReal.toReal_zero]
  exact mul_nonneg p (sub_nonneg.mpr ab)


end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
