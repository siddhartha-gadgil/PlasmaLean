/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialSwitch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdScale

/-! # A compact dilation test on the gas fraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

variable {O : Set Space} {x : Space}

theorem fraction_integral (p : 0 < r) (f : volume O < ⊤) :
    Integrable (fraction r O) ∧ (∫ z, fraction r O z) = volume.real O := by
  let : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have m : Continuous (Function.uncurry (fun x y : Space => Mollifier.density r (x-y))) :=
    (Mollifier.smooth r).continuous.comp (continuous_fst.sub continuous_snd)
  have i : Integrable (Function.uncurry (fun x y : Space => Mollifier.density r (x-y)))
      (volume.prod (volume.restrict O)) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    have j : Integrable (Mollifier.density r) := (Mollifier.smooth r).continuous.integrable_of_hasCompactSupport (Mollifier.compact p)
    refine ⟨ae_of_all _ fun y => j.comp_sub_right y,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (Mollifier.nonneg p _),
      integral_sub_right_eq_self,probability p]
    exact integrable_const _
  refine ⟨i.integral_prod_left,?_⟩
  unfold fraction Mollifier.mass Mollifier.average
  rw [integral_integral_swap i]
  simp_rw [integral_sub_right_eq_self,probability p]
  simp [Measure.real]

theorem fraction_zero (p : 0 < r) (o : MeasurableSet O) (h : x ∉ cthickening r O) :
    fraction r O x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem o] with y hy
  exact Mollifier.zero p (le_of_not_ge fun e =>
    h (mem_cthickening_of_dist_le x y r O hy (by rwa [dist_eq_norm])))

/-- Compactly supported radial test field using the fraction as height. -/
def probe (r : ℝ) (O : Set Space) (x : Space) := detect (fraction r O x) • x

theorem probe_zero (p : 0 < r) (o : MeasurableSet O) (h : x ∉ cthickening r O) :
    probe r O x = 0 := by
  rw [probe,fraction_zero p o h,detect_zero,zero_smul]

theorem probe_budget (p : 0 < r) (o : MeasurableSet O) (h : Bornology.IsBounded O) :
    Integrable (fieldDiv (probe r O)) ∧ (∫ z, fieldDiv (probe r O) z) = 0 := by
  let : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_lt_top⟩
  have f : ContDiff ℝ 1 (fraction r O) := (smooth_mass p).of_le (by simp)
  have d : ContDiff ℝ 1 (probe r O) := (detect_regular.comp f).smul contDiff_id
  have cp : IsCompact (cthickening r O) := by
    rw [← cthickening_closure]
    exact h.isCompact_closure.cthickening
  have z := fun x k => probe_zero p o (x:=x) k
  exact ⟨integrable_fieldDiv d cp z,integral_fieldDiv_eq_zero d (HasCompactSupport.intro cp z)⟩

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
