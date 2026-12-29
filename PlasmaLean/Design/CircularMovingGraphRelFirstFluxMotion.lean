/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxDefect
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainGradient

/-! # A translated source bound uniform in the spatial smoothing -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}


theorem shift_end : shift g T v T = g := by
  ext x
  simp [shift]

namespace Frame

variable (f : Frame W T H g v)
include f

theorem source_bound (p : Balance W H M ρ S J) (h : s ∈ Icc 0 T)
    (u : t ∈ Icc 0 H) :
    ‖testMass (shift g T v s) S t - testMass g S t‖ ≤
      (∫ x, ‖fderiv ℝ g x‖) * (T*‖v‖) * M := by
  let l := shift g T v s
  have z := f.inside s h
  have y : tsupport g ⊆ f.B := by simpa only [shift_end] using f.inside T ⟨f.ready.1,le_rfl⟩
  have c : ContDiff ℝ ∞ l := shift_smooth f.smooth
  have k : HasCompactSupport l := f.compact.of_isClosed_subset (isClosed_tsupport _) z
  have i := ((f.smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (μ:=volume) (f.bounded.fderiv ℝ)).norm
  have j := c.continuous.integrable_of_hasCompactSupport (μ:=volume) k
  have o := f.smooth.continuous.integrable_of_hasCompactSupport (μ:=volume) f.bounded
  have b := ae_restrict_of_ae_restrict_of_subset f.sub (p.source t u)
  have m : Measurable (S t) := p.measurable.comp (measurable_const.prodMk measurable_id)
  have a := j.integrableOn.mul_bdd m.aestronglyMeasurable b
  have d := o.integrableOn.mul_bdd m.aestronglyMeasurable b
  have r := (j.sub o).norm.mul_const M
  rw [local_test z,local_test y,← integral_sub a d]
  refine le_trans (norm_integral_le_of_norm_le r.integrableOn ?_)
    ((setIntegral_le_integral r (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) p.pos)).trans ?_)
  · filter_upwards [b] with x hx
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ p.pos
  refine (Column.Change.Gain.smooth_shift (f.smooth.of_le (by simp)) i ((T-s) • v)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sub_le_self _ h.1) (norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)

end Frame

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
