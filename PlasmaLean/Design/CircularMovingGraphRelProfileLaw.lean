/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProfileMix

/-! # Radial calibration of electron and helium profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

namespace Profile
variable {m cap : ℝ} (p : Profile m cap)

def law : Measure Space := volume.withDensity (fun x => ENNReal.ofReal (p.density x))

instance probability : IsProbabilityMeasure p.law := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal p.window.integrable
      (ae_of_all _ p.window.nonneg),p.unit,ENNReal.ofReal_one]

theorem support : ∀ᵐ x ∂p.law, shellK m x ∈ Icc 0 cap := by
  apply (ae_withDensity_iff p.window.smooth.continuous.measurable.ennreal_ofReal).mpr
  filter_upwards with x h
  refine ⟨shellK_nonneg _ _,le_of_not_ge (fun he => h ?_)⟩
  rw [p.window.cutoff x he,ENNReal.ofReal_zero]

theorem mean_eq (F : ℝ → ℝ) :
    p.mean F = ∫ x, F (shellK m x) ∂p.law := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    p.window.smooth.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (p.window.nonneg x),smul_eq_mul]

theorem kinetic (hm : 0 < m) :
    KineticProfile m cap (p.mean (pressureAt m)) (p.mean id) := by
  rw [mean_eq,mean_eq]
  exact KineticProfile.of_integral hm (shellK_smooth hm).continuous.measurable p.support

theorem observation {m₀ : ℝ} (hp : 0 < m₀) (hm : m₀ ≤ m) :
    Observation m₀ cap (p.mean (pressureAt m)) (p.mean (velocityAt m)) := by
  rw [mean_eq,mean_eq]
  exact Observation.of_integral (m := fun _ => m) measurable_const
    (shellK_smooth (hp.trans_le hm)).continuous.measurable hp
    (p.support.mono fun _ h => ⟨hm,h⟩)

end Profile

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
