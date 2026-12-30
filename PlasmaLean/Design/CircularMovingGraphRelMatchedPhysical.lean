/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDensities

/-! # Scalar tests for the exact current, momentum and stress -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

variable {q Rₘ l P : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space}

namespace Mixture

variable (a : Mixture)

theorem exact_modulation (hl : 0 < l) {N : ℝ} {aD aE : Space}
    {c : Slots → ℝ} {b : Slots → Space}
    (h : Realizes (a.moments l) q l P Rₘ J S N aD aE c b) :
    Exact a q N P J S (a.modulate l N aD aE c b) := by
  let := a.D.prob
  let := a.T.prob
  let := a.E.prob
  obtain ⟨D,T,E⟩ := a.counts hl N aD aE c b
  refine ⟨⟨D,T,E⟩,?_,?_,?_,?_⟩
  · rw [integral_const_mul,integral_const_mul,integral_const_mul,D,T,E]
    ring
  · intro x
    dsimp only [modulate,momentum]
    rw [density_momentum _ _ _ _ _ _ a.D.radial hl,density_momentum _ _ _ _ _ _ a.T.radial hl,
      density_momentum _ _ _ _ _ _ a.E.radial hl,inner_zero_left]
    refine Eq.trans ?_ (h.rest x)
    simp only [moments]
    ring
  · intro x
    dsimp only [modulate,flux]
    rw [density_current _ _ _ _ _ _ a.D.radial hl a.D.mass_pos,
      density_current _ _ _ _ _ _ a.T.radial hl a.T.mass_pos,
      density_current _ _ _ _ _ _ a.E.radial hl a.E.mass_pos,inner_zero_left]
    refine Eq.trans ?_ (h.current x)
    simp only [moments]
    ring
  intro x
  dsimp only [modulate,pressure]
  rw [density_stress _ _ _ _ _ _ a.D.radial hl a.D.mass_pos,
    density_stress _ _ _ _ _ _ a.T.radial hl a.T.mass_pos,
    density_stress _ _ _ _ _ _ a.E.radial hl a.E.mass_pos]
  refine Eq.trans ?_ (h.stress x)
  simp only [Moments.total,moments]
  ring

theorem exact_profile (hl : 0 < l) (h : a.Solves q l P Rₘ J S) :
    Exact a q (a.number l P S) P J S (a.profile q l P J S) :=
  a.exact_modulation hl h

end Mixture

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
