/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteHistory
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteSpec

/-! # Core profiles, local inputs and the alpha energy ceiling after dilution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute

variable {k T t : ℝ}


variable {s : PulseSpec} {h : PulseHistory s.duration}

private theorem rate_le {x y : ℝ} (p : 0 < k) (a : x ∈ Icc 0 y) :
    k*x ∈ Icc 0 (k*y) :=
  ⟨mul_nonneg p.le a.1,mul_le_mul_of_nonneg_left a.2 p.le⟩

theorem limits (p : 0 < k) (pk : 1 ≤ k) (a : PulseOperatingLimits s h) :
    PulseOperatingLimits (target p s) (history k h) := by
  constructor
  · intro r hr t ht i
    obtain ⟨x,y⟩ := a.core r hr _ (clock_time p ht) i
    exact ⟨div_le_div_of_nonneg_right x p.le,y⟩
  · intro t ht i
    exact a.edge _ (clock_time p ht) i
  · intro t ht
    have z := rate_le p (a.aux _ (clock_time p ht))
    simpa only [target,history,account,clock,NNReal.coe_mul,Real.coe_toNNReal _ p.le] using z
  · intro t ht i
    have z := rate_le p (a.fueling _ (clock_time p ht) i)
    simpa only [target,history,account,species,clock,NNReal.coe_mul,Real.coe_toNNReal _ p.le] using z
  · intro t ht
    obtain ⟨u,v⟩ := a.wall _ (clock_time p ht)
    exact ⟨u,div_nonneg v.1 p.le,(div_le_self v.1 pk).trans v.2⟩
  · intro r hr t ht
    obtain ⟨u,v,n,j,w⟩ := a.localInputs _ hr _ (clock_time p ht)
    exact ⟨rate_le p u,rate_le p v,mul_nonneg p.le n,rate_le p j,fun i => rate_le p (w i)⟩
  intro t ht
  change (clock k (h.volume 1).alphaDep).total t ≤
    ((k.toNNReal^2*s.initialFastEnergy : ℝ≥0) : ℝ) +
      (Fusion.alphaEnergy/Fusion.fusionEnergy)*(clock k h.fusion).total t
  rw [clock_total p,clock_total p,NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ p.le,
    mul_left_comm (Fusion.alphaEnergy/Fusion.fusionEnergy),← mul_add]
  exact mul_le_mul_of_nonneg_left (a.alphaAvailable _ (clock_time p ht)) (sq_nonneg _)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
