/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteChannels
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteSpec

/-! # Covariance of the prefix balances and the transport allowances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute

variable {k T t : ℝ}


variable {s : PulseSpec} {h : PulseHistory s.duration}

theorem transport (p : 0 < k) (a : FinitePulseTransport s h) :
    FinitePulseTransport (target p s) (history k h) := by
  constructor
  · intro r hr t ht
    change (account k (h.volume r)).energy t = (account k (h.volume r)).energy 0 +
      (account k (h.volume r)).remainingHeat t - (account k (h.volume r)).neoEnergy t
    rw [stored,stored,zero_div,heat p,neo p,a.energyBalance _ hr _ (clock_time p ht),
      mul_sub,mul_add]
  · intro r hr t ht i
    change ((account k (h.volume r)).species i).inventory t =
      ((account k (h.volume r)).species i).inventory 0 +
      (account k (h.volume r)).remainingParticles i t -
      (clock k ((h.volume r).species i).neoParticles).total t
    rw [stock,stock,zero_div,particles p,clock_total p,a.particlesBalance _ hr _ (clock_time p ht),
      mul_sub,mul_add]
  · intro r hr t ht
    change (account k (h.volume r)).neoEnergy t ≤ (account k (h.volume r)).energy 0 -
      ((k.toNNReal^2*s.energyFloor r (t/k) : ℝ≥0) : ℝ) +
      (account k (h.volume r)).remainingHeat t
    rw [neo p,stored,zero_div,heat p,NNReal.coe_mul,NNReal.coe_pow,
      Real.coe_toNNReal _ p.le,← mul_sub,← mul_add]
    exact mul_le_mul_of_nonneg_left (a.heatBudget _ hr _ (clock_time p ht)) (sq_nonneg _)
  intro r hr t ht i
  change (clock k ((h.volume r).species i).neoParticles).total t ≤
    ((account k (h.volume r)).species i).inventory 0 -
    ((k.toNNReal^2*s.inventoryFloor i r (t/k) : ℝ≥0) : ℝ) +
    (account k (h.volume r)).remainingParticles i t
  rw [clock_total p,stock,zero_div,particles p,NNReal.coe_mul,NNReal.coe_pow,
    Real.coe_toNNReal _ p.le,← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (a.particleBudget _ hr _ (clock_time p ht) i) (sq_nonneg _)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
