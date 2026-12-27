/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitActualCurrent

/-! # Vacuum and endpoint values of the controlled source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total}

/-- The electron count and hence the common activation vanish on the
vacuum cell. This is independent of the chosen L¹ representative of zero. -/
theorem vacuum_gate (s : Sensors) (b : Calibrated) :
    s.v.physicalGate b 0 = 0 := by
  have e : s.v.electrons 0 = 0 := by
    rw [Window.electrons]
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 μ) 2] with x d
    rw [d,Pi.zero_apply,mul_zero]
    rfl
  rw [Window.physicalGate,e,smoothTransition.zero_of_nonpos
    (show ((0:ℝ)-0.6)*0.15⁻¹ ≤ 0 by norm_num),mul_zero,zero_mul,zero_mul]

/-- The physical signed source vanishes pointwise at vacuum. -/
theorem vacuum_law (s : Sensors) (b : Calibrated) (P : Parameters)
    (y : Flight.Species.Momentum) : s.law b P 0 y = 0 := by
  rw [Sensors.law,vacuum_gate,zero_mul]

/-- The energy sink has the same vacuum property. -/
theorem vacuum_loss (s : Sensors) (b : Calibrated) (P : Parameters) :
    Mild.Pulse.localLoss s b P 0 = 0 := by
  rw [Mild.Pulse.localLoss,vacuum_gate,zero_mul]

/-- The canonical cell formed after the individual endpoint is zero in
L¹. In particular its source contributes no artificial terminal term. -/
theorem aligned_zero {x : Spacetime} {n : ℕ}
    (a : x ∉ Mild.Pulse.slab (T (z n))) :
    familyOf L (aligned T F c z) n x = 0 := by
  have e : Mild.Pulse.move (c (z n)) x ∉ Mild.Pulse.slab (T (z n)) := by
    simpa [Mild.Pulse.slab,Mild.Pulse.move,Mild.Pulse.offset] using a
  apply cellOf_eq
  · intro i
    apply ae_restrict_of_ae
    filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 μ) i] with p d
    change during (T (z n)) (F i (z n)) (Mild.Pulse.move (c (z n)) x) p = _
    have j : (Mild.Pulse.move (c (z n)) x,p) ∉ Mild.Pulse.slab (T (z n)) ×ˢ univ :=
      fun h => e h.1
    rw [during,indicator_of_notMem j,d,Pi.zero_apply]
  filter_upwards [Lp.coeFn_zero ℝ 1 μ] with y l _
  exact l

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
