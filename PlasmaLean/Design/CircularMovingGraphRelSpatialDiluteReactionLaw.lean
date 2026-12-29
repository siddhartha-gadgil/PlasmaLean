/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionControl
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionDaughters

/-! # The six source slots evaluated on the physical population -/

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

namespace ReactionLaw

variable {k : ℝ} (b : Calibrated) (P : Parameters) (u : Cell)

/-- The denominator can vanish. Both rearrangements respect total
division and require only positive dilation. -/
theorem exchange (q : 0 < k) (p n d A B v : ℝ) :
    k⁻¹^2 * p / (k⁻¹ * n * d) * (k⁻¹ * n * A - B * (k⁻¹ * v)) =
      k⁻¹^2 * (p / (n*d) * (n*A - B*v)) := by
  rw [mul_assoc k⁻¹ n d,mul_assoc k⁻¹ n A,mul_left_comm B,← mul_sub,div_eq_mul_inv,
    mul_inv_rev,inv_inv,mul_assoc (k⁻¹^2*p),
    mul_assoc ((n*d)⁻¹),mul_inv_cancel_left₀ q.ne',div_eq_mul_inv]
  ring

/-- Physical law per 10²⁰ particles per m³ per second. Only the two
number thresholds, the slowing rate and the controller transition
depend explicitly on the scale. -/
def law (k : ℝ) (b : Calibrated) (P : Parameters) (f : Phase) (y : Species.Momentum) :=
  gate k b f * (
    binary P f y +
    transfer k * (slow f * place 3 b.ash.density y - place 4 Window.alphaGate y * f y) +
    removed k b P f / (number f 2 * (mean f - b.low.energy)) *
      (number f 2 * place 2 b.low.density y - place 2 (fun _ => 1) y * f y) +
    deposit k f / (number f 2 * (b.high.energy - mean f)) *
      (number f 2 * place 2 b.high.density y - place 2 (fun _ => 1) y * f y))

theorem law_eq (q : 0 < k) (z : Species.Momentum) :
    law k b P (population k u) z = k⁻¹^2 * rawLaw b P u z := by
  rw [law,gate_eq b u q,binary_eq,slow_eq,removed_eq b P u q,
    deposit_eq,mean_eq u q,count_eq,transfer,rawLaw]
  simp only [population]
  rw [exchange q,exchange q]
  ring

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
