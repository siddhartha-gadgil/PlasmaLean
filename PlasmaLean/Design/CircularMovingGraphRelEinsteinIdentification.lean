/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRecord
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinModes

/-! # What a photon-energy reading determines about absorption -/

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
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {W : Set Space} {s : SI.System W} {c : Rel.Control} {M t : ℝ} {z : Space}
  {L H : ℝ} {S : ℝ → Measure ℝ}

theorem BrightnessTest.identified (b : BrightnessTest s c M t z)
    (n : 0 ≤ L) (p : L < H) (a : Band L H S) (T : ℝ) :
    returnPower (spectrum (s.B t z) S) (incident L H T) (SI.phase (s.u 2) t z) =
      opacity (brightnessReading s t z) L H * stock (incident L H T) :=
  (b.heating (a.flat n _ T)).trans (partition n p _ _).symm

theorem BrightnessTest.positive (b : BrightnessTest s c M t z) :
    0 < brightnessReading s t z := lt_of_lt_of_le (by norm_num) b.bounds.1

/-- A single positive flat brightness fixes the grey coefficient
once the mode volume is given. -/
theorem BrightnessTest.unique (b : BrightnessTest s c M t z)
    (n : 0 ≤ L) (p : L < H) (a : Band L H S) {T A : ℝ} (pt : 0 < T)
    (h : A * stock (incident L H T) =
      returnPower (spectrum (s.B t z) S) (incident L H T) (SI.phase (s.u 2) t z)) :
    A = opacity (brightnessReading s t z) L H :=
  unique_opacity n p pt (h.trans (b.heating (a.flat n _ T)))

/-- At the very same measured plasma state, put both radiation fields
on the same line spectrum. Doubling the upper edge at fixed stock
changes the sign of energy exchange for the indicated launch. -/
theorem BrightnessTest.ambiguity (b : BrightnessTest s c M t z)
    (p : 0 < H) (a : Band 0 H S) :
    let T := 2 * brightnessPoint s t z
    let A := incident 0 H T
    let B := incident 0 (2*H) (T/8)
    let P := spectrum (s.B t z) S
    let U := SI.phase (s.u 2) t z
    0 < stock A ∧ stock A = stock B ∧
      returnPower P B U < gyroReading s t z ∧ gyroReading s t z < returnPower P A U ∧
      returnPower P A U = 8 * returnPower P B U := by
  intro T A B P U
  have q : 0 < brightnessPoint s t z := lt_trans (by norm_num) b.range.1
  have m := a.flat le_rfl (s.B t z) T
  have w := (a.widen p).flat le_rfl (s.B t z) (T/8)
  refine ⟨?_,equal_stock p T,?_,?_,?_⟩
  · rw [show A = incident 0 H T from rfl,incident_stock p.le]
    exact mul_pos (modes_pos le_rfl p) (mul_pos (by norm_num) q)
  · exact sub_pos.mp ((b.threshold w).1.mpr (by unfold T; linarith))
  · exact sub_neg.mp ((b.threshold m).2.2.mpr (by unfold T; linarith))
  exact (b.heating m).trans (by rw [b.heating w]; ring)

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
