/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowFrequency

/-! # A corrected velocity test with a variable spatial frequency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid
namespace IntervalTest
variable {Δ : ℝ}
def signal (r : Patch k U) (y : SI.System W) (i : Fin 4) (ℓ t Δ : ℝ) :=
  gate y i (atScale r.η ℓ)
    (wave y i (height r.m ℓ) (frequencyAt ℓ t Δ) (Rapid.test r.m ℓ i t y))

theorem signal_mem (r : Patch k U) (c : Smooth k) (y : SI.System W)
    (i : Fin 4) (ℓ : ℝ) (p : 0 < t) :
    signal r y i ℓ t Δ ∈ tests y i :=
  gate_mem (wave_mem (smooth_height _ c _) (test_mem _ _ _ _ _ c p))
    (atScale_mem r.smooth ℓ)

theorem signal_local (r : Patch k U) : Local (signal r y i ℓ t Δ) (tsupport r.η) ℓ :=
  scale_local _ _

theorem signal_value (r : Patch k U) (y : SI.System W) (i : Fin 4) (ℓ t Δ : ℝ) (s : Phase) :
    (signal r y i ℓ t Δ).1 s = r.η (ℓ⁻¹ • s.2.1) *
      (Real.sin (frequencyAt ℓ t Δ * height r.m ℓ s.2.1) +
        frequencyAt ℓ t Δ * Real.cos (frequencyAt ℓ t Δ * height r.m ℓ s.2.1) *
        (Rapid.weight i t s.2.2 * ⟪s.2.2,vector r.m ℓ s.2.1⟫)) := by
  unfold signal
  change _ * (wave _ _ _ _ _).1 s = _
  rw [wave_value,value,add_sub_cancel_left]
  rfl
theorem Scale.wave (q : Scale t Δ) (c : ContDiff ℝ ∞ h) (l : 0 < ℓ)
    (b : 0 ≤ M)
    (m : |u.1 s - h s.2.1| ≤ M / (t*ℓ)) (n : |u.2.1 s| ≤ C / (t*ℓ))
    (e : |fderiv ℝ h s.2.1 (SI.speed i s.2.2)| ≤ L / ℓ) :
    |(Passage.wave y i h (frequencyAt ℓ t Δ) u).1 s| ≤ 1 + M ∧
    |(Passage.wave y i h (frequencyAt ℓ t Δ) u).2.1 s| ≤ (C + M*L)/Δ := by
  rw [wave_value,wave_action c,add_div]
  have a := q.linear l n (frequencyAt ℓ t Δ * h s.2.1)
  exact ⟨(abs_add_le _ _).trans
      (add_le_add (Real.abs_sin_le_one _) (q.linear l m _)),
    (abs_sub _ _).trans (add_le_add (a.trans (q.expand ((abs_nonneg _).trans a)))
      (q.quadratic l b m e _))⟩

end IntervalTest
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
