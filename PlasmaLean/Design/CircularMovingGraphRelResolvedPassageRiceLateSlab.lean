/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateClock
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateBill
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateSupport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateJitter

/-! # Windowed rapid detector occupies just one time slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

variable {Δ b : ℝ}

def slab (A : Set Space) (Δ b : ℝ) : Set Phase :=
  {s | |s.1-b| ≤ 4*Δ ∧ s.2.1 ∈ A}

theorem slab_meas {A : Set Space} (g : MeasurableSet A) : MeasurableSet (slab A Δ b) :=
  (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub_const b)) measurable_const).inter
    (g.preimage measurable_snd.fst)

theorem located (f : Bounds m C) (u : Width k i C P ℓ t r Δ) (z : s ∈ zoneCap k ℓ P)
    (h : (delay r Δ b (sensor m ℓ i t y)).1 s < 4*r^2) :
    s ∈ slab (shell k ℓ r) Δ b ∧ |(test m ℓ i t y).1 s| ≤ 2*r ∧
      |r^2/(2*Δ^2)*(s.1-b)| ≤ 2*r^2/Δ := by
  have n : 0 ≤ (sensor m ℓ i t y).1 s := by rw [sensor_eq]; positivity
  obtain ⟨l,q,p⟩ := in_time (z:=s.1) (b:=b) u.positive u.duration.1 n h.le
  obtain ⟨g,w⟩ := Wait.inner f u l z
  exact ⟨⟨q,g⟩,w,p⟩

theorem cost (f : Bounds m C) (u : Width k i C P ℓ t r Δ)
    (c : Smooth k) (a : Aligned k y ℓ) (e : frequency y i s = t / ‖s.2.2‖^3)
    (z : s ∈ zoneCap k ℓ P) :
    Maximal.collarCost y i (delay r Δ b (sensor m ℓ i t y)) (r^2) s ≤
      (slab (shell k ℓ r) Δ b).indicator (fun _ => 2/Δ) s := by
  by_cases h : (delay r Δ b (sensor m ℓ i t y)).1 s ∈ Ioo (r^2) (4*r^2)
  · obtain ⟨g,q,w⟩ := located f u z h.2
    have j := u.near g.2
    have m₀ := k.strip_subset (half_lt_self k.positive) j
    rw [Maximal.collarCost,indicator_of_mem (mem_preimage.mpr h),indicator_of_mem g,delay_square]
    change 5/(8*r^2) * max (-((sensor m ℓ i t y).2.1 s + r^2/(2*Δ^2)*(s.1-b))) 0 + _ ≤ _
    rw [Rapid.slope m ℓ i t y j,Rapid.square]
    exact pay u.duration u.positive q (drift f u c a j (z m₀) e) (jitter f u m₀ (z m₀) e) w
  rw [Maximal.collarCost,indicator_of_notMem (mt mem_preimage.mp h)]
  have := u.duration.1
  exact indicator_nonneg (fun _ _ => by positivity) _

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
