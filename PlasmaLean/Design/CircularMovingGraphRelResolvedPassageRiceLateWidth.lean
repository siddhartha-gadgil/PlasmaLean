/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidReady

/-! # Duration-sensitive rapid test -/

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

variable {Δ a : ℝ}

/-- The angular variation allowance over one interval of length Δ. -/
structure Width (k : Collar B) (i : Fin 4) (C P ℓ t r Δ : ℝ) : Prop where
  length : 1 ≤ ℓ
  rate : 1 ≤ t
  positive : 0 < r
  duration : Δ ∈ Ioc (0:ℝ) 1
  small : 10*r < k.δ
  gap : Rapid.displacement C P / (t * ℓ) ≤ r/2
  slope : Rapid.streaming C P i / (t * ℓ) ≤ r / 10
  jitter : Rapid.noise C P / (t * ℓ^2) ≤ r^2 / (32*Δ)

def width (L a t ℓ : ℝ) := 2*L*a/(t*ℓ)

theorem Width.near (h : Width k i C P ℓ t r Δ) :
    k.strip (3*r) ⊆ k.strip (k.δ/2) :=
  fun _ a => ⟨a.1, a.2.trans (by linarith [h.small,h.positive])⟩

theorem sized (b : Bounds m C) (p : 0 ≤ P)
    (j : threshold C P i ≤ L) (h : 1 ≤ a) (e : a^2 ≤ t)
    (l : 1 ≤ ℓ) (n : 20*L < k.δ*ℓ) :
    Width k i C P ℓ t (width L a t ℓ) (a^2/t) := by
  obtain ⟨q,g,d,v⟩ := constants b.positive p i
  have pl := q.trans j
  have x : 1 ≤ t := by nlinarith
  have u : a ≤ t := by nlinarith
  have f : L ≤ L*a := by nlinarith
  have w : L ≤ L^2 := by nlinarith
  unfold width
  refine ⟨l,x,by positivity,⟨by positivity,(div_le_one (by positivity)).mpr e⟩,?_,?_,?_,?_⟩
  · have z := mul_lt_mul_of_pos_right n (show 0 < t by linarith)
    field_simp
    nlinarith only [z,mul_le_mul_of_nonneg_left u (show 0 ≤ L by linarith)]
  · field_simp
    linarith only [g.trans (j.trans f)]
  · field_simp
    linarith only [d.trans (j.trans f),f,pl]
  · field_simp
    linarith only [v.trans (j.trans w),sq_nonneg L]

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
