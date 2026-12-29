/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitChord

/-! # Bounded widths and straight-line support functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip



variable {f g : ℝ → ℝ} {C a b : ℝ}

theorem Chords.add (h : Chords f) (k : Chords g) : Chords (f + g) := by
  intro a b c i j
  simp only [Pi.add_apply]
  linarith only [h a b c i j,k a b c i j]

theorem Chords.reverse (h : Chords f) : Chords (fun t => f (-t)) := by
  intro a b c i j
  linarith only [h _ _ _ (neg_lt_neg j) (neg_lt_neg i)]

theorem Chords.decreasing (h : Chords f) (e : ∀ t, f t ≤ C) (i : a < b) : f b ≤ f a := by
  by_contra! j
  let p := (b-a)*(C-f b)+1
  have q : 0 < p := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr i.le) (sub_nonneg.mpr (e b))) zero_lt_one
  let r := p / (f b - f a)
  have m : 0 < r := div_pos q (sub_pos.mpr j)
  have k : r * (f b - f a) = p := div_mul_cancel₀ p (sub_pos.mpr j).ne'
  unfold p at k
  linarith only [k,h a b (b+r) i (lt_add_of_pos_right b m),
    mul_le_mul_of_nonneg_left (e (b+r)) (sub_nonneg.mpr i.le)]

theorem Chords.constant (h : Chords f) (e : ∀ t, f t ≤ C) (s t : ℝ) : f s = f t := by
  have d (a b : ℝ) (i : a < b) : f a = f b :=
    le_antisymm (by simpa using h.reverse.decreasing (fun t => e (-t)) (neg_lt_neg i))
      (h.decreasing e i)
  rcases lt_trichotomy s t with i|i|i
  · exact d s t i
  · rw [i]
  exact (d t s i).symm

theorem Chords.line (h : Chords f) (j : Chords g)
    (e : ∀ t, f t + g t ≤ C) (t : ℝ) : f t = f 0 + t * (f 1 - f 0) := by
  have d (s : ℝ) : f s + g s = f 0 + g 0 := (h.add j).constant e s 0
  have m (a b c : ℝ) (i : a < b) (k : b < c) :
      (c-a) * f b = (c-b) * f a + (b-a) * f c := by
    refine le_antisymm (h a b c i k) ?_
    linarith only [j a b c i k,congrArg (fun z => (c-a)*z) (d b),
      congrArg (fun z => (c-b)*z) (d a),congrArg (fun z => (b-a)*z) (d c)]
  rcases lt_trichotomy t 0 with i|i|i
  · linarith only [m t 0 1 i zero_lt_one]
  · simp [i]
  rcases lt_trichotomy t 1 with k|k|k
  · linarith only [m 0 t 1 i k]
  · simp [k]
  linarith only [m 0 1 t zero_lt_one k]

theorem parallel_slopes {m n : ℝ}
    (h : ∀ t : ℝ, a + t * m ≤ b + t * n) : m = n := by
  by_contra i
  have u := div_mul_cancel₀ (b-a+1) (sub_ne_zero.mpr i)
  linarith only [h ((b-a+1)/(m-n)),u]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
