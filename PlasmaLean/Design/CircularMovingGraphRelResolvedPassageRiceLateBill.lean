/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateWidth

/-! # Windowed angular variation and time cost -/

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

theorem pay {x d g v Δ : ℝ} (e : Δ ∈ Ioc (0:ℝ) 1) (p : 0 < r)
    (l : |x| ≤ 2*r) (h : |d| ≤ r/10) (q : g ∈ Icc 0 (r^2/(32*Δ)))
    (j : |v| ≤ 2*r^2/Δ) :
    5/(8*r^2) * max (-(2*x*d + 2*g + v)) 0 + 2/(3*(r^2)^2) * |4*x^2*g| ≤ 2/Δ := by
  have pe := e.1
  have n := q.1
  have a : max (-(2*x*d + 2*g + v)) 0 ≤ 4*r*(r/10/Δ) + 2*r^2/Δ := by
    apply max_le _ (by positivity)
    refine le_trans (b:=|2*x*d| + |v|) ?_ (add_le_add ?_ j)
    · linarith only [neg_le_abs (2*x*d),neg_le_abs v,n]
    have h' : |d| ≤ r/10/Δ :=
      h.trans ((le_div_iff₀ pe).mpr (mul_le_of_le_one_right (by positivity) e.2))
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith only [l]) h' (abs_nonneg _) (by positivity)
  have b : |4*x^2*g| ≤ 16*r^2*(r^2/(32*Δ)) := by
    rw [abs_of_nonneg (by positivity)]
    have f := sq_le_sq' (abs_le.mp l).1 (abs_le.mp l).2
    exact mul_le_mul (by linarith only [f]) q.2 n (by positivity)
  apply (add_le_add (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 5/(8*r^2)))
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2/(3*(r^2)^2)))).trans
  field_simp
  norm_num

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
