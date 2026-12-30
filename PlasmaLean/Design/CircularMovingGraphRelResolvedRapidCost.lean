/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidVariance
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidError

/-! # The stopped detector costs at most one unit of occupation per second -/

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
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

theorem bill {x d g : ℝ} (p : 0 < r)
    (l : |x| ≤ 2*r) (h : |d| ≤ r/10) (q : g ∈ Icc 0 (r^2/32)) :
    5/(8*r^2) * max (-(2*x*d + 2*g)) 0 + 2/(3*(r^2)^2) * |4*x^2*g| ≤ 1 := by
  have n := q.1
  have a : max (-(2*x*d + 2*g)) 0 ≤ 4*r*(r/10) := by
    apply max_le _ (by positivity)
    refine (neg_le_neg (le_add_of_nonneg_right (mul_nonneg (by norm_num) n))).trans ?_
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith only [l]) h (abs_nonneg _) (by positivity)
  have b : |4*x^2*g| ≤ 16*r^2*(r^2/32) := by
    rw [abs_of_nonneg (by positivity)]
    have f := sq_le_sq' (abs_le.mp l).1 (abs_le.mp l).2
    exact mul_le_mul (by linarith only [f]) q.2 n (by positivity)
  apply (add_le_add (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 5/(8*r^2)))
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2/(3*(r^2)^2)))).trans
  field_simp
  norm_num

theorem cost (b : Bounds m C) (u : Band k i C P ℓ t r)
    (c : Smooth k) (a : Aligned k y ℓ) (e : frequency y i s = t / ‖s.2.2‖^3)
    (z : s ∈ zoneCap k ℓ P) :
    Maximal.collarCost y i (sensor m ℓ i t y) (r^2) s ≤
      Occupation.charge y (shell k ℓ r) i 1 0 0 s := by
  by_cases h : (sensor m ℓ i t y).1 s ∈ Ioo (r^2) (4*r^2)
  · obtain ⟨g,q⟩ := inside b u (h.2.le.trans_eq (show 4*r^2 = (2*r)^2 by ring)) z
    have f : s.2.1 ∈ shell k ℓ r := g
    have j := u.near g
    have m₀ := k.strip_subset (half_lt_self k.positive) j
    rw [Maximal.collarCost,indicator_of_mem (mem_preimage.mpr h),Occupation.charge,
      ite_eq_left f]
    simp only [zero_mul,add_zero]
    rw [slope m ℓ i t y j,square]
    exact bill u.positive q (drift_cap b u c a j (z m₀) e) (noise_cap b u m₀ (z m₀) e)
  rw [Maximal.collarCost,indicator_of_notMem (mt mem_preimage.mp h)]
  simp only [Occupation.charge,zero_mul,add_zero]
  split <;> norm_num

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
