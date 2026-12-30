/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceSteady
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceBill

/-! # Pointwise charge against the realized force discrepancy -/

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

theorem moving_cost (b : Bounds m C) (u : Band k i C P ℓ t r)
    (c : C2 k) (h : 5*forcePrice C P i/2 ≤ Real.sqrt t*(ℓ*r))
    (e : frequency y i s = t / ‖s.2.2‖^3) (z : s ∈ zoneCap k ℓ P) :
    Maximal.collarCost y i (sensor m ℓ i t y) (r^2) s ≤
      Occupation.Variable.charge B ℓ y (shell k ℓ r) i 1 0 0 (Real.sqrt t)⁻¹ s := by
  by_cases v : (sensor m ℓ i t y).1 s ∈ Ioo (r^2) (4*r^2)
  · obtain ⟨g,q⟩ := inside b u (v.2.le.trans_eq (show 4*r^2 = (2*r)^2 by ring)) z
    have f : s.2.1 ∈ shell k ℓ r := g
    have j := u.near g
    have m₀ := k.strip_subset (half_lt_self k.positive) j
    have a := one_pos.trans_le u.rate
    rw [Maximal.collarCost,indicator_of_mem (mem_preimage.mpr v),Occupation.Variable.charge,
      ite_eq_left f]
    simp only [zero_mul,add_zero]
    rw [slope m ℓ i t y j,square,split m c a e]
    exact charged_bill u.positive (one_pos.trans_le u.length) a h (norm_nonneg _)
      q (steady_bound b u c j (z m₀)) (noise_cap b u m₀ (z m₀) e)
      (excess_bound b u m₀ (z m₀) y)
  rw [Maximal.collarCost,indicator_of_notMem (mt mem_preimage.mp v)]
  simp only [Occupation.Variable.charge,zero_mul,add_zero]
  split
  · positivity
  exact le_rfl

def constant (C P : ℝ) (i : Fin 4) := max (threshold C P i) (5*forcePrice C P i/2)

theorem sized (b : Bounds m C) (p : 0 ≤ P)
    (l : 1 ≤ ℓ) (a : 1 ≤ t) (q : 0 < r)
    (h : constant C P i ≤ Real.sqrt t * (ℓ*r)) (s : 10*r < k.δ) :
    Band k i C P ℓ t r ∧ 5*forcePrice C P i/2 ≤ Real.sqrt t*(ℓ*r) :=
  ⟨band k b.positive p l a q ((le_max_left _ _).trans h) s, (le_max_right _ _).trans h⟩

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
