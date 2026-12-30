/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticEntry
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationContact

/-! # Only states in the geometric strip contribute to the magnetic contact cost -/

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
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

variable {m : Mask k} {r P V : ℝ}

def baseline (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P V r : ℝ) :=
  5/(2*r) * geometric k ℓ i P V r

def angular (k : Collar B) (ℓ : ℝ) (i : Fin 4) (r : ℝ) := 5*gain k ℓ i / r
def variance (k : Collar B) (ℓ : ℝ) (i : Fin 4) (r : ℝ) :=
  32 * gain k ℓ i ^ 2 / (3*r^2)

theorem collar_bound (m : Mask k) (u : Window k i ℓ P r)
    (l : 0 < ℓ) (p : 0 ≤ P) (d : 0 ≤ V) (v : Speed i P V) (q : 0 ≤ frequency y i s)
    (j : s ∈ zoneCap k ℓ P) :
    Maximal.collarCost y i (detector m ℓ i y) (r^2) s ≤
      if s.2.1 ∈ shell k ℓ r then budget k ℓ i P V r y s else 0 := by
  by_cases a : (detector m ℓ i y).1 s ∈ Ioo (r^2) (4*r^2)
  · have f := a.2.le.trans_eq (show 4*r^2 = (2*r)^2 by ring)
    have b : s.2.1 ∈ shell k ℓ r := (localized u f j).1
    rw [Maximal.collarCost,indicator_of_mem (mem_preimage.mpr a),ite_eq_left b]
    exact shell_bound m u l v q j f
  rw [Maximal.collarCost,indicator_of_notMem (mt mem_preimage.mp a)]
  split
  · exact budget_nonneg k l p d u.1 q
  exact le_rfl

theorem on_reference (m : Mask k) (u : Window k i ℓ P r)
    (l : 0 < ℓ) (p : 0 ≤ P) (d : 0 ≤ V) (v : Speed i P V) (q : 0 ≤ frequency y i s)
    (j : s ∈ zoneCap k ℓ P) (g : Aligned k y ℓ) :
    Maximal.collarCost y i (detector m ℓ i y) (r^2) s ≤
      Occupation.charge y (shell k ℓ r) i (baseline k ℓ i P V r)
        (angular k ℓ i r) (variance k ℓ i r) s := by
  apply (collar_bound m u l p d v q j).trans_eq
  by_cases a : s.2.1 ∈ shell k ℓ r
  · have b := k.strip_subset (half_lt_self k.positive) (u.near a)
    rw [ite_eq_left a,budget,mismatch_zero g i (s:=s) b,norm_zero,mul_zero,add_zero,
      Occupation.charge,ite_eq_left a]
    rfl
  rw [ite_eq_right a,Occupation.charge,ite_eq_right a]

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
