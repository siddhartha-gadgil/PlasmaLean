/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingAbsolute

/-! # One-sided comparison for terminal and occupation observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


variable {X : Type} {T : Tests X} {a : X → ℝ}

def marked (f g : X → ℝ) (z : Bool × X) : ℝ := if z.1 then f z.2 else g z.2

def observe : Jet X →ₗ[ℝ] ((X → ℝ) × (Bool × X → ℝ)) where
  toFun u := (u.1,marked u.1 (-u.2.1))
  map_add' u v := by
    refine Prod.ext rfl ?_
    funext z
    rcases z with ⟨_|_,x⟩ <;> simp [marked]
    ring
  map_smul' c u := by
    refine Prod.ext rfl ?_
    funext z
    rcases z with ⟨_|_,x⟩ <;> simp [marked]

/-- The incoming value is compared to the sum of the terminal reward
and the negative integrated generator. -/
def relation (T : Tests X) : Relation X (Bool × X) := T.map observe

theorem observe_mem {u : Jet X} (h : u ∈ T) :
    (u.1,marked u.1 (-u.2.1)) ∈ relation T :=
  Submodule.mem_map_of_mem (f:=observe) h

theorem Closed.maximum [TopologicalSpace X] [CompactSpace X]
    (p : Closed T a) (b : ∀ x, 0 ≤ a x)
    (c : ∀ u ∈ T, Continuous u.1) : MaxProperty (relation T) := by
  intro f g h f' g' h' ε e
  obtain ⟨u,m,q⟩ := Submodule.mem_map.mp h
  obtain ⟨v,n,r⟩ := Submodule.mem_map.mp h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u.1,marked u.1 (-u.2.1)) = (f,g) from q)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v.1,marked v.1 (-v.2.1)) = (f',g') from r)
  obtain ⟨w,j,k⟩ := p.absolute b (T.sub_mem m n) (c _ (T.sub_mem m n)) e
  let l : Jet X := (1/2:ℝ) • (u+v+w)
  have a : l ∈ T := T.smul_mem _ (T.add_mem (T.add_mem m n) j)
  refine ⟨_,_,observe_mem a,?_,?_⟩
  · intro x
    have d : |u.1 x - v.1 x| ≤ w.1 x := (k x).1
    change _ ≤ 1/2 * (u.1 x + v.1 x + w.1 x)
    exact max_le (by linarith [(abs_le.mp d).2]) (by linarith [(abs_le.mp d).1])
  rintro ⟨_|_,x⟩
  · have d : -w.2.1 x ≤ |u.2.1 x - v.2.1 x| := (k x).2.2
    change -(1/2 * (u.2.1 x + v.2.1 x + w.2.1 x)) ≤ max (-u.2.1 x) (-v.2.1 x) + ε
    rcases le_total (u.2.1 x) (v.2.1 x) with t|t
    · rw [abs_of_nonpos (sub_nonpos.mpr t)] at d
      linarith [le_max_left (-u.2.1 x) (-v.2.1 x)]
    rw [abs_of_nonneg (sub_nonneg.mpr t)] at d
    linarith [le_max_right (-u.2.1 x) (-v.2.1 x)]
  have d : w.1 x ≤ |u.1 x - v.1 x| + ε := (k x).2.1
  change 1/2 * (u.1 x + v.1 x + w.1 x) ≤ max (u.1 x) (v.1 x) + ε
  rcases le_total (u.1 x) (v.1 x) with t|t
  · rw [abs_of_nonpos (sub_nonpos.mpr t)] at d
    linarith [le_max_right (u.1 x) (v.1 x)]
  rw [abs_of_nonneg (sub_nonneg.mpr t)] at d
  linarith [le_max_left (u.1 x) (v.1 x)]

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
