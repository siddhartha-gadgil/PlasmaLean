/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionTests

/-! # First wall contacts with all births and removals included -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d K β : ℝ} {A U S : Set Space} {Q E : Measure Book}

def arrivals (Q : Measure Book) (U : Set Space) :=
  Q.real {z | ∃ t ∈ I, particlePosition z t ∈ U}

def charge (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Set Space)
    (P d α : ℝ) :=
  2 * (gain α * endpoint P d) * (incoming D y i 0 10).real univ +
    gain α * localCost D y i S P d

theorem ordered (k : IsCompact A) (hd : 0 < d) (x : Space) :
    outerCut A d x ≤ innerCut A d x := by
  obtain ⟨inb, outb, _⟩ := gap_barriers (U := ∅) k hd (by simp)
  by_cases m : x ∈ tsupport (outerCut A d)
  · rw [(inner_one hd x m).self_of_nhds]
    exact (outb.range x).2
  rw [(notMem_tsupport_iff_eventuallyEq.mp m).self_of_nhds]
  exact (inb.range x).1

/-- Using the two disjoint derivative strips this counts records meeting a
target at positive distance from the launch set. There is no lower bound
on that distance in terms of the pulse length or any particle speed. -/
theorem contact (b : Cuts.Regular D) (q : Process D y i Q) (e : Process D y 2 E)
    (k : IsCompact A) (hd : 0 < d) (sep : ∀ x ∈ U, ∀ v ∈ A, d ≤ dist x v)
    (birth : Inheritance y K) (bal : Balance y) (hk : 0 ≤ K)
    (ini : (∫ z, outerCut A d z.2.1 ∂Kinetic.sample D y i 0) = 0)
    (ele : (∫ z, innerCut A d z.2.1 ∂Kinetic.sample D y 2 0) = 0)
    (hp : 0 < P) (si : Support D y i P) (se : Support D y 2 P)
    (ha : 0 < α) (hi : Rate y i α) (hb : 0 < β) (he : Rate y 2 β) :
    arrivals Q U ≤ charge D y i (outerStrip A d) P d α +
      K * 10 * charge D y 2 (innerStrip A d) P d β := by
  obtain ⟨g, h, full, _⟩ := gap_barriers k hd sep
  obtain ⟨u, v⟩ := localized k hd
  obtain ⟨m, n⟩ := compact_strips k d
  have x := test_bound b si v n.measurableSet h.smooth hi hd ha hp
  have z := test_bound b se u m.measurableSet g.smooth he hd hb hp
  exact q.transport e b g.smooth.continuous h.smooth.continuous
    (fun x => (h.range x).1) (ordered k hd) hk birth bal
    (fun x hx => (full x hx).self_of_nhds.ge) ele ini z x

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
