/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftPatch

/-! # Exponential displacement bound relative to every thermal entry -/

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
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

/-- The event defining the cohort may use all initial marks, including
the birth time and momentum. The upper bound is proportional to the mass
of that cohort, with no loss from the spatial partition. -/
theorem from_origin (b : Cuts.Regular D) (q : Process D y i Q)
    (hp : 0 < P) (hd : 0 < d) (hm : 0 ≤ M) (hl : 1 ≤ l)
    (t : expPrice i P d M l ≤ α) (a : Rate y i α) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (e : ∀ t : I, MeasurableSet[available t] G) :
    (Q.restrict G).real (excursion (2 * d)) ≤ Q.real G * (3 * Real.exp (-l / 2)) := by
  have := q.finite
  let π : Kinetic.State → Space := fun z => z.2.1
  have k := (Kinetic.compact b y i 0 10).image (show Continuous π by unfold π; fun_prop)
  obtain ⟨s,c⟩ := k.elim_finite_subcover (fun x => ball x (d / 2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩)
  refine patch (r:=d / 2) s (fun _ g => one_cell b q hp hd hm hl t a h m g) e ?_
  filter_upwards [ae_restrict_of_ae q.histories] with z j
  have v : travel z 0 = z first := by simpa only [instant_first] using j.2.1 first
  have o := j.2.2.2.2.2.1 0 (by norm_num [I])
  rw [v] at o
  obtain ⟨x,a,h⟩ := mem_iUnion₂.mp (c (mem_image_of_mem π o))
  exact ⟨x,a,h⟩

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
