/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareCharged

/-! # Thermal contact decays at least quadratically in the rate scale -/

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

open WallBirth
variable {κ d : ℝ} {S : Set Space}

variable {Q E : Measure Book} {N F Nₑ Fₑ K β : ℝ} {A U : Set Space}

/-- Use a single barrier for both species. The two integrations against
the entry measures require only the actual initial support. -/
theorem quadratic (b : Cuts.Regular D) (q : Process D y i Q) (e : Process D y 2 E)
    (k : IsCompact A) (hd : 0 < d) (sep : ∀ x ∈ U, ∀ v ∈ A, d ≤ dist x v)
    (birth : Inheritance y K) (bal : Balance y) (hk : 0 ≤ K)
    (ini : ∀ᵐ z ∂Kinetic.sample D y i 0, z.2.1 ∈ A)
    (ele : ∀ᵐ z ∂Kinetic.sample D y 2 0, z.2.1 ∈ A)
    (hp : 0 < P) (si : Support D y i P) (se : Support D y 2 P)
    (ha : 0 < α) (hi : Rate y i α) (hb : 0 < β) (he : Rate y 2 β)
    (c : SquareBudget D y i N F) (ce : SquareBudget D y 2 Nₑ Fₑ) :
    arrivals Q U ≤ 2 * (squarePrice i P d (Process.slack K) N F / α ^ 2) +
      80 * K * (squarePrice 2 P d (Process.slack K) Nₑ Fₑ / β ^ 2) := by
  obtain ⟨_, j, r, _⟩ := gap_barriers k hd sep
  have g := (localized k hd).2
  obtain ⟨p, l, _⟩ := Process.slack_bounds hk
  have w := square_charge b q j.smooth g hd ⟨p, l⟩ j.range hi ha hp si c
  have t := square_charge b e j.smooth g hd ⟨p, l⟩ j.range he hb hp se ce
  refine t.transfer w b (j.smooth.continuous.pow 4) (fun _ => by positivity) hk birth bal
    (integral_eq_zero_of_ae ?_) (integral_eq_zero_of_ae ?_) ?_
  · filter_upwards [ele] with z h
    simp [(j.zero _ h).eq_of_nhds]
  · filter_upwards [ini] with z h
    simp [(j.zero _ h).eq_of_nhds]
  intro x h
  simp [(r _ h).eq_of_nhds]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
