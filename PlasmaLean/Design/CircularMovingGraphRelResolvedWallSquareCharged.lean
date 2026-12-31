/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquarePrice

/-! # The same fourth power controls arrivals and marginals -/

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

variable {Q : Measure Book} {N F : ℝ}

theorem square_charge (b : Cuts.Regular D) (q : Process D y i Q)
    (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hd : 0 < d)
    (k : κ ∈ Ioc (0 : ℝ) 1) (e : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P)
    (u : Support D y i P) (j : SquareBudget D y i N F) :
    Process.Charged D y i Q (fun x => χ x ^ 4) κ
      (squarePrice i P d κ N F / α ^ 2) := by
  have ep := edge_bounds y i s g k e (pow_pos (gain_pos ha) 2) ha hp
  refine q.charged b (s.continuous.pow 4) (fun _ => by positivity)
    (trial_mem y i s κ ha P) (fun z _ => (ep z).1) (fun z _ => (ep z).2) ?_
  have t := integrate_square b s g hd (Ioc_subset_Icc_self k) e a ha hp u j.finite
  have ed := edge_nonneg P d k.1
  have pt := timePrice_nonneg i P hd
  have pf : 0 ≤ forcePrice P d := by unfold forcePrice; positivity
  have w := (WallBudget.residence b q).trans
    (mul_le_mul_of_nonneg_left j.entries (by norm_num))
  have n₁ := mul_le_mul_of_nonneg_left j.entries
    (show 0 ≤ 2 * (gain α ^ 2 * edge P d κ) by positivity)
  have n₂ := mul_le_mul_of_nonneg_right w
    (show 0 ≤ gain α ^ 2 * timePrice i P d by positivity)
  have n₃ := mul_le_mul_of_nonneg_left j.force
    (show 0 ≤ gain α ^ 2 * forcePrice P d by positivity)
  rw [← square_price_eq]
  linarith only [n₁, n₂, n₃, t]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
