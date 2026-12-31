/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftLived

/-! # Quantitative spatial variance for every thermal law with covariance -/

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

variable {η : ℝ}

/-- Total squared displacement, over complete histories of all entrants. -/
def totalSquare (Q : Measure Book) := ∫ z, ‖shift z‖ ^ 2 ∂Q

def tracePrice (i : Fin 4) (P M : ℝ) :=
  10 * (P ^ 3 * SI.light ^ 2) + 6 * allowance i P M ^ 2 + 20 * P ^ 2 * SI.light ^ 2

theorem tracePrice_nonneg (i : Fin 4) (hp : 0 < P) (M : ℝ) : 0 ≤ tracePrice i P M := by
  unfold tracePrice
  positivity

/-- Birth-to-termination spatial MSD times the scattering parameter
equals the occupied momentum moment up to a uniform square-root error,
in unnormalised units. This is intrinsic to the angular operator. -/
theorem spatial_variance (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P) (hm : 0 ≤ M) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (u : 0 < η) (l : η ≤ 1) (w : α⁻¹ ≤ η ^ 2) :
    |α * totalSquare Q - (∫ z, diffusivity i z.2.2 ∂occupied D y i 0 10)| ≤
      tracePrice i P M * Q.real univ * η := by
  have c := shift_cost o q a ha hp hm h m u l w
  have d := tracer_error o q a ha hp (inv_pos.mpr ha) h
  have p := tracer_upper o q a ha hp (inv_pos.mpr ha) h
  rw [mul_sub] at c
  have r : α⁻¹ ≤ η := w.trans (by rw [sq]; exact mul_le_of_le_one_right u.le l)
  unfold totalSquare
  refine (abs_sub_le _ (α * ∫ z, jumpTrace y i α α⁻¹ P z ∂Q) _).trans
    ((add_le_add c d).trans ?_)
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_left p _) u.le)
    (show Q.real univ * 10 * (2 * α⁻¹ * P ^ 2 * SI.light ^ 2) ≤
      Q.real univ * 10 * (2 * η * P ^ 2 * SI.light ^ 2) by gcongr)) ?_
  unfold tracePrice
  exact le_of_eq (by ring)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
