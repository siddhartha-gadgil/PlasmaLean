/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpTime

/-! # Negative drift for an exponentially weighted kinetic test -/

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
variable {d l : ℝ} {S : Set Space}


/-- The spatial barrier is tilted forward and discounted in laboratory
time. The negative drift pays for the subsequent generation of particles. -/
theorem exponential_test {Q : Measure Book} (b : Cuts.Regular D) (q : Process D y i Q)
    (s : ContDiff ℝ ∞ χ) (g : Localized χ S d) (hp : 0 < P)
    (hd : 0 < d) (hm : 0 ≤ M) (hl : 1 ≤ l) (t : expPrice i P d M l ≤ α)
    (a : Rate y i α) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M) :
    Process.Discount D y i Q (barrierExp l χ) (l / 40) := by
  have u := zero_le_one.trans hl
  have r := (expPrice_pos i hp hd hm u).trans_le t
  have k : baseExp y i χ l α P ∈ tests y i :=
    corrected_mem y i (rising_smooth s l) α (gain_pos r) _
  refine q.discount b (Ledger.timed k (timeFactor_smooth l)) (barrierExp_cont s l)
    (fun _ => (barrierExp_pos _ _ _).le) (by positivity) ?_ ?_
  · intro z _
    obtain ⟨v,w⟩ := base_compare y s g hp hd hm u t z
    have n : 0 ≤ timeFactor l z.1 := (Real.exp_pos _).le
    dsimp only [barrierExp]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left v n, mul_le_mul_of_nonneg_left w n]
  filter_upwards [h, m] with z hz j
  have v := (base_compare y s g hp hd hm u t z).1
  have w := base_drift s g hp hd hm hl t a z hz j
  have n : 0 ≤ timeFactor l z.1 := (Real.exp_pos _).le
  dsimp only [barrierExp]
  rw [timeFactor_deriv]
  linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg u n), mul_le_mul_of_nonneg_left w n]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
