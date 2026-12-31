/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroPeak
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroCost

/-! # Conditional bounds for the angular variance on the active time interval -/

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
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

theorem noise_price (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (h : u ∈ tests y i) (g : ∀ t : I, MeasurableSet[available t] G)
    (k : 0 ≤ B) (v : ∀ᵐ z ∂occupied D y i 0 10, |rateCov y i u u z| ≤ B) :
    (∫ z in G, jump u z ^ 2 ∂Q) ≤ Q.real G * (10 * B) := by
  have := q.finite
  have c := q.covariance _ h _ h clockZero WallDiffusion.clockEnd
    (show (0:ℝ) ≤ 10 by norm_num) G (g _)
  have f : (∫ z in G, jump u z ^ 2 ∂Q) =
      ∫ z in G, (∫ s in lived z, rateCov y i u u (travel z s)) ∂Q := by
    simp only [jump, sq]
    rw [c]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae q.toProcess.support] with z hz
    exact congrArg (fun s => ∫ t in s, rateCov y i u u (travel z t))
      (inter_eq_self_of_subset_right hz)
  rw [f, mul_comm]
  have j := ae_restrict_of_ae (s:=G) (interval_error o q.toProcess k v)
  simp only [← Real.norm_eq_abs] at j
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const j)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
