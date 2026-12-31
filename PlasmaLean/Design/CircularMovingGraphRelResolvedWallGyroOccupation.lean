/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroReach

/-! # Maximal displacement in terms of two occupation integrals -/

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

/-- Drift and noise can be estimated separately. Neither integrand
needs a pointwise upper bound. -/
theorem occupation (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (h : u ∈ tests y i) (c : Continuous χ) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, |u.1 z - χ z.2.1| ≤ C)
    (l : 0 < L) (k : 0 < t) :
    Q.real (crosses χ (2 * C + L + t)) ≤
      (∫ z, |u.2.1 z| ∂occupied D y i 0 10) / L +
      (∫ z, rateCov y i u u z ∂occupied D y i 0 10) / t ^ 2 := by
  have := q.finite
  let S := crosses χ (2 * C + L + t)
  let E := {z | L ≤ Process.allowance 0 u z}
  have j : S ⊆ E ∪ (S \ E) := by grind
  apply ((measureReal_mono j).trans (measureReal_union_le _ _)).trans
  apply add_le_add
  · have w : 0 ≤ᵐ[Q] Process.allowance 0 u :=
      ae_of_all _ fun _ => add_nonneg le_rfl (integral_nonneg fun _ => norm_nonneg _)
    have d := mul_meas_ge_le_integral_of_nonneg w (q.toProcess.allowance_int o h 0) L
    rw [q.toProcess.allowance_mean o h, mul_zero, zero_add, mul_comm] at d
    exact (le_div_iff₀ l).mpr d
  rw [le_div_iff₀ (sq_pos_of_pos k), ← jump_variance o q h]
  have g (a : I) : MeasurableSet[available a] (univ : Set Book) := MeasurableSet.univ
  have r : ∀ᵐ z ∂Q.restrict univ, z ∈ S \ E → ∃ a, t < |centered u a z| := by
    rw [Measure.restrict_univ]
    filter_upwards [trajectory o q.toProcess h c p e, integrated_allowance o q.toProcess h]
      with z f b
    rintro ⟨⟨a, d⟩, m⟩
    have w : Process.allowance 0 u z < L := lt_of_not_ge m
    exact ⟨a, by linarith only [w, d, f a, b a]⟩
  simpa only [Measure.restrict_univ, setIntegral_univ] using maximal q h g k r

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
