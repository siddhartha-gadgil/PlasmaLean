/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarRepresents

/-! # An absolute charge column for either planar limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction
open PlanarResponse PlanarResponse.Opening
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet Pulse.Discrepancy.Comparison
variable {J : Set Space} {F G : Fin 6 → XP → ℝ} {A : ℕ → Fin 6 → XP → ℝ}

variable {G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {T₀ : ℕ → ℝ} {b : ℕ → Space} {η : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {S : ℝ}
    {s : Rel.Transfer.Sensors}


variable (r : Realization T e M P D Z L d par angle H l r₀)

def profile (z : ℝ × ℝ) :=
  ∑ i, ∫ p in closedBall (0:Space) L, linePhase r.b r.g i z p * carrierWeight i

theorem profile_nonneg (z : ℝ × ℝ) : 0 ≤ profile r z :=
  Finset.sum_nonneg fun i _ => integral_nonneg fun p =>
    mul_nonneg (r.solution.bounds.phase.pos i z p) (abs_nonneg _)

theorem profile_meas : Measurable (profile r) ∧ ∃ C, ∀ t s, ‖profile r (t,s)‖ ≤ C := by
  have b := r.solution.bounds.phase
  let V := closedBall (0:Space) L
  let f := fun i (z : ℝ × ℝ) p => linePhase r.b r.g i z p * carrierWeight i
  have m (i) : Measurable (fun z => ∫ y in V, f i z y) :=
    ((b i).1.mul measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => m i),
    ∑ i, (r.C * ‖carrierWeight i‖) * volume.real V,fun s z => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall (0:Space) L).measure_lt_top ?_
  intro y _
  rw [norm_mul,Real.norm_of_nonneg (b.pos _ _ _)]
  exact mul_le_mul_of_nonneg_right ((b _).2 _ _).2 (norm_nonneg _)


theorem on_column (a : Coordinates) {n : Space} (axis : ∀ y, a.axial y = ⟪y,n⟫)
    (compact : IsCompact J) :
    (∫ x, densityOf carrierWeight L (Plane.phases r a) x ∂Maxwell.tube T J) =
      column T J n (profile r) := by
  rw [Actual.cylinder_eq compact (density_int (Plane.finite_phase r a compact T L) _)]
  refine integral_congr_ae (ae_of_all _ (fun t =>
    integral_congr_ae (ae_of_all _ (fun x => ?_))))
  change densityOf _ _ _ (WithLp.toLp 2 (t,x)) = profile r (t,⟪x,n⟫)
  rw [← axis x,densityOf,profile]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← (Plane.map_ball a L).integral_comp a.O.toMeasurableEquiv.measurableEmbedding
    (fun p => linePhase r.b r.g i (t,a.axial x) p * carrierWeight i)]
  refine setIntegral_congr_fun measurableSet_closedBall (fun p hp => ?_)
  exact congrArg (· * carrierWeight i) (Plane.on_ball r a i (WithLp.toLp 2 (t,x)) hp)


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
