/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentColumn

/-! # Passing absolute charge inventories through the local phase limit -/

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


theorem total (g : FinitePhase T L J G) :
    (∫ x, densityOf carrierWeight L G x ∂Maxwell.tube T J) =
      ∑ i, (∫ y, G i y ∂zone T J L) * carrierWeight i := by
  unfold densityOf
  rw [integral_finsetSum _ (fun i _ => ((g i).mul_const (carrierWeight i)).integral_prod_left)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_prod _ (g i),← integral_mul_const]
    simp only [integral_mul_const]

theorem volume_mass (g : FinitePhase T L J G)
    (b : ∀ i, Flat.Bulk T L J (fun n y => A n i y - G i y)) :
    Tendsto (fun n => ∫ x, densityOf carrierWeight L (A n) x ∂Maxwell.tube T J)
      atTop (𝓝 (∫ x, densityOf carrierWeight L G x ∂Maxwell.tube T J)) := by
  have f (n) : FinitePhase T L J (A n) := fun i =>
    (((b i).int n).add (g i)).congr (.of_forall fun _ => sub_add_cancel _ _)
  simp only [total (f _),total g]
  refine tendsto_finsetSum Finset.univ (fun i _ => Tendsto.mul_const (carrierWeight i) (f := fun n => ∫ y, A n i y ∂zone T J L) ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (b i).lim
  rw [dist_eq_norm,← integral_sub (f n i) (g i)]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
