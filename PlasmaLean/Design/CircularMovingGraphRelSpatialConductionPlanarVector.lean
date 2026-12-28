/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarBulk
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellCurrent

/-! # Local kinetic convergence controls the full vector conduction current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet Pulse.Discrepancy.Comparison
variable {J : Set Space} {F G : Fin 6 → XP → ℝ} {A : ℕ → Fin 6 → XP → ℝ}

/-- Physical current density at unit magnetic normalization. -/
def vectorCurrent (e L : ℝ) (F : Fin 6 → XP → ℝ) :=
  currentOf masses (charges e) L F

theorem vector_gap (f : FinitePhase T L J F) (g : FinitePhase T L J G) (e : ℝ) :
    (∫ x, ‖vectorCurrent e L F x - vectorCurrent e L G x‖ ∂Maxwell.tube T J) ≤
      ∑ i, |charges e i| * ∫ y, |F i y - G i y| ∂zone T J L := by
  let d (i : Fin 6) (y : XP) := F i y - G i y
  have a (i) : Integrable (d i) (zone T J L) := (f i).sub (g i)
  let cost (i : Fin 6) (x : Spacetime) :=
    |charges e i| * ∫ p in closedBall (0:Space) L, |d i (x,p)|
  have c (i) : Integrable (cost i) (Maxwell.tube T J) :=
    ((a i).abs.integral_prod_left).const_mul _
  have lim (i) : (∫ x, cost i x ∂Maxwell.tube T J) = |charges e i| * ∫ y, |F i y - G i y|
      ∂zone T J L := by
    unfold cost
    rw [integral_const_mul,integral_prod _ (a i).abs]
  simp_rw [← lim]
  rw [← integral_finsetSum _ (fun i _ => c i)]
  refine integral_mono_ae (((current_int f masses_pos (charges e)).sub
    (current_int g masses_pos (charges e))).norm)
    (integrable_finsetSum _ (fun i _ => c i)) ?_
  filter_upwards [ae_all_iff.mpr (fun i => (momentum_int f masses_pos (charges e) i).prod_right_ae),
    ae_all_iff.mpr (fun i => (momentum_int g masses_pos (charges e) i).prod_right_ae),
    ae_all_iff.mpr (fun i => (a i).prod_right_ae)] with x hf hg ha
  simp only [vectorCurrent,currentOf,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [chargeFlow] at hf hg
  rw [← integral_sub (hf i) (hg i)]
  apply (norm_integral_le_integral_norm _).trans
  unfold cost
  rw [← integral_const_mul]
  apply integral_mono (((hf i).sub (hg i)).norm) ((ha i).abs.const_mul _)
  intro p
  simp only [Pi.sub_apply,← sub_smul,norm_smul,Real.norm_eq_abs,d]
  conv_rhs => rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (V_bound (masses_pos i) p)) (abs_nonneg _)

/-- The estimate concerns the vector conduction current. The displacement
term would involve a time derivative of the electric field instead. -/
theorem vector_limit (g : FinitePhase T L J G)
    (b : ∀ i, Flat.Bulk T L J (fun n y => A n i y - G i y)) (e : ℝ) :
    Tendsto (fun n => ∫ x, ‖vectorCurrent e L (A n) x - vectorCurrent e L G x‖
      ∂Maxwell.tube T J) atTop (𝓝 0) := by
  have f (n) : FinitePhase T L J (A n) := by
    intro i
    exact (((b i).int n).add (g i)).congr (.of_forall fun _ => sub_add_cancel _ _)
  refine squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => vector_gap (f n) g e) ?_
  simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun i _ => ((b i).lim.const_mul |charges e i|))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
