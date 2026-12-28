/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarPrimitive

/-! # Identification with the physical transverse current -/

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

theorem current_cell {u : Cell} (s : Kinetic.Supported L u) (e : ℝ) :
    Kinetic.flowAt e u 1 = ∑ i, charges e i * integralTest (input L i) u := by
  let w (y : Species.Momentum) := Kinetic.velocity y 1 * Kinetic.chargeTest e y
  have c : Continuous w := continuous_prod_of_discrete_left.mpr fun i =>
    ((PiLp.continuous_apply 2 _ 1).comp (V_smooth (masses_pos i)).continuous).mul continuous_const
  have j : Integrable (fun y => u y * w y) Species.μ := by
    apply (memLp_one_iff_integrable.mp (Lp.memLp u)).mul_bdd c.aestronglyMeasurable (c:=‖charges e‖)
    filter_upwards with y
    unfold w
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((PiLp.norm_apply_le _ _).trans (V_bound (masses_pos y.1) y.2))).trans
      (norm_le_pi_norm (charges e) y.1)
  rw [← Kinetic.current_coord]
  change (∫ y, u y * w y ∂Species.μ) = _
  unfold Species.μ at j ⊢
  rw [integral_prod _ j,integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [input,test_place,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [species_ae s i] with p hp
  by_cases k : p ∈ closedBall (0:Space) L
  · simp only [w,Kinetic.velocity,Kinetic.chargeTest,(velocity_local k i).eq_of_nhds]
    ring
  simp [hp k]

theorem current_phase {g : Densities} (b : PhaseBox C g) (e L : ℝ) (z : ℝ × ℝ) :
    Kinetic.current e L g z 1 = ∑ i, charges e i * integralTest (input L i) (cellsOf L g z) := by
  apply current_cell
  filter_upwards [b.data z L] with y hy n
  rw [hy,crop,indicator_of_notMem (show y ∉ allSlots L from fun w => n w.2)]

/-- Current integrated over the open, moving light cone at the given
time. This is a raw section of the current of the self-consistent model. -/
def signal (e L : ℝ) (g : Densities) (t : ℝ) :=
  ∫ x in Ioo (-t) t, Kinetic.current e L g (t,x) 1

variable (r : Realization T e M P D Z L d par angle H l r₀)

/-- The kinetic right-hand side recovers the transverse conduction
current itself, without extracting a value on either characteristic. -/
theorem current_trace (a : Launch l L) (b : Launch r₀ L) (v : Untouched r)
    (pulse : T ≤ 10) :
    let g := linePhase r.b r.g
    signal e L g =ᵐ[volume.restrict (Ioc 0 T)] drive d par e L angle H g := by
  intro g
  have u := ae_all_iff.mpr (fun i => trace_integral r a b v pulse i)
  filter_upwards [u] with t ht
  have j (i : Fin 6) (_ : i ∈ Finset.univ) := (ht i).1.integrable.const_mul (charges e i)
  rw [signal,drive]
  have q : PhaseBox r.C g := r.solution.bounds.phase
  simp_rw [current_phase q]
  rw [integral_finsetSum _ j]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(ht i).2]

theorem current_continuous (a : Launch l L) (b : Launch r₀ L) (v : Untouched r)
    (pulse : T ≤ 10) :
    ContinuousOn (drive d par e L angle H (linePhase r.b r.g)) (Icc 0 T) := by
  have k (i) (_ : i ∈ Finset.univ) := continuousOn_const (c:=charges e i) |>.mul
    (prefix_cont r.pt.le (speed_law r a b i).source.integral_prod_left)
  refine (continuousOn_finsetSum _ k).congr ?_
  intro t ht
  exact Finset.sum_congr rfl fun i _ => congrArg (charges e i * ·)
    (local_integral r a b v pulse i ht).symm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
