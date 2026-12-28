/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarExpanding

/-! # Continuous velocity averages determine the measured carrier count -/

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
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


variable {Y : Fin 6 → Spacetime → Space → ℝ} {a : Spacetime}

/-- Carrier mass at a spacetime point, evaluated before extension from the cap. -/
def localStock (L : ℝ) (Y : Fin 6 → Spacetime → Space → ℝ) (a : Spacetime) :=
  ∑ i, Local.average (Average.ν L) (fun _ => carrierWeight i) (Y i) a

theorem stock_eq (h : OnBall par s L (fun i => Y i a)) :
    localStock L Y a = carriers (cellsOf L Y a) := by
  unfold localStock carriers countMoment
  rw [integral_prod _ (carrier_int _),integral_count]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Local.average,Average.ν,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [species_ae h.cell i] with p hp
  unfold cellsOf
  rw [hp,crop]
  by_cases k : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,k⟩),indicator_of_mem k]
    exact mul_comm _ _
  · rw [indicator_of_notMem (show (i,p) ∉ allSlots L from fun m => k m.2),
      indicator_of_notMem k,zero_mul]

theorem stock_cap (h : OnBall par s L (fun i => Y i a)) :
    ‖localStock L Y a‖ ≤
      ∑ i, (‖carrierWeight i‖ * s.v.M) * volume.real (closedBall (0:Space) L) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine norm_setIntegral_le_of_norm_le_const_ae
    (isCompact_closedBall (0:Space) L).measure_lt_top ?_
  filter_upwards [h.box i] with p hp
  rw [norm_mul,Real.norm_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _)

theorem stock_meas (m : ∀ i, Measurable (Function.uncurry (Y i))) :
    Measurable (localStock L Y) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact ((m i).const_mul (carrierWeight i)).stronglyMeasurable.integral_prod_right'.measurable
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
