/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProbeLimit
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionSI

/-! # Conduction current of a metered run and its regularizations -/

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
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


private theorem physical_weight (e : ℝ) (y : Species.Momentum) :
    readE (Species.weight masses (charges e) y) =
      charges e y.1 • V (masses y.1) y.2 := by
  have h (x : Space) : readE (Species.electric x) = x := by
    ext i
    fin_cases i <;> rfl
  rw [Species.weight,map_smul,h]

/-- With the velocity-support bound there is no truncation error. -/
theorem kinetic_eq {f : Total}
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) (e : ℝ) :
    ∀ᵐ x, kineticCurrent e L f x =
      readE (Species.current masses (charges e) masses_pos f x) := by
  filter_upwards [Species.current_eq masses (charges e) masses_pos f,
    (Species.weighted_int masses (charges e) masses_pos f).prod_right_ae,
    Measure.ae_ae_of_ae_prod off] with x eq int a
  change Integrable (fun y => f (x,y) • Species.weight masses (charges e) y) Species.μ at int
  rw [eq,← readE.integral_comp_comm int]
  have b := readE.integrable_comp int
  rw [integral_prod _ b,integral_count]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [species_ae a i] with p hp
  rw [map_smul,physical_weight]
  by_cases h : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hp h,zero_smul]

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

/-- At a fixed device scale the velocity moments of the actual
regularizations converge almost everywhere to the certified current
of the metered solution. -/
theorem meter_limit :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ x,
      Tendsto (fun n => kineticCurrent (chargeUnit ε) L
        ((r.run.run (r.run.z n)).f t) x) atTop (𝓝 (density r t x)) := by
  filter_upwards [r.run.sample.moments masses (charges (chargeUnit ε)) masses_pos,
    r.traces.slices,ae_restrict_mem measurableSet_Ioc] with t s tr ht
  have eq (n : ℕ) : ∀ᵐ x : Space, (r.run.run n).time = 10 →
      kineticCurrent (chargeUnit ε) L ((r.run.run n).f t) x =
        readE (Species.current masses (charges (chargeUnit ε)) masses_pos
          ((r.run.run n).f t) x) := by
    by_cases p : (r.run.run n).time = 10
    · have cap := r.run.sample.cap n t (by rw [p]; exact Ioc_subset_Icc_self ht)
      exact (kinetic_eq cap _).mono fun _ h _ => h
    exact .of_forall fun _ h => (p h).elim
  filter_upwards [s,tr,ae_all_iff.mpr eq] with x k g h
  rw [density,g]
  simp only [zero_add] at k
  refine (readE.continuous.continuousAt.tendsto.comp k).congr' ?_
  filter_upwards [r.run.sample.mono.tendsto_atTop.eventually r.run.full] with n hn
  exact (h (r.run.z n) hn).symm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
