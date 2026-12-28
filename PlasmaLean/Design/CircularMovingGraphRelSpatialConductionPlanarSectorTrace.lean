/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorDrift

/-! # A continuous representative of the current normal to a moving fan -/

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

variable (r : Realization T e M P D Z L d par angle H l r₀)

theorem normal_integral (a : Launch l L) (b : Launch r₀ L) (v : Untouched r)
    (pulse : T ≤ 10) (i : Fin 6) :
    let g := linePhase r.b r.g
    ∀ᵐ h ∂volume.restrict (Ioc 0 T),
      IntegrableOn (fun y => integralTest (normalInput L i) (cellsOf L g (h,y))) (Ioo (-h) h) ∧
      (∫ y in Ioo (-h) h, integralTest (normalInput L i) (cellsOf L g (h,y))) =
        prefixIntegral (sectionMean (normalTerm r i)) h := by
  intro g
  have m := normal_law r a b i
  filter_upwards [m.law,m.values.prod_right_ae,
    Measure.ae_ae_of_ae_prod (normal_state r v pulse i),ae_restrict_mem measurableSet_Ioc]
    with t j u y ht
  have w : (fun x => Change.state L g (normalInput L i) instrument (t,x)) =ᵐ[volume]
      (Ioo (-t) t).indicator (fun x => integralTest (normalInput L i) (cellsOf L g (t,x))) := y
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp (u.congr w),?_⟩
  rw [← integral_indicator measurableSet_Ioo,← integral_congr_ae w]
  rw [representative,zero_add] at j
  exact j

def normalTrace (t : ℝ) :=
  ∑ i : Fin 6, charges e i * prefixIntegral (sectionMean (normalTerm r i)) t

/-- The kinetic right-hand side recovers the normal conduction
current itself, without extracting a value on either characteristic. -/
theorem normal_trace_law (a : Launch l L) (b : Launch r₀ L) (v : Untouched r)
    (pulse : T ≤ 10) :
    let g := linePhase r.b r.g
    normalSignal e L g =ᵐ[volume.restrict (Ioc 0 T)] normalTrace r := by
  intro g
  have u := ae_all_iff.mpr (fun i => normal_integral r a b v pulse i)
  filter_upwards [u] with t ht
  have j (i : Fin 6) (_ : i ∈ Finset.univ) := (ht i).1.integrable.const_mul (charges e i)
  rw [normalSignal,normalTrace]
  have q : PhaseBox r.C g := r.solution.bounds.phase
  simp_rw [normal_current_phase q]
  rw [integral_finsetSum _ j]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,(ht i).2]

theorem normal_trace_cont (a : Launch l L) (b : Launch r₀ L) :
    ContinuousOn (normalTrace r) (Icc 0 T) := by
  have k (i) (_ : i ∈ Finset.univ) := continuousOn_const (c:=charges e i) |>.mul
    (prefix_cont r.pt.le (normal_law r a b i).source.integral_prod_left)
  exact continuousOn_finsetSum _ k

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
