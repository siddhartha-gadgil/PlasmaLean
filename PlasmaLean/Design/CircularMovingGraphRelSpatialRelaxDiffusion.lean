/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxTrial

/-! # Resolving the singular collision term at every measured time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M Q t : ℝ} {i : Fin 6}

open Bath

variable (w : Window) (n : ℕ) (E : Space)

theorem angular_cell (ht : t ∈ Icc (0:ℝ) 10) (x : Space) (v : Cell)
    (α : Fin 6 → ℝ) (i : Fin 6) (a : Space → ℝ) :
    let h := fun j => w.component j (masses i) E
    cellLap (trial i a (h n)) (fun j z => α j/z^3) (WithLp.toLp 2 (t,x)) v =
      -(w.strength (α i)) * (a x * sample i (h n) v - a x * sample i (h (n+1)) v) := by
  intro h
  have k (j) := sample_finite (h j) (w.component_compact _ _ _)
    (w.component_smooth j (masses_pos i) E).continuous v i
  rw [cellLap,Finset.sum_eq_single i]
  · unfold sample
    rw [← mul_sub,← integral_sub (k n) (k (n+1)),← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    have e : (fun u => trial i a (h n) i (t,x,u)) = fun u => a x * h n u :=
      funext fun u => (trial_near ht i a (h n) x u).eq_of_nhds
    change v (i,p) * (α i/‖p‖^3 * AngleTest.lap (fun u => trial i a (h n) i (t,x,u)) p) = _
    rw [e,lap_const,mul_left_comm (α i/‖p‖^3) (a x),w.angular]
    dsimp only [h]
    ring
  · intro j _ ne
    simp [cellTest,trial,ne,AngleTest.lap,AngleTest.curve,Function.comp_def]
  simp

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
