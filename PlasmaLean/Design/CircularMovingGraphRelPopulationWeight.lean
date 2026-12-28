/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionDisk

/-! # Conserved species counts for reacting distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


/-- A linear statistic of the six occupation numbers. -/
def countMoment (w : Fin 6 → ℝ) (u : Cell) := ∫ p, u p * w p.1 ∂Species.μ

theorem moment_int (w : Fin 6 → ℝ) (u : Cell) :
    Integrable (fun p => u p * w p.1) Species.μ :=
  (L1.integrable_coeFn u).mul_bdd
    (((measurable_of_countable w).comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun y => norm_le_pi_norm _ y.1)

theorem moment_cont (w : Fin 6 → ℝ) : Continuous (countMoment w) :=
  (integralTest_lip (φ:=fun p => w p.1)
    ((measurable_of_countable w).comp measurable_fst)
    (norm_nonneg w) (fun p => norm_le_pi_norm _ p.1)).continuous

theorem moment_eq (w : Fin 6 → ℝ) (u : Cell) :
    countMoment w u = ∑ i : Fin 6, rawCount u i * w i := by
  rw [countMoment,integral_prod _ (moment_int w u),integral_count]
  simp only [integral_mul_const,rawCount]

theorem moment_zero (w : Fin 6 → ℝ) : countMoment w 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  simp

/-- Both the total number and the unsigned charge in elementary units
are conserved by the sources and equal twice the reference electron
density in either homogeneous zone. -/
structure CountLaw (w : Fin 6 → ℝ) : Prop where
  source : ∀ (b : Calibrated) {P : Parameters} {M L : ℝ} {u : Cell}, Packed P M L u →
    (∫ y, rawLaw b P u y * w y.1 ∂Species.μ) = 0
  radial : ∀ {a : Rel.Kernel.Preparation} {c N : ℝ} (z : Rel.Kernel.Zone a c N)
    {t : ℝ}, t ∈ Icc (0:ℝ) 10 → countMoment w ((Column.inventory z).cell t) = 2*N

theorem total_law : CountLaw (fun _ => 1) where
  source b _ _ _ _ p := by
    have i := ((Operation.cover p).test b (φ:=fun _ => 1)
      (fun _ => continuous_const (y:=(1:ℝ)))).1
    obtain ⟨d,t,e,a,h,n⟩ := Operation.counts b p
    rw [integral_prod _ i,integral_count]
    simp only [integral_mul_const,Fin.sum_univ_succ]
    norm_num [d,t,e,a,h,n]
    ring
  radial := by
    intro a c N z t ht
    have j : Column.Measurements z ((Column.inventory z).cell t) t := (Column.inventory z).test ht
    obtain ⟨k,l⟩ := j.nuclei ht
    have n : rawCount ((Column.inventory z).cell t) 5 = N*z.s.burn t := by
      rw [j.number]
      change N*(z.neutral t).real univ = _
      rw [(z.emissions ht).2.1]
    rw [moment_eq]
    norm_num [Fin.sum_univ_succ,j.electron ht,n]
    linarith only [k,l]

end Conduction

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
