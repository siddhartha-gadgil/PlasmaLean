/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionDisk

/-! # Absolute charge carriers conserved by every local source -/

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


/-- Absolute charge in elementary charge units per reference electron.
Both helium populations count twice and neutrons contribute zero. -/
def carrierWeight (i : Fin 6) := |charges 1 i|

def carriers (u : Cell) := ∫ p, u p * carrierWeight p.1 ∂Species.μ

theorem carrier_int (u : Cell) :
    Integrable (fun p => u p * carrierWeight p.1) Species.μ :=
  (L1.integrable_coeFn u).mul_bdd
    (((measurable_of_countable carrierWeight).comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun y => norm_le_pi_norm _ y.1)

theorem carriers_cont : Continuous carriers :=
  (integralTest_lip (φ:=fun p => carrierWeight p.1)
    ((measurable_of_countable carrierWeight).comp measurable_fst)
    (norm_nonneg carrierWeight) (fun p => norm_le_pi_norm _ p.1)).continuous

theorem carriers_eq (u : Cell) :
    carriers u = rawCount u 0 + rawCount u 1 + rawCount u 2 +
      2 * (rawCount u 3 + rawCount u 4) := by
  rw [carriers,integral_prod _ (carrier_int u),integral_count]
  simp only [integral_mul_const,rawCount,Fin.sum_univ_succ]
  norm_num [carrierWeight,charges]
  ring

theorem carriers_zero : carriers 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  simp

variable {P : Parameters} {M L t : ℝ}

theorem homogeneous_carriers {N : ℝ} (z : Rel.Kernel.Zone a c N)
    (ht : t ∈ Icc 0 10) :
    carriers ((Column.inventory z).cell t) = 2*N := by
  have j : Column.Measurements z ((Column.inventory z).cell t) t := (Column.inventory z).test ht
  obtain ⟨k,l⟩ := j.nuclei ht
  rw [carriers_eq,k,l,j.electron ht]
  ring

/-- Reaction products, fast-to-slow transfer, and the electron controller
conserve the absolute charge moment separately from signed charge. -/
theorem carrier_source (b : Calibrated) {u : Cell} (p : Packed P M L u) :
    (∫ y, rawLaw b P u y * carrierWeight y.1 ∂Species.μ) = 0 := by
  have i := ((Operation.cover p).test b (φ:=fun y => carrierWeight y.1)
    (fun i => continuous_const (y:=carrierWeight i))).1
  obtain ⟨d,t,e,a,h,_⟩ := Operation.counts b p
  rw [integral_prod _ i,integral_count]
  simp only [integral_mul_const,Fin.sum_univ_succ]
  norm_num [carrierWeight,charges,d,t,e,a,h]
  ring

open Sample
def absoluteProbe (D : ℝ) (a : Space → ℝ) : Pulse.Weight :=
  fun i => Spatial.select D i a (fun _ => carrierWeight i) i

theorem absolute_test (D : ℝ) {a : Space → ℝ} (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    Pulse.Test (absoluteProbe D a) ∧ ∀ i, ContDiff ℝ 2 (absoluteProbe D a i) := by
  have h (i : Fin 6) := Spatial.select_test (i:=i) D ca ka
    (show ContDiff ℝ ∞ (fun _ : Space => carrierWeight i) from contDiff_const)
  exact ⟨⟨fun i => (h i).1.cont i,fun i => (h i).1.supp i⟩,fun i => (h i).2 i⟩

theorem absolute_pair {D : ℝ} (a : Space → ℝ) (ht : t ∈ Icc (0:ℝ) 10) (x : Space)
    (v : Species.Momentum → ℝ)
    (off : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → v y = 0) :
    (∫ y, v y * cellTest (absoluteProbe D a) (WithLp.toLp 2 (t,x)) y ∂Species.μ) =
      a x * ∫ y, v y * carrierWeight y.1 ∂Species.μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [off] with y h
  by_cases d : y.2 ∈ ball (0:Space) D
  · have l := (Spatial.select_local (i:=y.1) (a:=a)
      (h:=fun _ => carrierWeight y.1) ht x d).eq_of_nhds
    change v y * Spatial.select D y.1 a (fun _ => carrierWeight y.1) y.1 (t,x,y.2) = _
    rw [l]
    ring
  rw [h d,zero_mul,zero_mul,mul_zero]


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
