/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurveyAbsolute

/-! # Choosing one plane for several time-dependent experiments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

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


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample


theorem range_mass : rangeMeasure.real univ = 2 * SI.light := by
  rw [rangeMeasure,measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Ioo]
  have := light_pos
  rw [max_eq_left (by linarith)]
  ring

structure Budget (f : ℝ → ℝ) (Q₀ : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ f z
  finite : Integrable f rangeMeasure
  mean : (∫ z, f z ∂rangeMeasure) ≤ (5/9)*Q₀ * (2*SI.light)

variable {Q₀ θ : ℝ} {f : ℝ → ℝ}

theorem Budget.tail (h : Budget f Q₀) (T : ℝ) :
    T * rangeMeasure.real {z | T ≤ f z} ≤ (5/9)*Q₀ * (2*SI.light) :=
  (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h.nonneg) h.finite T).trans h.mean

/-- A finite collection may involve different kinetic cutoffs or launches.
The common exceptional set has small length for a prescribed threshold. -/
theorem batch {ι : Type} [Fintype ι] {g : ι → ℝ → ℝ}
    (h : ∀ i, Budget (g i) Q₀) (T : ℝ) (p : 0 ≤ T) :
    T * rangeMeasure.real {z | ∃ i, T ≤ g i z} ≤
      Fintype.card ι * (5/9)*Q₀ * (2*SI.light) := by
  have e : {z | ∃ i, T ≤ g i z} = ⋃ i ∈ (Finset.univ : Finset ι), {z | T ≤ g i z} := by
    ext z
    simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le
    Finset.univ (fun i => {z | T ≤ g i z})) p).trans ?_
  rw [Finset.mul_sum]
  have k := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).tail T)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at k
  exact k.trans_eq (by ring)


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
