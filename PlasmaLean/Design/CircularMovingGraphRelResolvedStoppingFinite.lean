/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridProcess

/-! # First crossings on finite time grids -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical

namespace Stopping

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] [LinearOrder ι] {ℱ : Filtration ι m}
  {X M : ι → Ω → ℝ} {B : Ω → ℝ} {c : ℝ} {b : ι}

/-- Add one latest time to a finite grid. The only extra charge is
over paths whose first threshold crossing occurs at that label. -/
theorem first_charge (h : Martingale M ℱ μ) (k : Integrable B μ)
    {a : ι} (t : a ≤ b) {D : Set Ω} (d : MeasurableSet[ℱ a] D)
    (y : ∀ᵐ z ∂μ, z ∈ D → c ≤ M a z + B z) :
    c * μ.real D ≤ ∫ z in D, M b z + B z ∂μ := by
  have r : (∫ _z in D, c ∂μ) ≤ ∫ z in D, M a z + B z ∂μ :=
    integral_mono_ae (integrable_const _) ((h.integrable a).add k).restrict
      ((ae_restrict_iff' (ℱ.le a _ d)).mpr y)
  rw [integral_add (h.integrable b).restrict k.restrict,← h.setIntegral_eq t d]
  rw [setIntegral_const,smul_eq_mul,mul_comm,integral_add (h.integrable a).restrict k.restrict] at r
  exact r

theorem finite (h : Martingale M ℱ μ) (k : Integrable B μ) (t : ∀ a, a ≤ b)
    {D : ι → Set Ω} (d : ∀ a, MeasurableSet[ℱ a] (D a))
    (y : ∀ a, ∀ᵐ z ∂μ, z ∈ D a → c ≤ M a z + B z) (s : Finset ι) :
    c * μ.real (⋃ a ∈ s, D a) ≤ ∫ z in ⋃ a ∈ s, D a, M b z + B z ∂μ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s g ih =>

    let U := ⋃ x ∈ s, D x
    have u : MeasurableSet[ℱ a] U :=
      MeasurableSet.biUnion s.countable_toSet (fun x m => ℱ.mono (g x m).le _ (d x))
    have v := (d a).diff u
    have z : c * μ.real (D a \ U) ≤ ∫ x in D a \ U, M b x + B x ∂μ := by
      apply first_charge h k (t a) v
      filter_upwards [y a] with x i l
      exact i l.1
    have q : (⋃ x ∈ insert a s, D x) = U ∪ (D a \ U) := by
      ext x
      simp [U]
      exact or_comm
    have l : Disjoint U (D a \ U) := disjoint_left.mpr fun _ i j => j.2 i
    have m := ℱ.le a _ v
    have j : Integrable (fun z => M b z + B z) μ := (h.integrable b).add k
    rw [q,measureReal_union l m (measure_ne_top μ _) (measure_ne_top μ _),mul_add,setIntegral_union l m j.integrableOn j.integrableOn]
    exact add_le_add ih z

end Stopping

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
