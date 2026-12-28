/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMesh
public import Mathlib.MeasureTheory.Function.Floor

/-! # Causal phase readouts from the rational history -/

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

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

/-- A jointly measurable phase reconstruction, computed using only the
history at or before the given observation time. -/
def readout (n : ℕ) (z : Book × ℝ) : State := z.1 (preceding n z.2)

/-- The map is Borel on the whole history and time space. -/
theorem readout_meas (n : ℕ) : Measurable (readout n) := by
  have e : Measurable (fun q : Book × ℕ => q.1 (tick n (q.2-1))) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply (tick n (j-1))
  have m : Measurable (fun q : Book × ℝ => q.2 * (n+1)) := measurable_snd.mul measurable_const
  exact e.comp (measurable_fst.prodMk (Measurable.nat_ceil m))

/-- Sampling a nonnegative instant uses only earlier observations. -/
theorem preceding_le (n : ℕ) (v : 0 ≤ t) : instant (preceding n t) ≤ t := by
  let j := ⌈t * (n+1)⌉₊
  have r : (↑(j-1) : ℝ) ≤ t * (n+1) := by
    by_cases k : j = 0
    · rw [k,Nat.zero_sub,Nat.cast_zero]
      positivity
    exact ((Nat.ceil_eq_iff k).mp (show ⌈t * (n+1)⌉₊ = j from rfl)).1.le
  change instant (tick n (j-1)) ≤ t
  simp only [instant,tick]
  push_cast
  exact (min_le_left _ _).trans ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr r)

/-- Stopping the record after a later instant has no effect on a readout. -/
theorem readout_through (n : ℕ) (z : Book) (v : 0 ≤ t) (h : t ≤ instant a) :
    readout n (through a z,t) = readout n (z,t) := by
  change z (min (preceding n t) a) = _
  rw [min_eq_left (instant_le.mp ((preceding_le n v).trans h))]
  rfl

/-- The predicted phase from the history and the clock of a mark. -/
def predicted (n : ℕ) (z : Marked) := readout n (z.1,z.2.1)

/-- The prediction is measurable and uses only the time of the mark. -/
theorem predicted_meas (n : ℕ) : Measurable (predicted n) :=
  (readout_meas n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- The prediction reads the left label of each half-open interval. -/
theorem predicted_eq {j : ℕ} (h : j < 10*(n+1)) (z : Marked)
    (m : z ∈ during (instant (tick n j)) (instant (tick n (j+1)))) :
    predicted n z = z.1 (tick n j) := by
  change z.1 (preceding n z.2.1) = _
  rw [preceding_eq h m]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
