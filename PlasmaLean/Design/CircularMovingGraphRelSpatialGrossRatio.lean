/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossInventory

/-! # Exact inverse-length scaling of gross crossing fractions -/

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
open scoped ContDiff ENNReal


namespace Gross

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

variable (X : Angle → Space) (A : Set Space)

/-- Gross laboratory kinetic energy of deuterium, tritium, electrons
and thermal helium, in joules. The four summands have the same sign. -/
def energy (J : Set ℝ) := ∑ i : Fin 4, amount x X i (SI.kinetic i) J

theorem energy_le (c : ContDiff ℝ 2 X) {J : Set ℝ} (sub : J ⊆ I) :
    energy x X J ≤ energy x X I :=
  Finset.sum_le_sum (fun i _ => amount_le x X i _ c (SI.smooth i).continuous sub)

theorem energy_scale (D : ℝ) (J : Set ℝ) : energy x (D • X) J = D^2 * energy x X J := by
  simp only [energy,amount_scale,Finset.mul_sum]

def countCost (i : PulseSpecies) :=
  amount x X (position i) (fun _ => 1) I / initial A i

def energyCost := energy x X I / initial A .electron

variable (g : Signals) (D : ℝ)

/-- Full-pulse totals are exact. Each initial count comes from the SI
trajectory in the scaled region. -/
structure Exact (x : Zone a c 1) (X : Angle → Space) (A : Set Space)
    (g : Signals) (D : ℝ) : Prop where
  stock : ∀ i, 0 < population g (region A D) i
  count : ∀ i,
    amount x (D • X) (position i) (fun _ => 1) I =
      countCost x X A i / D * population g (region A D) i
  heat : energy x (D • X) I = energyCost x X A / D * population g (region A D) .electron

theorem exact_totals (pd : 0 < D) (pa : 0 < volume.real A)
    (n : ∀ i, population g (region A D) i = D^3 * initial A i) :
    Exact x X A g D := by
  refine ⟨fun i => (mul_pos (pow_pos pd 3) (initial_pos pa i)).trans_eq (n i).symm,?_,?_⟩
  · intro i
    rw [amount_scale,n,countCost]
    have q := initial_pos pa i
    field_simp
  rw [energy_scale,n,energyCost]
  have q := initial_pos pa .electron
  field_simp

/-- The estimates also hold on every measurable subset of pulse times,
without cancellation between crossings in opposite directions. -/
structure Limited (x : Zone a c 1) (X : Angle → Space) (A : Set Space)
    (g : Signals) (frac joules : ℝ) : Prop where
  stock : ∀ i, 0 < population g A i
  count : ∀ i, ∀ J ⊆ I, MeasurableSet J →
    amount x X (position i) (fun _ => 1) J ≤ frac * population g A i
  heat : ∀ J ⊆ I, MeasurableSet J →
    energy x X J ≤ joules * population g A .electron

variable {x X A g D}
theorem Exact.limited (e : Exact x X A g D) (c : ContDiff ℝ 2 X)
    {frac joules : ℝ} (p : ∀ i, countCost x X A i / D ≤ frac)
    (q : energyCost x X A / D ≤ joules) :
    Limited x (D • X) (region A D) g frac joules := by
  have s : ContDiff ℝ 2 (D • X) := contDiff_const.smul c
  exact ⟨e.stock,fun i _ h _ => (amount_le _ _ _ _ s continuous_const h).trans
    ((e.count i).trans_le (mul_le_mul_of_nonneg_right (p i) (e.stock i).le)),
    fun _ h _ => (energy_le _ _ s h).trans
      (e.heat.trans_le (mul_le_mul_of_nonneg_right q (e.stock _).le))⟩

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
