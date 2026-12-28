/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRegister
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFractional

/-! # Actual initial inventories on every nested control volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract Cuts Burn.Operating Retain
variable {A O E B W D : Set Space} {U : ℝ → Set Space} {M : ℝ}
  {s : Signals} {v : PulseVolume 10}

variable {tol r : ℝ}

/-- Integrating a pointwise relative opening bound costs no loss even
on arbitrarily small cuts. At the occupied boundary the reference
count saturates, exactly accounting for the vacuum collar. -/
theorem Fractional.opening (a : Fractional tol A O s)
    (l : Data E W M s) (n : Nested A O E B U) (sub : E ⊆ W)
    (hr : r ∈ Icc (0:ℝ) 1) (i : PulseSpecies) :
    rel tol (launchShare i * n.geometry.count (min r (occupied O E))) (mass (U r) (s.count i) 0) := by
  have m := n.reg_O.op.measurableSet
  have d := n.reg r hr
  let f := O.indicator (nominal A (launchShare i) (launchShare i))
  have j : IntegrableOn f (U r) := by
    classical
    have t := n.reg_A.op.measurableSet
    have z (x : ℝ) : IntegrableOn (fun _ => x) (U r) := integrableOn_const d.bd.measure_lt_top.ne
    apply IntegrableOn.indicator _ m
    unfold nominal
    exact Integrable.piecewise t.nullMeasurableSet (Integrable.integrableOn (z _))
      (Integrable.integrableOn (z _))
  have b := (l.number i).density 0 (by norm_num)
  have g : IntegrableOn (s.count i 0) (U r) := IntegrableOn.of_bound d.bd.measure_lt_top
    b.1.aestronglyMeasurable M (b.2.filter_mono
      (ae_mono (Measure.restrict_mono ((n.sub_E hr).trans sub) le_rfl)))
  have e : U r ∩ O = U (min r (occupied O E)) := by
    rcases le_total r (occupied O E) with h | h
    · rw [min_eq_left h]
      exact inter_eq_self_of_subset_left ((n.mono hr n.occupied_cut h).trans n.second.subset)
    rw [min_eq_right h,show U (occupied O E) = O from n.second]
    exact inter_eq_self_of_subset_right (n.second.symm.subset.trans (n.mono n.occupied_cut hr h))
  have z : min r (occupied O E) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min hr.1 n.occupied_cut.1,(min_le_left ..).trans hr.2⟩
  have p : ∫ x in U r, f x = launchShare i * n.geometry.count (min r (occupied O E)) := by
    unfold f
    rw [setIntegral_indicator m,e,n.nominal_integral z,Burn.Operating.Geometry.count]
    ring
  rw [← p,rel,mass,← integral_const_mul,← integral_const_mul]
  have c := ae_restrict_of_ae (s:=U r) (a i)
  exact ⟨integral_mono_ae (j.const_mul _) g (c.mono fun _ h => h.1),
    integral_mono_ae g (j.const_mul _) (c.mono fun _ h => h.2)⟩

theorem Fractional.enclosing (a : Fractional tol A O s)
    (l : Data E W M s) (n : Nested A O E B U) (sub : E ⊆ W) :
    rel tol (n.geometry.count (occupied O E)) (mass E (s.count .electron) 0) := by
  have h := a.opening l n sub (right_mem_Icc.mpr zero_le_one) .electron
  rwa [n.last,min_eq_right n.occupied_cut.2,launchShare,one_mul] at h

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
