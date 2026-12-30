/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorWeight

/-! # Joint control of the initial electron and instantaneous reaction readings -/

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


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)


def eventBound (P : Parameters) (N L : ℝ) := max (max (phaseCap P N L) 1) P.rate

theorem unit_le_eventBound : 1 ≤ eventBound P N L :=
  le_max_of_le_left (le_max_right _ _)

theorem rate_unit {a : Preparation} {η : ℝ} (z : Zone a c η) (h : t ∈ Retain.I) :
    |z.control.r.rate t| ≤ 1 := by
  have i := z.rate_scaled h
  have j := z.density_positive
  rw [abs_of_pos (lt_trans (by positivity) i.1)]
  linarith only [i.2,z.density.2]

theorem event_reading (p : 0 < Λ) (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Retain.I) :
    |reading r (Operation.events d.a.p P) t -
      bulk d (SI.light*Λ)*(coreWeight d*x.control.r.rate t+
        (1-coreWeight d)*y.control.r.rate t)| ≤
      3*eventBound P N L * exposure d (SI.light*Λ) := by
  rw [weighted]
  have m := Operation.events_meter (P:=P) (L:=L) d.a.p (Distributed.cells r).nonneg
  have a := (Distributed.cells r).si
  have j : Measurable (Function.uncurry (fun u z => Operation.events d.a.p P (r.phase u z))) := by
    simpa only [one_mul,MeteredRun.phase] using (m.bounded a 1).meas
  apply reading_error r p ht
    (j.comp (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id))
    _ _ _ m.vacuum ((Operation.reference_events (inventory x) hc hq ht).trans (one_mul _))
    (Operation.reference_events (inventory y) hc hq ht)
  · intro z
    have w : Operation.events d.a.p P (r.phase t z) ∈ Icc 0 P.rate := m.bound _ (a.packed t z)
    rw [Real.norm_of_nonneg w.1]
    exact w.2.trans (le_max_right ..)
  · rw [Real.norm_eq_abs]
    exact (rate_unit x ht).trans unit_le_eventBound
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine le_trans ?_ unit_le_eventBound
  exact (mul_le_mul_of_nonneg_left (rate_unit y ht) (abs_nonneg _)).trans (by norm_num)

theorem relative_rate (p : 0 < Λ) (hc : P.c = c) (hq : P.q = 0.01)
    (small : 3*eventBound P N L * exposure d (SI.light*Λ) ≤ bulk d (SI.light*Λ)/2)
    (ht : t ∈ Retain.I) :
    |reading r (Operation.events d.a.p P) t / initial r -
      (coreWeight d*x.control.r.rate t + (1-coreWeight d)*y.control.r.rate t)| ≤
      4*(3*eventBound P N L * exposure d (SI.light*Λ)) / bulk d (SI.light*Λ) := by
  refine quotient_error (bulk_pos d (mul_pos light_pos p)) small ?_
    (event_reading r p hc hq ht)
    (convex_bound (coreWeight_range d) (rate_unit x ht) (rate_unit y ht))
  exact (initial_error r p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
      ENNReal.toReal_nonneg)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
