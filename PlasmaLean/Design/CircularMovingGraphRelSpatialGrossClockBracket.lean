/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockCoupled

/-! # The active clock agrees with physical time during each lifetime -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {Z : Time → Y → ℝ × Space}


/-- At every time the recorded clock is squeezed between the pending
birth and the removal. Together with monotonicity these inequalities
identify it exactly as the projection of time onto the lifetime. -/
def Exact (γ : Time → ℝ × Space) (t : Time) : Prop :=
  (γ t).1 ≤ max (γ launch).1 t.val ∧ min (γ finish).1 t.val ≤ (γ t).1

theorem Coupled.at_time (h : Coupled D ρ S μ Z) (t : Time) :
    ∀ᵐ y ∂μ, Exact (fun u => Z u y) t := by
  have r := h.frozen (s:=launch) (t:=t) t.property.1
    (f:=fun z => max z.1 t.val - t.val) (by fun_prop)
    (fun _ _ e => sub_le_sub (max_le_max (Before.time e) le_rfl) le_rfl)
    (fun _ j _ => by rw [max_eq_right j.2,sub_self])
  have l := h.frozen (s:=t) (t:=finish) t.property.2
    (f:=fun z => min z.1 t.val - t.val) (by fun_prop)
    (fun _ _ e => sub_le_sub (min_le_min (Before.time e) le_rfl) le_rfl)
    (fun _ j _ => by rw [min_eq_right j.1,sub_self])
  filter_upwards [r,l] with y hy hy'
  exact ⟨(le_max_left _ _).trans_eq (sub_left_inj.mp hy),
    (sub_left_inj.mp hy').le.trans (min_le_left _ _)⟩

theorem Coupled.exact (h : Coupled D ρ S μ Z) :
    ∀ᵐ y ∂μ, ∀ t : Time, Exact (fun u => Z u y) t := by
  have q : ∀ᵐ y ∂μ, ∀ a : ℚ, ∀ p : (a:ℝ) ∈ I, Exact (fun u => Z u y) ⟨a,p⟩ :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun p => h.at_time ⟨a,p⟩
  filter_upwards [q] with y k t
  have m : (Z t y).1 ∈ I := ((h.ordered y).1 t).1
  constructor
  · by_contra! j
    obtain ⟨a,ha,e⟩ := exists_rat_btwn (lt_of_le_of_lt (le_max_right _ _) j)
    have p : (a:ℝ) ∈ I := ⟨t.property.1.trans ha.le,e.le.trans m.2⟩
    have b := ((h.ordered y).2 t ⟨a,p⟩ ha.le).time
    exact (max_lt (lt_of_le_of_lt (le_max_left _ _) j) e).not_ge
      (b.trans (k a p).1)
  by_contra! j
  obtain ⟨a,ha,e⟩ := exists_rat_btwn (lt_of_lt_of_le j (min_le_right _ _))
  have p : (a:ℝ) ∈ I := ⟨m.1.trans ha.le,e.le.trans t.property.2⟩
  have b := ((h.ordered y).2 ⟨a,p⟩ t e.le).time
  exact (lt_min (lt_of_lt_of_le j (min_le_left _ _)) ha).not_ge
    ((k a p).2.trans b)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
