/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentDyadic

/-! # Exact vector current matching on every time interval -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- Each Lipschitz spatial vector field reads the prescribed current
over every subinterval. The paths are at rest outside their own
lifetimes, so inactive histories contribute zero. -/
def Matches (D : Set Space) (J : ℝ → Space → Space) {Y : Type} [MeasurableSpace Y]
    (μ : Measure Y) (X : Y → ℝ → Space) :=
  ∀ (f : Field) (s : ℝ), s ∈ I → ∀ t ∈ I, s ≤ t →
    (∫ u in s..t, current μ X f.v u) = ∫ u in s..t, reading D J f.v u

theorem Evolution.matches_current (e : Evolution D W A M ρ S J)
    (h : SpatialLaw D ρ S μ B E X) (r : Accurate D J μ X) :
    Matches D J μ X := by
  intro f s hs t ht st
  let δ (a b : ℝ) :=
    (∫ u in a..b, current μ X f.v u) - ∫ u in a..b, reading D J f.v u
  apply sub_eq_zero.mp
  refine vanish (δ:=δ) (C:=2*μ.real univ*f.L*SI.light^2) ?_ ?_ hs ht st
  · intro a ha v hv b hb _ _
    have l := intervalIntegral.integral_add_adjacent_intervals
      (current_int h f.v a v) (current_int h f.v v b)
    have m := intervalIntegral.integral_add_adjacent_intervals
      (e.time f.v ha hv) (e.time f.v hv hb)
    dsimp [δ]
    rw [← l,← m]
    ring
  intro a ha b hb ab
  exact ((abs_sub_le _ _ _).trans
    (add_le_add (line_error h f ab) (r f a ha b hb ab))).trans_eq (by ring)

/-- A single finite measure on histories represents the time slices,
birth and removal measures, and the actual vector current. -/
def RealizedCurrent (D : Set Space) (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    SpatialLaw D ρ S μ B E X ∧ Matches D J μ X

theorem Evolution.realize (e : Evolution D W A M ρ S J) : RealizedCurrent D ρ S J := by
  obtain ⟨Y,m,μ,B,E,X,h,r⟩ := e.accurate
  exact ⟨Y,m,μ,B,E,X,h,e.matches_current h r⟩

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
