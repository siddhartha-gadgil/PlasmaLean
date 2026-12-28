/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionChord

/-! # Sharp action inequalities at every temporal resolution -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

/-- The squared displacement divided by the elapsed time is at most
the actual kinetic action of the barycentric velocity. The ensemble
is fixed simultaneously for all time pairs. -/
def Sharp (D : Set Space) (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space)
    (μ : Measure Y) (X : Y → ℝ → Space) :=
  ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
    (∫ y, ‖chord X s t y‖^2 ∂μ) * (t-s) ≤ ∫ u in s..t, power D ρ J u

theorem Data.sharp (e : Data D W A M ρ S J) {V : Time → Y → ℝ × Space}
    (q : Coupled D ρ S μ V) (w : ∀ y, Timed D (fun t => V t y)) (l : Budget D ρ J μ V) :
    Sharp D ρ J μ (fun y => positionAt (fun t => V t y)) := by
  intro s hs t ht st
  let a : Time := ⟨s,hs⟩
  let b : Time := ⟨t,ht⟩
  let X := fun y => positionAt (fun t => V t y)
  let B := fun y => (V Clock.launch y).1
  let E := fun y => (V Clock.finish y).1
  have h : SpatialLaw D ρ S μ B E X := spatial q w
  have k : (∫ u in s..t, power D ρ J u) =
      (∫ u in s..t, deficit D ρ J u) + SI.light^2 * (∫ y, Action.progress B E s t y ∂μ) := by
    rw [e.progress h hs ht st,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (e.time_debt hs ht) ((e.mass_int hs ht).const_mul _)]
    apply intervalIntegral.integral_congr
    intro u hu
    exact (e.remove_center (uIcc_subset_Icc hs ht hu)).symm
  rw [k,← sub_le_iff_le_add,← integral_mul_const,← integral_const_mul,
    ← integral_sub ((chord_int h st).mul_const _) ((progress_integrable h st).const_mul _)]
  refine le_trans ?_ (l a b st)
  apply integral_mono (((chord_int h st).mul_const _).sub ((progress_integrable h st).const_mul _))
    (residual_int q a b st)
  intro y
  have v := displacement_bound h st y
  have m : (V b y).1 - (V a y).1 ≤ t - s := by
    rw [(w y).clock b,(w y).clock a]
    exact middle_step _ _ st
  have g := residual_bound v m
  have r : Action.progress B E s t y = (V b y).1 - (V a y).1 := by
    rw [(w y).clock b,(w y).clock a]
    rfl
  have u : X y t = (V b y).2 := by change (V (fit b.val) y).2 = _; rw [fit_val]
  have j : X y s = (V a y).2 := by change (V (fit a.val) y).2 = _; rw [fit_val]
  change ‖barycentre (t-s) (X y t - X y s)‖^2 * (t-s) -
    SI.light^2 * Action.progress B E s t y ≤ _
  rw [r,u,j]
  rw [u,j] at g
  exact g

theorem Data.sharp_paths (e : Data D W A M ρ S J) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
      SpatialLaw D ρ S μ B E X ∧ Matches D J μ X ∧ Sharp D ρ J μ X := by
  obtain ⟨Y,m,ν,V,q,w,l,a⟩ := e.calibrated
  exact ⟨Y,m,ν,_,_,_,spatial q w,e.matches_current (spatial q w) a,e.sharp q w l⟩

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
