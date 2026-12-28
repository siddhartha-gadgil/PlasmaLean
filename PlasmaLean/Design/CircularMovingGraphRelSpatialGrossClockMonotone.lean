/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockLift

/-! # Measured finite-speed balances induce compact ordered families -/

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


theorem Window.chain (w : Window D W A J) (h : Channel W M ρ S J) (ne : D.Nonempty) :
    Chain (box D) (Clock.total D ρ S) := by
  obtain ⟨x,hx⟩ := ne
  refine ⟨box_compact w.reg,⟨(0,x),launch.property,subset_closure hx⟩,w.held h,?_,?_⟩
  · have e (t : Time) :
        (Clock.total D ρ S t).real univ = (Clock.total D ρ S launch).real univ := by
      have u := w.increment h launch t t.property.1 (continuous_const (y:=(1:ℝ)))
      have v := w.total h launch.property t.property
      simp only [integral_const,smul_eq_mul,mul_one,value,one_mul] at u
      unfold Cuts.mass at v
      exact sub_eq_zero.mp (u.trans (sub_eq_zero.mpr v))
    exact fun s t => (e s).trans (e t).symm
  intro s t l f c m u
  apply sub_nonneg.mp
  rw [w.increment h s t l c.continuous]
  linarith only [w.smooth h c m u s.val s.property t.val t.property l]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
