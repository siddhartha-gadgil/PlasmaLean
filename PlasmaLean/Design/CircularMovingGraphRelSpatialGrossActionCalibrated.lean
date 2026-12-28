/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionObserved

/-! # One corrected space of histories for the kinetic estimate -/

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


variable (e : Data D W A M ρ S J)

/-- Simultaneous weak displacement accuracy and a separate sharp
action budget, after the common null-set correction of the clock. -/
theorem Data.calibrated (e : Data D W A M ρ S J) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (V : Time → Y → ℝ × Space),
      Coupled D ρ S μ V ∧ (∀ y, Timed D (fun t => V t y)) ∧ Budget D ρ J μ V ∧
      Accurate D J μ (fun y => positionAt (fun t => V t y)) := by
  let K := Clock.box D
  let : CompactSpace ↥(paths K) :=
    isCompact_iff_compactSpace.mp (compact_paths (box_compact e.region.reg))
  obtain ⟨σ,ν,b,q,l⟩ := e.measured
  let := q.finite
  obtain ⟨V,v,w,eq⟩ := correct q
  refine ⟨Outcome K,σ,ν,V,v,w,?_,?_⟩
  · intro s t st
    have k := e.read_energy l s t st
    refine le_trans (le_of_eq (integral_congr_ae ?_)) k
    filter_upwards [eq] with y hy
    rw [hy,hy]
  intro f s hs t ht st
  let i : Ticket := ⟨⟨s,hs⟩,⟨t,ht⟩,st,⟨f,0,le_rfl⟩⟩
  let d (y : Outcome K) := work f (atClock K i.a y) (atClock K i.b y)
  have a : Continuous d := continuous_work f (atClock K i.a).continuous (atClock K i.b).continuous
  have r : Integrable d ν :=
    integrableOn_univ.mp (a.continuousOn.integrableOn_compact isCompact_univ)
  have z : Integrable (quoteTest K i) ν :=
    integrableOn_univ.mp ((quoteTest K i).continuous.continuousOn.integrableOn_compact isCompact_univ)
  have u : Current.displacement (fun y => positionAt (fun t => V t y)) f s t =ᵐ[ν] d := by
    filter_upwards [eq] with y hy
    change ⟪f.v ((V (fit i.a.val) y).2),
      (V (fit i.b.val) y).2 - (V (fit i.a.val) y).2⟫ = _
    rw [fit_val,fit_val,hy,hy]
    rfl
  rw [integral_congr_ae u]
  have p : i.price e.bill = ∫ u in s..t, reading D J f.v u := by
    simp only [i,Ticket.price,Bill.quote,zero_mul,add_zero]
    rfl
  rw [← p,← l i,← integral_sub r z,← Real.norm_eq_abs,← smul_eq_mul,← integral_const]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [q.timed] with y hy
  let n := square f (y.1.val i.a) (y.1.val i.b)
  change ‖d y - (d y + (y.2 i).val * n + _ * (0:ℝ) * _)‖ ≤ _
  rw [mul_zero,zero_mul,add_zero]
  rw [sub_add_cancel_left,norm_neg,norm_mul,Real.norm_of_nonneg (show 0 ≤ n from square_pos _ _ _)]
  have k : ‖(y.2 i).val‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    exact (y.2 i).property
  exact (mul_le_of_le_one_left (square_pos _ _ _) k).trans (square_bound hy (⟨i.a,i.b,i.order,f⟩ : Current.Leg))

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
