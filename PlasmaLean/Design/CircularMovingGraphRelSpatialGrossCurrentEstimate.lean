/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentRealize

/-! # A second-order displacement formula for the prescribed vector current -/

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


def displacement (X : Y → ℝ → Space) (f : Field) (s t : ℝ) (y : Y) :=
  ⟪f.v (X y s), X y t-X y s⟫

def Accurate (D : Set Space) (J : ℝ → Space → Space) {Y : Type} [MeasurableSpace Y]
    (μ : Measure Y) (X : Y → ℝ → Space) :=
  ∀ (f : Field) (s : ℝ), s ∈ I → ∀ t ∈ I, s ≤ t →
    |(∫ y, displacement X f s t y ∂μ) - ∫ u in s..t, reading D J f.v u| ≤
      μ.real univ * (f.L * (SI.light*(t-s))^2)

theorem Evolution.accurate (e : Evolution D W A M ρ S J) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
      SpatialLaw D ρ S μ B E X ∧ Accurate D J μ X := by
  let K := Clock.box D
  let : CompactSpace ↥(paths K) :=
    isCompact_iff_compactSpace.mp (compact_paths (box_compact e.region.reg))
  obtain ⟨σ,ν,b,q,l⟩ := e.measured
  let := q.finite
  obtain ⟨V,v,w,eq⟩ := correct q
  refine ⟨Sample K,σ,ν,_,_,_,spatial v w,?_⟩
  intro f s hs t ht st
  let i : Leg := ⟨⟨s,hs⟩,⟨t,ht⟩,st,f⟩
  let d (y : Sample K) := work f (evalTime K i.a y) (evalTime K i.b y)
  have a : Continuous d := continuous_work f (evalTime K i.a).continuous (evalTime K i.b).continuous
  have r : Integrable d ν :=
    integrableOn_univ.mp (a.continuousOn.integrableOn_compact isCompact_univ)
  have z : Integrable (trial K i) ν :=
    integrableOn_univ.mp ((trial K i).continuous.continuousOn.integrableOn_compact isCompact_univ)
  have u : displacement (fun y => positionAt (fun t => V t y)) f s t =ᵐ[ν] d := by
    filter_upwards [eq] with y hy
    change ⟪f.v ((V (fit i.a.val) y).2),
      (V (fit i.b.val) y).2 - (V (fit i.a.val) y).2⟫ = _
    rw [fit_val,fit_val,hy,hy]
    rfl
  rw [integral_congr_ae u]
  change |(∫ y, d y ∂ν) - i.price e.price| ≤ _
  rw [← l i,← integral_sub r z,← Real.norm_eq_abs,← smul_eq_mul,← integral_const]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [q.timed] with y hy
  let n := square i.field (y.1.val i.a) (y.1.val i.b)
  change ‖d y - (d y + (y.2 i).val * n)‖ ≤ _
  rw [sub_add_cancel_left,norm_neg,norm_mul,Real.norm_of_nonneg (show 0 ≤ n from square_pos _ _ _)]
  have k : ‖(y.2 i).val‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    exact (y.2 i).property
  exact (mul_le_of_le_one_left (square_pos _ _ _) k).trans (square_bound hy i)

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
