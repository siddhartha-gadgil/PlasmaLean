/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsMoment

/-! # Sharp quantitative recovery of the microscopic action -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

def estimated (y : SI.System W) (i : Fin 4) (S : Finset Space)
    (g : Space → Space → ℝ) (z : ℝ × Space) :=
  ∑ v ∈ S, contribution y i (g v) z.1 z.2

theorem Resolution.integrable (r : Resolution i δ S h g) (l : Enclosed D y i) :
    Integrable (estimated y i S g) (Clock.slab D 0 10) :=
  integrable_finsetSum S (fun v hv => l.integrable_contribution
    (r.smooth v hv) (r.nonneg v hv))

theorem Resolution.action (r : Resolution i δ S h g)
    (u : ∀ v : S, Segments D y i (g v) v δ) (l : Enclosed D y i) :
    ∑ v : S, (u v).action = ∫ z, estimated y i S g z ∂Clock.slab D 0 10 := by
  have p (v : S) := (u v).integral l (r.smooth v v.property) (r.nonneg v v.property)
  simp only [p]
  rw [Finset.sum_coe_sort S (fun v =>
    ∫ z, (Function.uncurry (contribution y i (g v))) z ∂Clock.slab D 0 10)]
  exact (integral_finsetSum S (fun v hv =>
    l.integrable_contribution (r.smooth v hv) (r.nonneg v hv))).symm

theorem Resolution.approximation (r : Resolution i δ S h g)
    (u : ∀ v : S, Segments D y i (g v) v δ) (l : Enclosed D y i)
    (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    microscopic D y i h - ∑ v : S, (u v).action ∈ Icc 0 (δ^2 * occupancy D y i h) := by
  have m := l.integrable_second a n
  have q := r.integrable l
  rw [r.action u l,microscopic,← integral_sub m q]
  constructor
  · exact integral_nonneg (fun z => sub_nonneg.mpr (r.lower y z.1 z.2))
  have b := (l.integrable a n).const_mul (δ^2)
  have k := integral_mono (m.sub' q) b (fun z =>
    sub_le_iff_le_add'.mpr (r.upper y z.1 z.2))
  rw [integral_const_mul] at k
  exact k

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
