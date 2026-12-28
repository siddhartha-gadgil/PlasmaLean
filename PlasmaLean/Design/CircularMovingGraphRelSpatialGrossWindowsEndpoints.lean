/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsRejoin

/-! # The paired excess on the two physical endpoint measures -/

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

def Segments.starts (a : Segments D y i w v δ) := a.μ.map (fun u => (a.B u,a.X u (a.B u)))

def Segments.ends (a : Segments D y i w v δ) := a.μ.map (fun u => (a.E u,a.X u (a.E u)))

theorem Resolution.starts (r : Resolution i δ S h g) (a : ∀ v : S, Segments D y i (g v) v δ) :
    ∑ v : S, (a v).starts =
      Clock.live D ((y.u i).moment h) 0 + Clock.packet D (transfer y i h) 0 10 +
        exchange D y i S g := by
  simp only [Segments.starts,fun v => (a v).lift.paths.starts,Finset.sum_add_distrib]
  rw [Finset.sum_coe_sort S (fun v => Clock.live D ((y.u i).moment (g v)) 0),
    Finset.sum_coe_sort S (fun v => Clock.packet D (transfer y i (g v)) 0 10),
    r.live,r.gains,add_assoc]

theorem Resolution.ends (r : Resolution i δ S h g) (a : ∀ v : S, Segments D y i (g v) v δ) :
    ∑ v : S, (a v).ends =
      Clock.live D ((y.u i).moment h) 10 + Clock.packet D (-transfer y i h) 0 10 +
        exchange D y i S g := by
  simp only [Segments.ends,fun v => (a v).lift.paths.ends,Finset.sum_add_distrib]
  rw [Finset.sum_coe_sort S (fun v => Clock.live D ((y.u i).moment (g v)) 10),
    Finset.sum_coe_sort S (fun v => Clock.packet D (-transfer y i (g v)) 0 10),
    r.live,r.losses,add_assoc]

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
