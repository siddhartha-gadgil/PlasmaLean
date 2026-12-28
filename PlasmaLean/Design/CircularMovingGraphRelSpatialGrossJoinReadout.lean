/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRegular

/-! # A single velocity label and its exact conditional distribution on the full lifetime -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

theorem Valid.readings (q : Valid D y i δ g H) :
    ∀ᵐ t ∂volume.restrict (Icc (first H) (last H)), ∃! n, Reading y i δ g H t n := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (interior H),
    ae_restrict_of_ae (ae_all_iff.mpr q.read)] with t h k p
  obtain ⟨n,l⟩ := q.select h
  exact ⟨n,p n l,fun _ w => q.unique k.noJoin w.current l⟩

theorem Valid.displacement (q : Valid D y i δ g H) {m : ℕ} (a : Active H t m)
    {r : ℝ} (b : Active H r m) (u : t ≤ r) :
    ‖(trace H r - trace H t) - (r-t) • (entry H m).1‖ ≤ δ * (r-t) := by
  rw [q.agrees a.1 a.2,q.agrees b.1 b.2]
  exact (q.pieces m a.1).close.interval t a.2 r b.2 u

theorem completed_readings (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P) :
    ∀ᵐ H ∂P, ∀ᵐ t ∂volume.restrict (Icc (first H) (last H)), ∃! n, Reading y i δ g H t n :=
  (valid r j).mono fun _ q => q.readings

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
