/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeSI

/-! # A necessary physical volume per unit area from gross electron crossings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open CrossingSize
namespace Measurement
variable (r : Measurement d)

/-- Both signs are counted, including repeated passage. The stock need
not be renewed to contribute more than once to this count. -/
def passages (X : Gross.Angle → Space) :=
  r.count X .electron 1 I + r.count X .electron (-1) I

def ElectronCap (X : Gross.Angle → Space) (A : Set Space) (frac : ℝ) : Prop :=
  r.passages X ≤ frac * Gross.population r.input.state.signals A .electron

variable (h : d.Preserved y r.cells)
include h

theorem passages_eq (f : range X ⊆ protectedSI v W w Λ) (s : ContDiff ℝ 2 X) :
    r.passages X = Gross.amount x X (position .electron) (fun _ => 1) I := by
  rw [passages,r.count_half h f s (σ:=1) (by norm_num) measurableSet_Icc Subset.rfl,
    r.count_half h f s (σ:= -1) (by norm_num) measurableSet_Icc Subset.rfl,add_halves]

theorem cap_of_limited (f : range X ⊆ protectedSI v W w Λ) (s : ContDiff ℝ 2 X)
    (g : Gross.Limited x X A r.input.state.signals frac joules) :
    r.ElectronCap X A frac := by
  rw [ElectronCap,r.passages_eq h f s]
  exact g.count .electron I Subset.rfl measurableSet_Icc

theorem cap_iff (f : range X ⊆ protectedSI v W w Λ) (s : ContDiff ℝ 2 X)
    (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) :
    r.ElectronCap X A frac ↔
      Gross.area X * distance x / 2 ≤ frac * volume.real A := by
  rw [ElectronCap,r.passages_eq h f s,r.stock h ma j,launchShare,mul_one,
    IsotropicFlux.area _ _ continuous_const (fun _ _ => rfl) s measurableSet_Icc Subset.rfl,
    distance]
  constructor <;> intro i <;> linarith only [i]

theorem volume_floor (f : range X ⊆ protectedSI v W w Λ) (s : ContDiff ℝ 2 X)
    (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) (p : r.ElectronCap X A frac) :
    356753025.02 * Gross.area X ≤ frac * volume.real A := by
  have g := (r.cap_iff h f s ma j).mp p
  have n : 0 ≤ Gross.area X := integral_nonneg fun _ => norm_nonneg _
  linarith only [g,mul_le_mul_of_nonneg_left (distance_lower x) n]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
