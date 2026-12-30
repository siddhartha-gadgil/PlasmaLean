/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatReading

/-! # Adding the four thermal species in the first-exit energy estimate -/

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

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

open Crossing
variable {P : Fin 4 → Measure Gross.Tree.Kinetic.Book} {B : Set Space}
variable {K : ℝ} (j : ExactFields r K)
  (g : ∀ i, Gross.Tree.Kinetic.Dynamics D r.system i (P i))
include j g

omit h k j g in
def heatOut (P : Fin 4 → Measure Gross.Tree.Kinetic.Book) (B : Set Space) (T : Set ℝ) :=
  ∑ i, ∫⁻ z, SurfaceExit.carried i B T z ∂P i

omit k in
theorem heatOut_le {T : Set ℝ} (m : MeasurableSet T) (u : T ⊆ I)
    (o : IsOpen B) (l : Bornology.IsBounded B)
    (q : closure B ⊆ protectedSI v W w Λ) (f : range X ⊆ protectedSI v W w Λ)
    (c : ContDiff ℝ 2 X) (a : frontier B ⊆ X '' angularCell)
    {σ : ℝ} (s : |σ| = 1) :
    heatOut P B T ≤ ENNReal.ofReal (r.joulesAt X σ T) := by
  have n (i : Fin 4) : 0 ≤ r.transfer X i (SI.kinetic i) σ T :=
    integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (abs_nonneg _) (le_max_right _ _)
  rw [joulesAt,ENNReal.ofReal_sum_of_nonneg (fun i _ => n i)]
  exact Finset.sum_le_sum fun i _ => r.carried_bound h j m u o l q f c a (g i) s

omit h k j g in
def HeatBudget (P : Fin 4 → Measure Gross.Tree.Kinetic.Book) (B : Set Space) (joules : ℝ) :=
  heatOut P B I ≤ ENNReal.ofReal (joules/2) * P (position .electron) (residents B 0)

theorem cut_heat_budget (o : IsOpen B) (l : Bornology.IsBounded B)
    (q : closure B ⊆ protectedSI v W w Λ) (f : range X ⊆ protectedSI v W w Λ)
    (c : ContDiff ℝ 2 X) (a : frontier B ⊆ X '' angularCell)
    (z : Gross.Limited x X B r.input.state.signals frac joules) :
    HeatBudget P B joules := by
  have e := r.heatOut_le h j g measurableSet_Icc Subset.rfl o l q f c a (σ:=1) (by norm_num)
  rw [r.joules_half h f c (σ:=1) (by norm_num) measurableSet_Icc Subset.rfl] at e
  rw [HeatBudget,r.residents_at_zero h k o.measurableSet (subset_closure.trans q) .electron
    (g _).toProcess,← ENNReal.ofReal_mul' (z.stock _).le]
  exact e.trans (ENNReal.ofReal_le_ofReal (by linarith only [z.heat I Subset.rfl measurableSet_Icc]))

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
