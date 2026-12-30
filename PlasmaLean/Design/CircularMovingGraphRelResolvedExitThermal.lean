/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitTen
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord

/-! # Continuous kinetic histories, martingale tests and Brownian dynamics for the smooth launch -/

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

open Gross.Tree Gross.Windows

theorem enclosed (i : Fin 4) : Gross.Windows.Enclosed D r.system i :=
  ⟨k.live d.length,fun w => ⟨A,k.window (fun _ ht _ a =>
    Gross.Windows.vacuous (r.vacuum h k ht a) i w)⟩⟩

theorem kinetic_balance (i : Fin 4) : ∃ R, KineticBalance D r.system i R :=
  Gross.Tree.kinetic_balance (r.enclosed h k i)

/-- The actual phase process has a Brownian realization on a product
extension. The terminal time can precede the pulse end. The particle
drift and noise are active only between creation and removal. -/
theorem kinetic_sde (i : Fin 4) (p : 0 ≤ α i.castSucc.castSucc) :
    ∃ X B, Kinetic.WeakSDE D r.system i X B := by
  obtain ⟨_,e⟩ := r.kinetic_balance h k i
  have a (q : Space) : r.system.ν i ‖q‖ = α i.castSucc.castSucc / ‖q‖^3 := by
    simp only [r.rate_eq]
  have n (q : Space) : 0 ≤ r.system.ν i ‖q‖ := by rw [a]; positivity
  obtain ⟨_,_,l⟩ := Kinetic.dense_ledger k.regular e n
  have m : Measurable (Kinetic.frequency r.system i) := by
    unfold Kinetic.frequency
    simp only [a]
    fun_prop
  obtain ⟨_,t⟩ := l.tangential_driver p a
  obtain ⟨_,j⟩ := t.driven (l.represented e m n)
  exact ⟨_,_,j.weak_sde⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
