/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceUpper
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerMeasured

/-! # Expected oriented passages equal the measured one-way flux -/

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

namespace Orbit.Magnetic.Passage.Rice
open Gross.Tree Gross.Tree.Kinetic

variable {i : Fin 4} {P : Measure Book} {r : Measurement d}

/-- The expected count uses the physical (unnormalized) law of histories.
It includes repeated passages by the same active history. -/
structure Exact (P : Measure Book) (A : Set Space) (σ C : ℝ) : Prop where
  total : (∫⁻ z, passages A σ z ∂P) = ENNReal.ofReal C
  finite : ∀ᵐ z ∂P, passages A σ z < ⊤
  integrable : Integrable (fun z => (passages A σ z).toReal) P
  mean : (∫ z, (passages A σ z).toReal ∂P) = C

theorem exact_of_total {σ C : ℝ} (m : MeasurableSet A) (p : 0 ≤ C)
    (e : (∫⁻ z, passages A σ z ∂P) = ENNReal.ofReal C) : Exact P A σ C := by
  have h := (measurable m σ).aemeasurable (μ := P)
  have g := e.trans_ne ENNReal.ofReal_ne_top
  have f := ae_lt_top' h g
  exact ⟨e,f,integrable_toReal_of_lintegral_ne_top h g,
    (integral_toReal h f).trans ((congrArg ENNReal.toReal e).trans (ENNReal.toReal_ofReal p))⟩

theorem Chart.exact (j : Chart A X) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (k : Bornology.IsBounded A)
    (q : closure A ⊆ protectedSI v W w Λ) (f : range X ⊆ protectedSI v W w Λ)
    (l : protectedSI v W w Λ ⊆ D) (c : frontier A ⊆ X '' angularCell)
    (g : Dynamics D r.system i P) {σ : ℝ} (s : |σ| = 1) :
    Exact P A σ (r.transfer X i (fun _ => 1) σ I) := by
  apply exact_of_total j.reg.op.measurableSet
  · exact integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
      mul_nonneg (abs_nonneg _) (le_max_right _ _)
  exact le_antisymm (counted_upper h reg j.reg j.reg.op k q f j.smooth c g s)
    (counted_lower reg j.reg j.reg.op.measurableSet g.toProcess
      (j.transfer_approx r h reg q f l i s s))

end Orbit.Magnetic.Passage.Rice
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
