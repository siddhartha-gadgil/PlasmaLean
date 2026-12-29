/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredTori
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPreservedTen
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureUniform

/-! # One set of measured representatives for all comparisons -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}

/-- One family of all-time traces is used for every diagnostic. The
comparison cost is in normalized spatial coordinates before the change
of length unit to metres. -/
structure Measured (r : Measurement d) (y : Zone v.a c 0.9) (K C : ℝ) : Prop where
  cover : Covers b y
  preserved : d.Preserved y r.cells
  fields : ExactFields r K
  bulk : Compared r.cells x y Λ (C*(w+13)*Λ^2)

theorem measured (b : Family J x (chargeUnit ε) M 10)
    (cover : Covers b y) (ha : ∀ i, 0 ≤ α i) (ql : b.Q < L) (lf : L ≤ F)
    (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop, ∀ {W S}
      (d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)),
      ToriClear v W w Λ → ∃ r : Measurement d, Measured r y K C := by
  obtain ⟨K,p,a⟩ := exact_measurements b cover ha ql
  obtain ⟨g⟩ := radials b cover ql lf hi
  obtain ⟨C,q,j⟩ := g.uniform
  obtain ⟨_,_,sg⟩ := SheetRun.cube_rates ha rfl L
  refine ⟨K,C,p,q,?_⟩
  intro w pw
  filter_upwards [a,j w pw] with Λ s h W S d clear
  obtain ⟨z,t⟩ := d.evolution.every b.box sg
  have pr := d.preserved cover t sg clear
  obtain ⟨r,eq,fr⟩ := s d _ pr.trace
  have ec : d.Preserved y r.cells := eq.symm ▸ pr
  exact ⟨r,cover,ec,fr,h d sg _ ec.trace⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
