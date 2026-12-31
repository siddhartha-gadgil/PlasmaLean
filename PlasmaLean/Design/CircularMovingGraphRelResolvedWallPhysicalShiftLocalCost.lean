/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalBand

/-! # Entry, termination and occupation on the detector support -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

theorem Local.cost (j : Local U G)
    (b : Family J x (Spatial.chargeUnit ε) M 10) (h : b.Q ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ {α : Fin 6 → ℝ} {F w Λ K : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
      {W : Set Space} {S : ℝ → Ray.MatrixField} {d : Loaded b W S w Λ}
      (r : Physical d L hi α K) {D : Set Space}, Cuts.Regular D →
      ∀ {i : Fin 4} {P : Measure Book}, Process D r.system i P →
        coverage D r.system i P (Touch.trace j.φ j.ζ δ) ≤ C * δ := by
  obtain ⟨C,p,v⟩ := spatial_bound b L h
  obtain ⟨A,e,t⟩ := j.strip
  refine ⟨C * A,mul_pos p e,?_⟩
  filter_upwards [t] with δ a
  intro α F w Λ K hi W S d r D o i P q
  have g : volume (Touch.trace j.φ j.ζ δ) ≠ ⊤ := ne_top_of_le_ne_top
    j.support.isCompact.measure_lt_top.ne (measure_mono inter_subset_left)
  rw [mul_assoc]
  exact (v r o q (trace_meas j.smooth.continuous j.ζ δ) g).trans
    (mul_le_mul_of_nonneg_left a p.le)

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
