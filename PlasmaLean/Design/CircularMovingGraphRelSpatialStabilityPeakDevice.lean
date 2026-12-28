/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakElectric

/-! # Pricing the peak control on a fixed physical device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}


variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}

open Stability.Peak
variable {X : ℝ}

variable {τ η : ℝ} {d : Device τ b}
    {x' : Rel.Kernel.Zone d.a c 1} {y' : Rel.Kernel.Zone d.a c 0.9}
    {U₀ V₀ D' : ℝ}

open ConeGeometry


theorem winding (d : Device τ b)
    (complete : CompleteWall d.a pulsePermeability b d.v d.H)
    (j : Jump d.v d.H d.i d.o d.Ψ U₀) (pv : 0 ≤ V₀)
    (inner : UniformM7 (torusMap d.v.R d.v.z) 10 V₀)
    (outer : UniformM7 (torusMap d.v.S d.v.w) 10 V₀) :
    ∃ D, Nonempty (Winding d.v d.H 10 U₀ (Sheet.electricCost U₀ V₀) D) := by
  obtain ⟨D,trace⟩ := SheetRun.trace_bound d.wall
  obtain ⟨C,bd⟩ := d.cap
  exact ⟨D,⟨⟨C,bd,_,_,_,_,_,_,_,_,_,_,_,_,d.wall,complete.2.1,d.field_continuous,
    complete.2.2.2.1,trace,j,Sheet.launch_work d.wall j (by norm_num) pv inner outer⟩⟩⟩

/-- The dynamic launch price contains no trace of the full magnetic amplitude,
and no occurrence of the regularization scales. -/
theorem peak_device (complete : CompleteWall d.a pulsePermeability b d.v d.H)
    (j : Jump d.v d.H d.i d.o d.Ψ U₀) (pv : 0 ≤ V₀)
    (inner : UniformM7 (torusMap d.v.R d.v.z) 10 V₀)
    (outer : UniformM7 (torusMap d.v.S d.v.w) 10 V₀)
    (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ) (he : 0 < ε) (pe : 0 < η)
    (large : meridianThreshold κ ρ ε (η/18) SI.light < d.l)
    (k : WorkLaw (chargeUnit ε) 10 P P₀ N Q rate U₀ (Sheet.electricCost U₀ V₀) X)
    (high : amplitude κ ρ ε η (cap ε P N (physical (chargeUnit ε) P₀ Q X)) < d.l)
    (a₀ : Column.Shared x' y' P.A P₀) (hc : P.c = c)
    (pN : 0 ≤ P.A+10*N) (R : ℝ)
    (h : ∀ i, Measurable (rate i)) {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i)
    (law : rate = fun i s => α i/s^3) :
    ∀ᶠ L in atTop, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      PeakControl d x' y' ε η P P₀ R N Q L (Sensors.radial _ pN F hi) rate X := by
  obtain ⟨_,⟨w⟩⟩ := winding d complete j pv inner outer
  exact peak_control w sh pr he pe large k high a₀ hc pN R h pos law

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
