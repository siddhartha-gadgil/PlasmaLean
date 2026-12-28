/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsMotion

/-! # Momentum-selected histories for every measured pulse -/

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

/-- Histories of one momentum window carry the exact window marginals,
transfers and marks, as well as a uniform displacement estimate
throughout the individual lifetime. -/
def Localized (D : Set Space) (y : SI.System W) (i : Fin 4) (w : Space → ℝ)
    (v : Space) (δ : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    Marks.Lift D ((y.u i).moment w) (transfer y i w) (flow y i w) (cloud y i w) μ B E X ∧
    ∀ᵐ u ∂μ, Follows (cloud y i w) v δ (B u) (E u) (X u)

theorem localize (h : Histories D y i w) (a : ContDiff ℝ ∞ w) (k : Around i w v δ) :
    Localized D y i w v δ := by
  obtain ⟨Y,m,μ,B,E,X,h⟩ := h
  refine ⟨Y,m,μ,B,E,X,h,?_⟩
  filter_upwards [h.observations] with u hu
  exact k.follows y a (h.paths.motion u) hu.2

end Gross.Windows

namespace Device
open Gross.Windows Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


theorem Record.localized (rec : d.Record p o draw E₀ B₀ Z F r)
    {i : Fin 4} {w : Space → ℝ} {v : Space} {δ : ℝ}
    (a : ContDiff ℝ ∞ w) (n : ∀ p, 0 ≤ w p) (k : Gross.Windows.Around i w v δ) :
    Gross.Windows.Localized p.E r.system i w v δ :=
  Gross.Windows.localize (rec.momentum_paths i a n) a k

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
