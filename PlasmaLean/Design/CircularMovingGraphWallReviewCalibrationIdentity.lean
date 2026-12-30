/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationCell

/-! # The calibration identity for the full three-cell comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}

/-- Fixed one-sided extensions, chosen independently before any of the
displacements, increments and mass densities. -/
structure Fields (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space) where
  first : Space → Space
  middle : Space → Space
  last : Space → Space
  inner : Extension (core v.R v.z) v.F first
  shell : Extension (core v.S v.w \ core v.R v.z) v.G middle
  outer : Extension (W \ core v.S v.w) (H + v.correction.Y) last

namespace Fields

variable (a : Fields v H W)

def discrepancy (Φ : Space ≃ₜ Space) (t : Trial v W γ) :=
  remainder (core v.R v.z) Φ v.F a.first t.X +
  remainder (core v.S v.w \ core v.R v.z) Φ v.G a.middle t.Y +
  remainder (W \ core v.S v.w) Φ (H + v.correction.Y) a.last t.Z

def changeOfRegion (Φ : Space ≃ₜ Space) (μ p q : ℝ) :=
  difference (core v.R v.z) Φ a.first (μ*p) +
  difference (core v.S v.w \ core v.R v.z) Φ a.middle (μ*q) +
  difference (W \ core v.S v.w) Φ a.last 0

def Exact (Φ : Space ≃ₜ Space) (V : Space → Space) (μ p q : ℝ) : Prop :=
  ∀ γ > (1:ℝ), ∀ t : Trial v W γ,
    t.changeEnergy H V μ p q =
      a.discrepancy Φ t + t.internal V μ p q - a.changeOfRegion Φ μ p q

include u

/-- Energy identity for every sufficiently small, compactly supported
common chart. Its trace on either interface may have a tangential part. -/
theorem calibration :
    ∃ η₀ ∈ Ioo (0:ℝ) 1, ∀ {V : Space → Space} {Φ : Space ≃ₜ Space} {h : ℝ},
      Chart W V Φ → tsupport V ⊆ W → Size V h → h ≤ η₀ → a.Exact Φ V μ p q := by
  obtain ⟨r,pr,core⟩ := a.inner.cell (inner_side v)
    (local_of_noThrough (W := W) (MaterialPath.inner_noThrough v))
  obtain ⟨s,ps,shell⟩ := a.shell.cell (W := W) (middle_side u)
    (local_of_noThrough (W := W) (MaterialPath.middle_noThrough u))
  obtain ⟨d,pd,outer⟩ := a.outer.cell (outer_side u) (vacuum_local u)
  refine ⟨min (1/2) (min r (min s d)),⟨by positivity,(min_le_left _ _).trans_lt (by norm_num)⟩,?_⟩
  intro V Φ h w sv z k γ pg t
  have cv : ContDiff ℝ 2 V := by
    rw [show V = ⇑Φ - id by funext x; simp [w.chart] ]
    exact w.smooth.sub contDiff_id
  obtain ⟨_,a'⟩ := le_min_iff.mp k
  obtain ⟨b,c⟩ := le_min_iff.mp a'
  obtain ⟨m,n⟩ := le_min_iff.mp c
  have zero (x : Space) : compression V (fun _ => 1) 0 γ x = 0 := by simp [compression,heat]
  rw [Trial.changeEnergy,core w cv sv z b t.inner.null t.coreMass pg,
    shell w cv sv z m t.middle.null t.shellMass pg,
    outer w cv sv z n t.outer (unit_mass (outer_side u) γ) pg]
  simp only [zero,integral_zero,discrepancy,Trial.internal,changeOfRegion]
  ring

end Fields

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
