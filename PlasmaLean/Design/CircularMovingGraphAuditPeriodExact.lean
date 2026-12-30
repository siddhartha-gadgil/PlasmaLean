/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodControl
public import PlasmaLean.Design.CircularMovingGraphStackCoils
public import PlasmaLean.Design.CircularMovingGraphCurrentExterior

/-! # The calibrated meridional periods on both moving faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit

variable {K : Set Space} {n : ℕ} {l : ℝ} {j : Jet K n}
    {A B C D : AnglePoint → Space}

/-- The orientations are retained from the two reference coordinates. -/
structure Ratios (i o : CurvedFace) (F G H : Space → Space)
    (s : ℝ) (v : TraceVacuum l j A B C D) : Prop where
  core : ∀ φ, Stress.meridional (torusMap v.R v.z) v.F φ =
    Stress.meridional i.toTestFace.map (l • F) φ
  first : ∀ φ, Stress.meridional (torusMap v.R v.z) v.G φ =
    (1+s) * Stress.meridional i.toTestFace.map (l • G) φ
  last : ∀ φ, Stress.meridional (torusMap v.S v.w) v.G φ =
    (1+s) * Stress.meridional o.toTestFace.map (l • G) φ
  outer : Stress.ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y)
  decay : FarAudit.Decay v.correction.u v.correction.Y

variable {i o : CurvedFace} {F G H : Space → Space} {s σ τ μ I η : ℝ}
    {v : TraceVacuum l j A B C D}

theorem Ratios.calibrated (p : Ratios i o F G H s v)
    (z : Stress.ZeroPeriod i.toTestFace.map (l • F))
    (a : ∀ φ, σ * Stress.meridional i.toTestFace.map (l • G) φ = μ*I)
    (b : ∀ φ, η * Stress.meridional o.toTestFace.map (l • G) φ = μ*I) :
    Stress.ZeroPeriod (torusMap v.R v.z) v.F ∧
    (∀ φ, σ * Stress.meridional (torusMap v.R v.z) v.G φ = (1+s)*μ*I) ∧
    (∀ φ, η * Stress.meridional (torusMap v.S v.w) v.G φ = (1+s)*μ*I) ∧
    Stress.ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y) := by
  refine ⟨fun φ => (p.core φ).trans (z φ),fun φ => ?_,fun φ => ?_,p.outer⟩
  · rw [p.first,mul_left_comm,a,mul_assoc]
  · rw [p.last,mul_left_comm,b,mul_assoc]

theorem allow (a : |I| ∈ Ioo 0 τ) : ∀ᶠ s in 𝓝 (0:ℝ), |(1+s)*I| ∈ Ioo 0 τ := by
  have c : Continuous (fun s : ℝ => |(1+s)*I|) := by fun_prop
  exact c.continuousAt (isOpen_Ioo.mem_nhds (by simpa using a))

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
