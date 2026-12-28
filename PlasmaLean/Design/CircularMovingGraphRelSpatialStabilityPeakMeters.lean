/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSharp
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakComplete

/-! # A peak estimate independent of the kinetic regularization -/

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


def PeakControl (d : Device τ b) (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
    (ε η : ℝ) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (rate : Fin 6 → ℝ → ℝ) (X : ℝ) :=
  ∃ σ > 0, ∀ᶠ Λ in atTop, ∀ amp ∈ Icc (0:ℝ) σ, ∀ {C : ℝ}
    (m : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ amp),
    Works m.run X ∧
    (∀ t ∈ Icc 0 10, ∀ᵐ z, ∀ᵐ y ∂Species.μ,
      y.2 ∉ closedBall 0 (physical (chargeUnit ε) P₀ Q X) → m.cells t z y = 0) ∧
    (∀ t ∈ Icc 0 10, ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      ‖amperes m t z‖ < η * |linkedSI d ε Λ|) ∧
    ∀ z ∈ Ioo (-SI.light) SI.light,
      (∀ t ∈ Ioo 0 10, |sectionCurrent m z t| < η * |linkedSI d ε Λ|) ∧
      ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10, t < u →
        (∫ w in Ioc t u, ‖sectionCurrent m z w‖) < η * |linkedSI d ε Λ| * (u-t)

theorem peak_control (w : Winding d.v d.H 10 U₀ V₀ D') (sh : PolarShape κ ρ d.v d.H)
    (pr : 0 < ρ) (he : 0 < ε) (pe : 0 < η)
    (large : meridianThreshold κ ρ ε (η/18) SI.light < d.l)
    (j : WorkLaw (chargeUnit ε) 10 P P₀ N Q rate U₀ V₀ X)
    (high : amplitude κ ρ ε η (cap ε P N (physical (chargeUnit ε) P₀ Q X)) < d.l)
    (a₀ : Column.Shared x' y' P.A P₀) (hc : P.c = c)
    (pN : 0 ≤ P.A+10*N) (R : ℝ)
    (h : ∀ i, Measurable (rate i)) {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i)
    (law : rate = fun i s => α i/s^3) :
    ∀ᶠ L in atTop, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      PeakControl d x' y' ε η P P₀ R N Q L (Sensors.radial _ pN F hi) rate X := by
  filter_upwards [eventually_gt_atTop Q,eventually_ge_atTop (cutoff (chargeUnit ε) P P₀ Q U₀),
    eventually_ge_atTop (Column.referenceCap (chargeUnit ε) P.A P₀ D' 10 P)]
    with L ql al dl F fl hi
  have sg := (SheetRun.cube_rates pos law L).2.2
  obtain ⟨σ,ps,cost⟩ := j.complete w a₀ hc ql al dl pN fl hi (by norm_num) R h
  refine ⟨σ,ps,?_⟩
  filter_upwards [cost,physical_currents d sh pr he pe large] with Λ c p amp sm
  intro C m
  have k := c amp sm m.run
  exact ⟨k,fun _ ht => k.closed w.cont sg m.traces ht,p.work sg k pe high⟩

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
