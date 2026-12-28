/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsShift

/-! # The spatial integral on a whole slab is bounded by the two face integrals -/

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


open PlanarResponse PlanarResponse.Opening
open Conduction.Transit
namespace Bands

variable {κ : ℝ≥0} {ρ R K d : ℝ} {x n : Space} {q : Plane}
    {Ψ : Space ≃ₜ Space} {j : CurvedFace}

variable {P : Fin 4 → ℝ → Space} {z u : ℝ} {f : Space → ℝ}


variable {P' : Fin 4 → ℝ → Space} {R' K' : ℝ} {j' : CurvedFace}

def mean (P : Fin 4 → ℝ → Space) (R d z u : ℝ) (f : Space → ℝ) :=
  ∑ i, ∫ v in window, ∫ x in Transit.patch R z u, f (x+d • P i v)

theorem two_faces (l : Cover Ψ j R K P) (l' : Cover Ψ j' R' K' P')
    (pd : 1 ≤ d) (hz : |z| ≤ 1) (hu : u ≤ 1) (m : Measurable f)
    (a : Integrable f) (n : ∀ x, 0 ≤ f x)
    (o : ∀ᵐ x, x ∉ sheetBand Ψ j d 13 ∪ sheetBand Ψ j' d 13 → f x = 0) :
    (∫ x in strip z u, f x) ≤ d * (mean P R d z u f + mean P' R' d z u f) := by
  have i := scan_int l d z u m a
  have i' := scan_int l' d z u m a
  unfold mean
  rw [← scan_eq l d z u m a,← scan_eq l' d z u m a,← integral_add i i',← integral_const_mul]
  refine integral_mono_ae a.restrict ((i.add i').const_mul d) ?_
  filter_upwards [ae_restrict_mem (strip_meas z u),ae_restrict_of_ae o] with x h g
  have k : |x 1| ≤ 2 := by
    change |x 1-z| ≤ u at h
    linarith [abs_sub_abs_le_abs_sub (x 1) z]
  have e := zero_le_one.trans pd
  have p : 0 ≤ scan P R d f x := scan_nonneg (n x)
  have q : 0 ≤ scan P' R' d f x := scan_nonneg (n x)
  by_cases b : x ∈ sheetBand Ψ j d 13 ∪ sheetBand Ψ j' d 13
  · rcases b with b|b
    · exact (seen l pd (n x) b k).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right q) e)
    exact (seen l' pd (n x) b k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p) e)
  exact (g b).le.trans (mul_nonneg e (add_nonneg p q))


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
