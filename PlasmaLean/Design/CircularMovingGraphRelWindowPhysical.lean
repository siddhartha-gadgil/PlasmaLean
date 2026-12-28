/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowLocal

/-! # A local continuity law in physical space for all charged carriers -/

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


open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Column

theorem motion_off (wt : Fin 6 → ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
      motion wt (r.phase t z) = 0 := by
  filter_upwards [r.phase_off ht] with z a hz
  by_cases w : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
    · rw [(a hz).first i,motion,Discrepancy.Exterior.radial_zero masses_pos _
        (inventory x).radial ((inventory x).cell_ae t),map_zero]
    rw [(a hz).second w i,motion,Discrepancy.Exterior.radial_zero masses_pos _
      (inventory y).radial ((inventory y).cell_ae t),map_zero]
  rw [(a hz).outside w,motion_zero]

theorem carrier_speed (t : ℝ) (z : Space) :
    ‖motion carrierWeight (r.phase t z)‖ ≤ carriers (r.phase t z) :=
  by
    apply motion_bound
    filter_upwards [r.traces.box t (Spatial.back z)] with y hy
    exact hy.1

theorem carrier_pos (t : ℝ) (z : Space) : 0 ≤ carriers (r.phase t z) :=
  (norm_nonneg _).trans (carrier_speed r t z)

theorem physical_window {wt : Fin 6 → ℝ} (law : SourceFree wt) (sg : Sample.Singular L rate)
    (sm : ContDiff ℝ ∞ ψ) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z, ψ (Spatial.back z) * countMoment wt (r.phase t z)) =
    (∫ z, ψ (Spatial.back z) * countMoment wt (r.phase 0 z)) +
      ∫ u in (0:ℝ)..t, ∫ z, fderiv ℝ ψ (Spatial.back z)
        (motion wt (r.phase u z)) := by
  have a (F : Space → ℝ) :
      (∫ z, F (Spatial.back z)) = SI.light^3 * ∫ z, F z := by
    unfold Spatial.back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume F light_pos.le,smul_eq_mul]
    simp [Space]
  have b (s : ℝ) := a (fun z => ψ z * countMoment wt (r.cells s z))
  have c (s : ℝ) := a (fun z => fderiv ℝ ψ z (motion wt (r.cells s z)))
  have p (s : ℝ) (z : Space) : r.phase s z = r.cells s (Spatial.back z) := rfl
  simp only [p,b,c,intervalIntegral.integral_const_mul,← mul_add]
  congr 1
  exact source_window sm law r.run.whole r.traces r.run.meas sg ht

theorem carrier_window (sg : Sample.Singular L rate)
    (sm : ContDiff ℝ ∞ ψ) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z, ψ (Spatial.back z) * carriers (r.phase t z)) =
    (∫ z, ψ (Spatial.back z) * carriers (r.phase 0 z)) +
      ∫ u in (0:ℝ)..t, ∫ z, fderiv ℝ ψ (Spatial.back z)
        (motion carrierWeight (r.phase u z)) :=
  physical_window r carrier_law.source sg sm ht

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
