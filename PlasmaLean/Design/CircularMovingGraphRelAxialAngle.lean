/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphRelWindowFixed
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterBounds
public import PlasmaLean.Design.CircularMovingGraphRelPolarCover
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticDevices

/-! # Uniform angular localization on both sides of a meridian -/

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


theorem transverse_norm (φ : ℝ) (x : Space) : |transverse φ x| ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  unfold transverse
  linear_combination sq_nonneg (sin φ * x 1 + cos φ * x 0) +
    sq_nonneg (x 2) + ((x 0)^2+(x 1)^2) * cos_sq_add_sin_sq φ

theorem transverse_bound (φ : ℝ) (x y : Space) :
    |transverse φ y| ≤ |transverse φ x| + dist x y := by
  have a : transverse φ y = transverse φ x + transverse φ (y-x) := by
    simp only [transverse,PiLp.sub_apply]
    ring
  rw [a,dist_comm,dist_eq_norm]
  exact (abs_add_le _ _).trans (add_le_add_right (transverse_norm _ _) _)

theorem transverse_scale (φ d : ℝ) (x : Space) :
    transverse φ (d • x) = d * transverse φ x := by
  simp only [transverse,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem sine_near {x : ℝ} (hx : |x| ≤ π/2) : |x| ≤ π/2 * |sin x| := by
  have a := Real.mul_abs_le_abs_sin hx
  exact (show |x| = π/2 * (2/π * |x|) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left a pi_div_two_pos.le)

def meridians (φ : ℝ) : Fin 4 → ℝ := ![0,φ,φ+π,2*π]

theorem meridian_near {φ q : ℝ} (f : φ ∈ Icc 0 π) (h : q ∈ Icc 0 (2*π)) :
    ∃ i, meridians φ i ∈ Icc 0 (2*π) ∧
      dist q (meridians φ i) ≤ π/2 * |sin (q-φ)| := by
  obtain ⟨l,r⟩ := f
  obtain ⟨a,b⟩ := h
  simp only [Real.dist_eq]
  rcases le_total (q-φ) (-(π/2)) with k|k
  · refine ⟨0,?_,?_⟩
    · exact ⟨le_rfl,two_pi_pos.le⟩
    change |q-0| ≤ _
    have s := sine_near (show |q-φ+π| ≤ π/2 by rw [abs_le]; constructor <;> linarith)
    rw [sin_add_pi,abs_neg] at s
    rw [sub_zero,abs_of_nonneg a]
    exact (show q ≤ q-φ+π by linarith).trans ((le_abs_self _).trans s)
  rcases le_total (q-φ) (π/2) with t|t
  · refine ⟨1,show φ ∈ Icc 0 (2*π) from ⟨l,by linarith⟩,?_⟩
    exact sine_near (abs_le.mpr ⟨k,t⟩)
  rcases le_total (q-φ-π) (π/2) with u|u
  · refine ⟨2,show φ+π ∈ Icc 0 (2*π) from ⟨by linarith,by linarith⟩,?_⟩
    change |q-(φ+π)| ≤ _
    have s := sine_near (show |q-φ-π| ≤ π/2 by rw [abs_le]; constructor <;> linarith)
    rwa [sin_sub_pi,abs_neg,sub_sub] at s
  refine ⟨3,show 2*π ∈ Icc (0:ℝ) _ from ⟨two_pi_pos.le,le_rfl⟩,?_⟩
  change |q-2*π| ≤ _
  have s := sine_near (show |q-φ-2*π| ≤ π/2 by rw [abs_le]; constructor <;> linarith)
  rw [sin_sub_two_pi] at s
  rw [abs_of_nonpos (by linarith : q-2*π ≤ 0)]
  exact (show -(q-2*π) ≤ -(q-φ-2*π) by linarith).trans
    ((neg_le_abs _).trans s)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
