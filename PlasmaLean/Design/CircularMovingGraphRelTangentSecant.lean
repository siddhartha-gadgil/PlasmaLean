/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialCover
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorDevice

/-! # Projection of a short secant onto the pressure face -/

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
namespace Transit

variable {κ : ℝ≥0} {ρ h : ℝ} {x n : Space} {q : Plane}


def reach (κ : ℝ≥0) (ρ : ℝ) := 8 * (κ:ℝ) / ρ

def Admits (K : ℝ) (n : Space) : Prop :=
  ∃ v : Space, ⟪v,n⟫ = 0 ∧ v 1 = 1 ∧ ‖v‖ ≤ K

theorem from_secant (m : ‖n‖ = 1) (hp : 0 < h) (p : 0 < ρ)
    (c : ‖x‖ ≤ (κ:ℝ)*h) (y : ρ*h ≤ 2*|x 1|) (e : |⟪x,n⟫| ≤ ρ*h/4) :
    Admits (reach κ ρ) n := by
  let u := x - ⟪x,n⟫ • n
  have b : ‖⟪x,n⟫ • n‖ = |⟪x,n⟫| := by rw [norm_smul,m,Real.norm_eq_abs,mul_one]
  have a : ⟪u,n⟫ = 0 := by
    unfold u
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,m]
    ring
  have j : |(⟪x,n⟫ • n) 1| ≤ ρ*h/4 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (b.le.trans e)
  have k : ρ*h ≤ 4*|u 1| := by
    have q := abs_add_le (u 1) ((⟪x,n⟫ • n) 1)
    have w : u 1 + (⟪x,n⟫ • n) 1 = x 1 := by simp [u]
    rw [w] at q
    linarith
  have l : 0 < |u 1| := by linarith [mul_pos p hp]
  have z : ‖u‖ ≤ 2*((κ:ℝ)*h) := by
    have t := norm_sub_le x (⟪x,n⟫ • n)
    have f := abs_real_inner_le_norm x n
    rw [m,mul_one] at f
    rw [b] at t
    unfold u
    linarith
  refine ⟨(u 1)⁻¹ • u,by rw [real_inner_smul_left,a,mul_zero],?_,?_⟩
  · rw [PiLp.smul_apply,smul_eq_mul,inv_mul_cancel₀ (abs_pos.mp l)]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ l,reach,← mul_div_assoc,le_div_iff₀ p]
  exact (mul_le_mul_of_nonneg_right z p.le).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (κ:ℝ) by positivity)])


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
