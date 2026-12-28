/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalFamily

/-! # The physical angular form is unchanged by positive dilation -/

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


theorem scale_turn {d : ℝ} (p : 0 < d) : scale d turn = turn := by
  funext z
  have e : r2 (Dilation.back d z) = d⁻¹ ^ 2 * r2 z := by
    simp [r2,Dilation.back,mul_pow,mul_add]
  ext i
  simp only [turn,scale,Pi.smul_apply,toroidal,winv,e,mul_inv,← inv_pow,inv_inv]
  fin_cases i <;> simp [Dilation.back] <;> field_simp

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {h M : ℝ} {G : Space → Space}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem turn_current (pl : 0 < Λ) (t : ℝ) :
    currentSI r turn t = ∫ z, ⟪densitySI r t z,turn z⟫ := by
  rw [currentSI,scale_turn (mul_pos light_pos pl)]

theorem turn_flux (pl : 0 < Λ) (t : ℝ) :
    flux r turn t = ε * ∫ z, ⟪vesselE r t z,turn z⟫ := by
  rw [flux,scale_turn (mul_pos light_pos pl)]

/-- A lifted spatial path with integral toroidal winding k has period k,
irrespective of its poloidal motion. In particular meridians give zero. -/
theorem turn_winding {R ϕ Z speed : ℝ → ℝ} {w : ℝ → Space} {a b : ℝ} {k : ℤ}
    (path : ∀ s ∈ uIcc a b, HasDerivAt (fun u => cylPoint (R u) (ϕ u) (Z u)) (w s) s)
    (velocity : ∀ s ∈ uIcc a b, HasDerivAt ϕ (speed s) s)
    (radius : ∀ s ∈ uIcc a b, 0 < R s) (finite : IntervalIntegrable speed volume a b)
    (winding : ϕ b = ϕ a + k * (2*π)) :
    (∫ s in a..b, ⟪turn (cylPoint (R s) (ϕ s) (Z s)),w s⟫) = k := by
  rw [turn_circulation path velocity radius finite, winding, add_sub_cancel_left]
  field_simp

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
