/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentNearby

/-! # Uniform transversality from the polar covering alone -/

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


variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

/-- A tangential shift by one metre across the target plane costs at
most a fixed number of metres along the face. The estimate does not
require the Lipschitz covering itself to be differentiable. -/
theorem admits (a : PhysicalFace Ψ j) (p : 0 < ρ)
    (s : PolarCover κ (range (movedPoint Ψ j)))
    (zero : movedPoint Ψ j q 1 = 0) (floor : ρ < √(r2 (movedPoint Ψ j q))) :
    Admits (reach κ ρ) (outward Ψ j q) := by
  obtain ⟨d,c,_,_,k⟩ := a.reg.defining j isClosed_empty (empty_disjoint _)
  have e := ((c.differentiable (by norm_num)) (movedPoint Ψ j q)).hasFDerivAt
  let u := ρ/(4*((κ:ℝ)+1))
  have pu : 0 < u := by unfold u; positivity
  have t := e.isLittleO.def pu
  obtain ⟨y,h,⟨r,rfl⟩,v,ph,l,b⟩ := nearby s p (mem_range_self q) zero floor t
  have un : ‖outward Ψ j q‖ = 1 := by rw [outward,norm_neg,a.reg.normal_unit]
  refine from_secant un ph p l b ?_
  change ‖d (movedPoint Ψ j r) - d (movedPoint Ψ j q) - (fderiv ℝ d (movedPoint Ψ j q))
    (movedPoint Ψ j r - movedPoint Ψ j q)‖ ≤ u * ‖movedPoint Ψ j r - movedPoint Ψ j q‖ at v
  rw [(k r).1,(k q).1,sub_zero,zero_sub,norm_neg,Real.norm_eq_abs] at v
  rw [outward,inner_neg_right,abs_neg,← (k q).2,real_inner_comm,inner_gradient_left]
  refine (v.trans (mul_le_mul_of_nonneg_left l pu.le)).trans ?_
  have ce : u * (((κ:ℝ)+1)*h) = ρ*h/4 := by
    dsimp [u]
    field_simp
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) ph.le) pu.le).trans_eq ce


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
