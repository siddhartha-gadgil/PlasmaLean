/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationProjection

/-! # Smooth retractions carrying tangential vacuum traces on a union of sheets -/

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

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

/-- Only the trace must be smooth.  The initial extension of the field can be just C¹. -/
structure Retraction (U : Set Space) (B X : Space → Space) (d : Space → ℝ) (x : Space) : Prop where
  c : ContDiffAt ℝ 14 X x
  t : ContDiffAt ℝ 14 (B ∘ X) x
  s : ContDiffAt ℝ 14 d x
  z : d x = 0
  unit : ‖gradient d x‖ = 1
  plane : ∀ v : Space, fderiv ℝ X x v = v - ⟪v,gradient d x⟫ • gradient d x
  tangent : ⟪B x,gradient d x⟫ = 0
  on : X x = x
  onto : ∀ᶠ y in 𝓝 x, X y ∈ U

def Reach (U : Set Space) (B : Space → Space) : Prop :=
  ∃ (X : Space → Space) (d : Space → ℝ), ∀ x ∈ U, Retraction U B X d x

theorem reach (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i)
    (a : ContDiff ℝ 14 (B ∘ movedPoint Ψ i))
    (t : ∀ p, ⟪B (movedPoint Ψ i p),outward Ψ i p⟫ = 0) :
    Reach (range (movedPoint Ψ i)) B := by
  refine ⟨foot b,distOut b,?_⟩
  rintro _ ⟨p,rfl⟩
  have n : gradient (distOut b) (movedPoint Ψ i p) = outward Ψ i p := by
    exact ext_inner_left ℝ fun v => by rw [inner_gradient_right,dist_deriv b h]; rfl
  refine ⟨foot_reg h b p,trace_reg h b p a,dist_reg h b p,Geometry.dist_zero b p,
    ?_,?_,?_,retract b p,Eventually.of_forall fun y => mem_range_self _⟩
  · rw [n]; exact Geometry.length h i p
  · rw [n]; exact projection h b p
  rw [n]; exact t p

theorem Retraction.patch {Y : Space → Space} {e : Space → ℝ}
    (a : Retraction U B X d x) (m : U ⊆ N) (r : Y =ᶠ[𝓝 x] X) (q : e =ᶠ[𝓝 x] d) :
    Retraction N B Y e x := by
  have n : gradient e x = gradient d x := by rw [_root_.gradient,_root_.gradient,q.fderiv_eq]
  refine ⟨a.c.congr_of_eventuallyEq r,a.t.congr_of_eventuallyEq (r.fun_comp B),
    a.s.congr_of_eventuallyEq q,q.self_of_nhds.trans a.z,?_,?_,?_,
    r.self_of_nhds.trans a.on,?_⟩
  · rw [n]; exact a.unit
  · rw [n,r.fderiv_eq]; exact a.plane
  · rw [n]; exact a.tangent
  filter_upwards [r,a.onto] with y ry hy using ry.symm ▸ m hy

theorem Reach.join (a : Reach U B) (c : Reach D B)
    (o : U ⊆ interior N) (m : D ⊆ (closure N)ᶜ) : Reach (U ∪ D) B := by
  obtain ⟨X,d,r⟩ := a
  obtain ⟨Y,e,t⟩ := c
  refine ⟨N.piecewise X Y,N.piecewise d e,?_⟩
  rintro x (f|f)
  · exact (r x f).patch subset_union_left
      ((show ∀ᶠ y in 𝓝 x, y ∈ N from mem_interior_iff_mem_nhds.mp (o f)).mono fun _ l => piecewise_eq_of_mem _ _ _ l)
      ((show ∀ᶠ y in 𝓝 x, y ∈ N from mem_interior_iff_mem_nhds.mp (o f)).mono fun _ l => piecewise_eq_of_mem _ _ _ l)
  have g : ∀ᶠ y in 𝓝 x, y ∉ N := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (m f)] with y v using
      fun y₀ => v (subset_closure y₀)
  exact (t x f).patch subset_union_right
    (g.mono fun _ l => piecewise_eq_of_notMem _ _ _ l)
    (g.mono fun _ l => piecewise_eq_of_notMem _ _ _ l)

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
