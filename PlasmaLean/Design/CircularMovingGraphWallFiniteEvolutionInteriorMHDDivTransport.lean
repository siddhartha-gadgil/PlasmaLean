/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDDivergence

/-! # The divergence defect obeys the continuity equation -/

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

namespace Evolution

open Material WallVacuum

namespace Interior.Solenoidal

variable {X Y : ℝ × Space → Space} {t α : ℝ} {x : Space} {z : ℝ × Space}

theorem div_weighted (c : ContDiffAt ℝ 2 X (t,x)) (d : DifferentiableAt ℝ Y (t,x)) :
    fieldDiv (fun y => divergence X (t,y) • Y (t,y)) x =
      fderiv ℝ (divergence X) (t,x) (0,Y (t,x)) +
        divergence X (t,x) * divergence Y (t,x) := by
  rw [fieldDiv_smul (slice (ddiv c).differentiableAt).differentiableAt
    (slice d).differentiableAt,QSRank.along,(slice (ddiv c).differentiableAt).fderiv,
    divergence_eq d]
  rfl

/-- Only the spatial neighborhood of the point on the current slice
is used in differentiating induction. -/
theorem continuity (c : ContDiffAt ℝ 2 X (t,x)) (d : ContDiffAt ℝ 2 Y (t,x))
    (law : ∀ᶠ y in 𝓝 x, directional 1 X Y (t,y) =
      directional 0 Y X (t,y) - divergence X (t,y) • Y (t,y)) :
    fderiv ℝ (divergence Y) (t,x) (1,X (t,x)) =
      -divergence Y (t,x) * divergence X (t,x) := by
  have dx := c.differentiableAt (by norm_num)
  have dy := d.differentiableAt (by norm_num)
  have a := (ddirectional 1 d dx).differentiableAt
  have b := (ddirectional 0 c dy).differentiableAt
  have j := (slice b).differentiableAt
  have l : DifferentiableAt ℝ (fun y => divergence X (t,y) • Y (t,y)) x :=
    (slice (ddiv c).differentiableAt).differentiableAt.smul (slice dy).differentiableAt
  have e : (fun y => directional 1 X Y (t,y)) =ᶠ[𝓝 x]
      ((fun y => directional 0 Y X (t,y)) - fun y => divergence X (t,y) • Y (t,y)) := law
  have r : divergence (directional 1 X Y) (t,x) =
      divergence (directional 0 Y X) (t,x) -
        fieldDiv (fun y => divergence X (t,y) • Y (t,y)) x := by
    rw [divergence_eq a,divergence_eq b,fieldDiv,e.fderiv_eq,
      fderiv_sub j l,divOp_sub]
    rfl
  rw [commutator 1 d dx,commutator 0 c dy,div_weighted c dy,trace_cycle] at r
  linarith

variable {Ω : Set Space} {U G : ℝ → Space → Space}

/-- The magnetic divergence transports as a density, even if the
field is not solenoidal outside the open set under consideration. -/
theorem defect (o : IsOpen Ω) (hx : x ∈ Ω)
    (c : ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry U) (t,y))
    (d : ∀ y ∈ Ω, ContDiffAt ℝ 2 (Function.uncurry G) (t,y))
    (h : ∀ y ∈ Ω, advect U G t y = fderiv ℝ (U t) y (G t y) - fieldDiv (U t) y • G t y) :
    fderiv ℝ (divergence (Function.uncurry G)) (t,x) (1,U t x) =
      -divergence (Function.uncurry G) (t,x) * fieldDiv (U t) x := by
  have k (y) (m : y ∈ Ω) := (c _ m).differentiableAt (by norm_num)
  have r : ∀ᶠ y in 𝓝 x, directional 1 (Function.uncurry U) (Function.uncurry G) (t,y) =
      directional 0 (Function.uncurry G) (Function.uncurry U) (t,y) -
        divergence (Function.uncurry U) (t,y) • G t y := by
    filter_upwards [o.mem_nhds hx] with y hy
    rw [divergence_eq (k _ hy)]
    have b : fderiv ℝ (U t) y = spatial (Function.uncurry U) (t,y) := (slice (k _ hy)).fderiv
    exact (h y hy).trans (by rw [b]; rfl)
  have l := continuity (c _ hx) (d _ hx) r
  rw [divergence_eq (k _ hx)] at l
  exact l

end Interior.Solenoidal

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
