/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationPressure

/-! # The two pressure jumps and their physical curvature coefficients -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


open Geometry

def curvature (Ψ : Space ≃ₜ Space) (i : CurvedFace) (f : Label) (B Z : Space → Space) :=
  ∫ p, normalJump (movedPoint Ψ i) (movedNormal Ψ i) B Z p * f p ^ 2 ∂cellMeasure

include u

theorem inner_solid : Solid Ψ i (core v.R v.z) := ⟨u.reg,v.dom.oi,u.inner,u.ref.oi⟩

theorem outer_solid : Solid Ψ o (core v.S v.w) := ⟨u.reg,v.dom.oo,u.outer,u.ref.oo⟩

theorem first_mem (z : Plane) :
    movedPoint Ψ i z ∈ closure (core v.R v.z) ∧
    movedPoint Ψ i z ∈ closure (core v.S v.w \ core v.R v.z) := by
  have e : movedPoint Ψ i z ∈ closure (core v.R v.z) := by
    rw [(inner_solid u).cl]
    exact Or.inr (mem_range_self z)
  exact ⟨e,subset_closure ⟨v.nested e,(inner_solid u).not_mem z⟩⟩

theorem last_mem (z : Plane) :
    movedPoint Ψ o z ∈ closure (core v.S v.w \ core v.R v.z) ∧
    movedPoint Ψ o z ∈ closure (W \ core v.S v.w) := by
  have e : movedPoint Ψ o z ∈ closure (core v.S v.w) := by
    rw [(outer_solid u).cl]
    exact Or.inr (mem_range_self z)
  have shell : closure (core v.S v.w \ closure (core v.R v.z)) =
      closure (core v.S v.w) \ core v.R v.z := by
    rw [← u.inner,← u.outer,← Ψ.image_closure,← Ψ.image_closure,← image_sdiff Ψ.injective,
      ← image_sdiff Ψ.injective,← Ψ.image_closure]
    exact congrArg (fun s => Ψ '' s) (i.closure_annulus o u.ref.oi u.ref.nest)
  refine ⟨closure_mono (sdiff_subset_sdiff_right subset_closure) ?_,?_⟩
  · rw [shell]
    exact ⟨e,fun x => (outer_solid u).not_mem z (v.nested (subset_closure x))⟩
  exact subset_closure ⟨u.gap e,(outer_solid u).not_mem z⟩

theorem Fields.jumps (a : Fields v H W) :
    (∀ z, (pressure a.middle (μ*q) - pressure a.first (μ*p)) (movedPoint Ψ i z) = 0) ∧
    (∀ z, (pressure a.last 0 - pressure a.middle (μ*q)) (movedPoint Ψ o z) = 0) := by
  constructor
  · intro z
    obtain ⟨m,n⟩ := first_mem u z
    rw [Pi.sub_apply,pressure,pressure,a.inner.same m,a.shell.same n,u.first,v.trace₁,v.trace₂]
    exact scale_jump u.pressure.1 (by rw [← mul_sub]; exact u.pressure.2.2.2.1 z)
  intro z
  obtain ⟨m,n⟩ := last_mem u z
  rw [Pi.sub_apply,pressure,pressure,a.shell.same m,a.outer.same n,u.last,v.trace₃,outer_trace u]
  exact scale_jump u.pressure.1 (by simpa only [sub_zero] using u.pressure.2.2.2.2 z)

theorem Fields.coefficients (a : Fields v H W) (f g : Label) :
    curve Ψ i f (pressure a.middle (μ*q) - pressure a.first (μ*p)) =
      curvature Ψ i f v.F v.G ∧
    curve Ψ o g (pressure a.last 0 - pressure a.middle (μ*q)) =
      curvature Ψ o g v.G (H+v.correction.Y) := by
  constructor
  · exact integral_congr_ae (ae_of_all _ fun x => congrArg (fun y => y * f x ^ 2)
      (factor_jump a.inner a.shell (inner_side v) (middle_side u)
        (first_mem u x).1 (first_mem u x).2 _ _))
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (fun y => y * g x ^ 2)
    (factor_jump a.shell a.outer (middle_side u) (outer_side u)
      (last_mem u x).1 (last_mem u x).2 _ _))

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
