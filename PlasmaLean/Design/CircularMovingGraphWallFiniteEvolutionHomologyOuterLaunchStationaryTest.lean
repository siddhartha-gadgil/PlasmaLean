/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStationaryWork

/-! # Zero vacuum work of tangential variations -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


variable {Φ : Space ≃ₜ Space}
include u

theorem slide_work (a : Sliding (core v.S v.w) W R) (g : Chart W V Φ)
    (m : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y) :
    (∫ y in Φ '' (W \ core v.S v.w), first
      ((fun x => fderiv ℝ Φ x (Material.velocity R 0 x)) ∘ Φ.symm) Y 0 y) = 0 := by
  have f := outer_side u
  have e : (fun s => Gap.minimum (W \ core v.S v.w) (H+v.correction.Y) (afterChart R Φ s))
      =ᶠ[𝓝 0] fun _ => Load.energy (Φ '' (W \ core v.S v.w)) Y := by
    filter_upwards [a.after_track g v.dom.oo] with t h
    have b := a.after_chart g t
    rw [static_value f b (Track.static u h b g m),h.gap]
  have w := (hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq e
  have r : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (afterChart R Φ 0) Y :=
    by rwa [a.after_initial]
  have j := (r.rate_spatial f (fun s _ => a.after_chart g s) (a.after_regular g)
    (mem_univ _)).hasDerivAt univ_mem
  have h := j.unique w
  rw [a.after_velocity g,a.after_initial] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

omit u in
theorem invert_chart (g : Chart W V Φ) (x : Space) : (fderiv ℝ Φ x).IsInvertible :=
  invertible (R:=fun _ => Φ) (t:=0) (x:=x) (Gap.positive g x)

def pulledTest (Φ : Space ≃ₜ Space) (Z : Space → Space) (x : Space) :=
  (fderiv ℝ Φ x).inverse (Z x)

omit u in
theorem pulledTest_regular (g : Chart W V Φ) (b : ContDiff ℝ 3 Φ)
    (e : ContDiff ℝ 2 Z) : ContDiff ℝ 2 (pulledTest Φ Z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (((invert_chart g x).contDiffAt_map_inverse (n:=2)).comp x
    (b.fderiv_right (by norm_num)).contDiffAt).clm_apply e.contDiffAt

theorem stationary (g : Chart W V Φ) (b : ContDiff ℝ 3 Φ)
    (m : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y)
    (e : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ) (t : trace Ψ o (pulledTest Φ Z) = 0) :
    (∫ y in Φ '' (W \ core v.S v.w), first (Z ∘ Φ.symm) Y 0 y) = 0 := by
  have l : EqOn (pulledTest Φ Z) 0 Wᶜ := by
    intro x hx
    simp [pulledTest,r hx]
  obtain ⟨Q,a,w⟩ := slide u (pulledTest_regular g b e) l t
  have h := slide_work u a g m
  simpa only [w,pulledTest,fun x => (invert_chart g x).self_apply_inverse (Z x)] using h

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
