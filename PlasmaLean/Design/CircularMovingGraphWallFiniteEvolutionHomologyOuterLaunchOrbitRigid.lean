/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitHull

/-! # Arbitrary rigid one-parameter surface histories -/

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
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


include u

/-- For every rigid one-parameter group, including a general screw,
the convex hull may only translate at one constant velocity. -/
theorem rigid_hull (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _)
    (e : ∀ s t x, R s (R t x) = R (s+t) x)
    (b : ∀ s, Isometry (R s)) (g : SurfaceHistory v m R) :
    ∃ w, TranslatingHull (frontier (core v.S v.w)) R w := by
  obtain ⟨k,j⟩ := compact_face u
  exact orbit_translate u a h r hm (affine_rigid c z e b) g (rigid_widths k j b)

/-- The entire convex hull has to be rotationally symmetric if a
rotation is observed even on an arbitrarily short forward interval. -/
theorem rotation_hull (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _)
    (e : ∀ s t x, R s (R t x) = R (s+t) x)
    (b : ∀ s, Isometry (R s)) (g : SurfaceHistory v m R)
    (f : ∃ y, ∀ s, R s y = y) (t : ℝ) :
    closure (convexHull ℝ (R t '' frontier (core v.S v.w))) =
      closure (convexHull ℝ (frontier (core v.S v.w))) := by
  obtain ⟨y,l⟩ := f
  obtain ⟨k,_⟩ := compact_face u
  obtain ⟨B,d⟩ := k.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y:=y))).continuousOn
  apply orbit_fixed u a h r hm (affine_rigid c z e b) g _ t
  refine ⟨B + ‖y‖,fun t x hx => ?_⟩
  have j := (b t).dist_eq x y
  rw [l t,dist_eq_norm,dist_eq_norm] at j
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (j.trans_le (d x hx)) _)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
