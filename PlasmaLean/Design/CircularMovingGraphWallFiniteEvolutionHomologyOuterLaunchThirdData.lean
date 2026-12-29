/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdParallel

/-! # Surface force tests prescribed by the clock alone -/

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

namespace Third

open Quadratic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {S T : ℝ → Space ≃ₜ Space} {L₀ : Set (Space → Space)} {τ δ₀ : ℝ}
variable {B : Space → Space} {c e : Space}


/-- Input at the moving sheet. No extension of the motion through
the shell, kinetic density or normal shear enters this expression. -/
def drive (u : WallData v H μ p q b i o U J D W Ψ C) (R : ℝ → Space ≃ₜ Space)
    (d P : ℝ → Plane → ℝ) (z e : Plane) (t : ℝ) :=
  ⟪fderiv ℝ (fun y => d t y • frameFlux u R t y) z (angle u z),
    fderiv ℝ (R t ∘ movedPoint Ψ o) z e⟫ -
    (d t z)⁻¹ * fderiv ℝ (P t) z e

variable {A₀ : ℝ → Plane → Space}

include u

theorem frame_density (k : Matching u Ω R Q γ d A₀ t) :
    materialDensity Ψ o Q t = d t ∧ frameFlux u Q t = frameFlux u R t := by
  constructor
  · funext y
    rw [materialDensity,k.jac u,inv_inv]
  funext y
  rw [← field_frame u k.collar.regular,← field_frame u k.given.regular,
    show Q t ∘ movedPoint Ψ o = R t ∘ movedPoint Ψ o from funext k.values]

theorem prescribed (k : Matching u Ω R Q γ d A₀ t)
    (w : ∀ z, Quadratic.surfaceLoad u Q γ z t = P t z)
    (r : PiolaBalance (OpenShell v) v.G Q μ q σ γ t) (z e : Plane) :
    μ*σ*⟪fderiv ℝ (R t ∘ movedPoint Ψ o) z e,acceleration Q t (movedPoint Ψ o z)⟫ =
      drive u R d P z e t := by
  obtain ⟨f,h⟩ := frame_density u k
  have y := angular u k.collar.regular (fun x _ => k.collar.positive t x) r z e
  rw [f,h,show Q t ∘ movedPoint Ψ o = R t ∘ movedPoint Ψ o from funext k.values,
    show (fun z => Quadratic.surfaceLoad u Q γ z t) = P t from funext w] at y
  exact y

theorem density_rest (k : Matching u Ω R Q γ d A₀ t)
    (r : PiolaBalance (OpenShell v) v.G Q μ q σ γ t)
    (p : 0 < μ*q) (g : 0 < γ) (h : acceleration Q t (movedPoint Ψ o z) = 0) :
    fderiv ℝ (d t) z (angle u z) = 0 := by
  have w := parallel_zero (v.dom.oo.sdiff isClosed_closure) (Galerkin.side u)
    k.collar.regular (fun x _ => k.collar.positive t x) r _ (outer_closure u z) p g h
  have i : ContDiff ℝ 1 (Material.J Q t) :=
    (smooth_J k.collar.regular).comp (contDiff_const.prodMk contDiff_id)
  have c := (u.reg.point_smooth o).differentiable (by norm_num) z
  let x := movedPoint Ψ o z
  have y := (i.differentiable one_ne_zero x).hasFDerivAt.comp z c.hasFDerivAt
  have n := y.rpow_const (p:=(-1:ℝ)) (Or.inl (k.collar.positive t x).ne')
  simp only [Real.rpow_neg_one,Function.comp_apply] at n
  rw [← (frame_density u k).1]
  change fderiv ℝ (fun y => (Material.J Q t (movedPoint Ψ o y))⁻¹) z (angle u z) = 0
  rw [n.fderiv]
  simp [angle_spec u,w,x]

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
