/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteResponse

/-! # Uniqueness of the density selected by all virtual tests -/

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


variable {d e : Plane → ℝ}

include u

theorem Response.load (a : SmoothClock W R) (g : 0 < γ) (h : Response u R γ t d) :
    FaceRegular o 0 (signedLoad Ψ o R t (boundaryLaw u R γ t d)) := by
  have k : Continuous (frameFlux u R t) :=
    (frame_flux u a).continuous.comp (continuous_const.prodMk continuous_id)
  have b : Continuous (boundaryLaw u R γ t d) :=
    ((k.norm.pow 2).div_const 2).mul (h.1.1.continuous.pow 2) |>.add
      (continuous_const.mul ((Real.continuous_rpow_const g.le).comp h.1.1.continuous))
  refine ⟨contDiff_zero.mpr ((u.reg.area_smooth o).continuous.mul
    ((a.det.continuous.comp (continuous_const.prodMk (u.reg.point_smooth o).continuous)).mul
      b.neg)),?_⟩
  intro y z f
  simp only [signedLoad,boundaryLaw,movedArea_descends Ψ o _ _ f,movedPoint,f,
    frame_single u R t _ _ f,h.1.2 _ _ f]

theorem Response.unique (a : SmoothClock W R) (p₀ : 0 < μ*q) (g : 0 < γ)
    (h : Response u R γ t d) (s : Response u R γ t e) : d = e := by
  obtain ⟨_,b⟩ := a.chart t
  have m := density_unique u b (a.smooth_at t) (h.load u a g) (s.load u a g) h.2.2 s.2.2
  funext z
  have p := u.reg.area_pos o z
  have f := Gap.positive (R:=R) (t:=t) b (movedPoint Ψ o z)
  have r := congrFun m z
  rw [signedLoad,signedLoad] at r
  apply (Adiabatic.strict p₀ g (frameFlux u R t z)).injOn
    (show d z ∈ Ici 0 from (h.2.1 z).le) (show e z ∈ Ici 0 from (s.2.1 z).le)
  exact neg_injective (mul_left_cancel₀ f.ne' (mul_left_cancel₀ p.ne' r))

theorem finite_response (a : SmoothClock W R) (p₀ : 0 < μ*q) (g : 0 < γ) :
    ∃ d : ℝ → Plane → ℝ, d 0 = 1 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧
      ∀ e : Plane → ℝ, Response u R γ t e ↔ e = d t := by
  obtain ⟨d,z,w⟩ := adiabatic_response u a p₀ g
  refine ⟨d,z,?_⟩
  filter_upwards [w] with t v
  exact ⟨v.1,fun _ => ⟨fun f => f.unique u a p₀ g v.2,fun e => e.symm ▸ v.2⟩⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
