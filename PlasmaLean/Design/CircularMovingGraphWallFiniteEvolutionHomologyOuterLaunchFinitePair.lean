/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteTrack

/-! # Flux matching across the corrected material chart -/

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


theorem same_conormal (A B : Matrix) (u n : Space) (a : A.IsInvertible)
    (b : B.IsInvertible) (e : B = A + InnerProductSpace.rankOne ℝ u n) (v : Space) :
    B.det * ⟪B.inverse v,n⟫ = A.det * ⟪A.inverse v,n⟫ := by
  obtain ⟨w,rfl⟩ := b.surjective v
  have h : B.det = A.det * (1 + ⟪n,A.inverse u⟫) := e ▸ updated_det A u n a
  have r : B w = A w + ⟪n,w⟫ • u := by rw [e]; rfl
  rw [h,b.inverse_apply_self,r,map_add,map_smul,a.inverse_apply_self,inner_add_left,
    real_inner_smul_left,real_inner_comm n w,real_inner_comm n (A.inverse u)]
  ring

variable {Q : ℝ → Space ≃ₜ Space} {d : Plane → ℝ} {y : Plane} {b₀ : Space}

include u

theorem shear_pressure (a : CollarMotion (shellCollar u Ω) W Q)
    (e : Material.F Q t (movedPoint Ψ o y) = Material.F R t (movedPoint Ψ o y) +
        InnerProductSpace.rankOne ℝ b₀ (movedNormal Ψ o y))
    (j : Material.J Q t (movedPoint Ψ o y) = (d y)⁻¹) :
    pressure v.G Q (μ*q) γ t (Q t (movedPoint Ψ o y)) = boundaryLaw u R γ t d y := by
  have f : ⟪v.G (movedPoint Ψ o y),movedNormal Ψ o y⟫ = 0 := by
    rw [u.last]
    apply u.reg.tangent_perp o (congrFun u.last) y
    rw [v.trace₃]
    exact v.tangent₃ y
  rw [pull_pressure (a.positive t _) v.G (μ*q) γ,boundaryLaw,Adiabatic.formula,
    j,inv_inv,e,frameFlux]
  rw [real_inner_comm] at f
  simp [InnerProductSpace.rankOne_apply,f]

theorem shear_pair (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (m : Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y))
    (e : Material.F Q t (movedPoint Ψ o y) = Material.F R t (movedPoint Ψ o y) +
        InnerProductSpace.rankOne ℝ b₀ (movedNormal Ψ o y))
    (j : Material.J Q t (movedPoint Ψ o y) = (d y)⁻¹) (Z : Space → Space) :
    signedLoad Ψ o R t (boundaryLaw u R γ t d) y *
      trace Ψ o (pulledTest (R t) (Z ∘ R t)) y =
      areaRate Ψ o (fluxPull (Q t) ((-pressure v.G Q (μ*q) γ t) • Z)) y := by
  let x := movedPoint Ψ o y
  have i := same_conormal _ _ _ _ (invertible (a.pos t x)) (invertible (b.positive t x))
    e (Z (Q t x))
  rw [areaRate,fluxPull,Pi.smul_apply',Pi.neg_apply,map_smul,
    real_inner_smul_left,real_inner_smul_left,shear_pressure u b e j,signedLoad,
    trace,pulledTest,Function.comp_apply,← m]
  change movedArea Ψ o y * (Material.J R t x * -boundaryLaw u R γ t d y) *
      ⟪(Material.F R t x).inverse (Z (Q t x)),movedNormal Ψ o y⟫ =
    movedArea Ψ o y * (Material.J Q t x * (-boundaryLaw u R γ t d y *
      ⟪(Material.F Q t x).inverse (Z (Q t x)),movedNormal Ψ o y⟫))
  unfold Material.J
  linear_combination movedArea Ψ o y * boundaryLaw u R γ t d y * i

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
