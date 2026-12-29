/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticRatio

/-! # The exact density correction has zero first and second derivatives -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}


def DensityPath (u : WallData v H μ p q b i o U J D W Ψ C)
    (R : ℝ → Space ≃ₜ Space) (γ : ℝ) (d : ℝ → Plane → ℝ) :=
  d 0 = 1 ∧ ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧
    Response u R γ t (d t)

def deficit (Ψ : Space ≃ₜ Space) (o : CurvedFace) (Q : ℝ → Space ≃ₜ Space)
    (d : ℝ → Plane → ℝ) (t : ℝ) (z : Plane) :=
  materialDensity Ψ o Q t z * (d t z)⁻¹ - 1

include u

theorem Ballistic.law (a : Ballistic u Ω γ R Q P) (g : 0 < γ)
    (k : DensityPath u R γ d) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, boundaryLaw u Q γ t (d t) z = P t z := by
  filter_upwards [a.traction.regular,k.2,a.trace u] with t i b e z
  have j := density_unique u (a.given.admissible t) (a.given.smooth_at t)
    (b.2.load u a.given g) (signed_regular u a.given i.2.1.1.continuous i.2.1.2)
      b.2.2.2 i.2.2.2
  have h : boundaryLaw u R γ t (d t) z = P t z :=
    neg_injective (mul_left_cancel₀ (a.given.pos t (movedPoint Ψ o z)).ne'
      (mul_left_cancel₀ (u.reg.area_pos o z).ne' (congrFun j z)))
  have v₀ : ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [u.last]
    apply u.reg.tangent_perp o (congrFun u.last) z
    rw [v.trace₃]
    exact v.tangent₃ z
  rw [← h,boundaryLaw,boundaryLaw,frameFlux,frameFlux]
  congr 1
  rw [rank_one u a.given a.collar e z]
  exact adjust_agrees _ _ _ _ v₀

theorem Ballistic.flat_deficit (a : Ballistic u Ω γ R Q P) (m : 0 < μ*q)
    (g : 0 < γ) (k : DensityPath u R γ d) (z : Plane) :
    Two (fun t => deficit Ψ o Q d t z) 0 0 0 := by
  let x := movedPoint Ψ o z
  have j : Cubic Q := a.collar.reg
  have r : HasDerivAt (fun t => Fdot Q t x) 0 0 := by
    simpa [a.linearShell.zero] using j.mixed x
  have v := carried a.collar.regular a.collar.initial r (v.G x)
  have l := v.sq_norm.mul (Two.constant (1/2:ℝ))
  simp only [← div_eq_mul_one_div] at l
  have h : ContDiffAt ℝ 2 (fun t => d t z) 0 :=
    ((k.2.self_of_nhds.1 z).of_le (by norm_num : (2:ℕ∞ω) ≤ 3)).comp
      (f:=fun t => (t,z)) (0:ℝ) (contDiffAt_id.prodMk contDiffAt_const)
  have b := Twice h
  rw [show d 0 z = 1 by rw [k.1]; rfl] at b
  refine pressure_ratio (β:=μ*q) (γ:=γ)
    (jacobi a.collar.regular a.collar.initial r).reciprocal b l (by positivity)
      (a.pressure_jet u z) ?_
  have e : Two (fun t => P t z) (P 0 z) (firstRate P z) (secondRate P z) :=
    Twice (a.traction.path u z)
  exact e.congr ((a.law u g k).mono fun _ j => j z)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
