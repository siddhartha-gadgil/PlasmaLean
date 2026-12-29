/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCofactor

/-! # Exact pressure transmitted by the shell for arbitrary normal derivatives -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


/-- Pressure per reference area. The scale changes the tangential
metric. The transverse derivative enters only through its determinant. -/
def load (r J : ℝ) (B : Space) (p γ : ℝ) :=
  r^2 * ((J⁻¹*r)^2 * ‖B‖^2/2 + p * J ^ (-γ))

theorem normal_force (j : 0 < Material.J R t x) {n : Space} (l : ‖n‖ = 1)
    (h : ∀ z, ⟪z,n⟫ = 0 → Material.F R t x z = r • z)
    (b : ⟪X x,n⟫ = 0) (μ q γ : ℝ) :
    piolaAt X R μ q γ t x n = -load r (Material.J R t x) (X x) (μ*q) γ • n := by
  have u := area_normal (invertible j) l h
  change (Material.F R t x).det • stressAt X R μ q γ t (R t x)
    ((Material.F R t x).inverse.adjoint n) = _
  rw [← map_smul,u,stress_image j,h _ b,map_smul,cauchy_apply,
    real_inner_smul_left,real_inner_smul_left,b,mul_zero,mul_zero,zero_smul,zero_sub,
    smul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,load,neg_smul,smul_neg,smul_smul]

include u

theorem derivative_on_sheet (a : MotionOn v W m I)
    (h : EqOn (m.shell t) (move d) (range (Forms.torusMap v.S v.w))) (y : Plane)
    (z : Space) (e : ⟪z,movedNormal Ψ o y⟫ = 0) :
    Material.F m.shell t (Forms.torusMap v.S v.w y) z = (1+d.1) • z := by
  have g : ContDiff ℝ 2 (m.shell t) := a.shell.comp (contDiff_const.prodMk contDiff_id)
  let T := Forms.torusMap v.S v.w
  obtain ⟨w,b⟩ := tangent_of_normal_zero (v.dom.outer.immersion y) (u.reg.normal_unit o y)
    (fun z => u.reg.tangent_perp o (congrFun u.last) y ⟨z,rfl⟩) e
  have s := (v.dom.outer.contDiff_torusMap.differentiable (by norm_num) y).hasFDerivAt
  have i := ((g.differentiable (by norm_num) (T y)).hasFDerivAt.comp y s).fderiv
  have j : m.shell t ∘ T = move d ∘ T := funext (fun x => h (mem_range_self x))
  rw [show T = Forms.torusMap v.S v.w from rfl] at j
  rw [j,((move_derivative d _).comp y s).fderiv] at i
  rw [← b]
  exact congrArg (fun L : Plane →L[ℝ] Space => L w) i.symm

theorem shell_positive (a : MotionOn v W m I) (ht : t ∈ I) (y : Plane) :
    0 < Material.J m.shell t (Forms.torusMap v.S v.w y) :=
  a.shellPos t ht _ (((shell_face v.dom.oi v.dom.oo v.nested).subset
    ((Faces.last u).subset (mem_range_self y))).1)

theorem traction (a : MotionOn v W m I) (ht : t ∈ I)
    (h : EqOn (m.shell t) (move d) (range (Forms.torusMap v.S v.w))) (y : Plane) :
    let x := Forms.torusMap v.S v.w y
    piolaAt v.G m.shell μ q γ t x (movedNormal Ψ o y) =
      -load (1+d.1) (Material.J m.shell t x) (v.G x) (μ*q) γ • movedNormal Ψ o y := by
  refine normal_force (shell_positive u a ht y) (u.reg.normal_unit o y)
    (derivative_on_sheet u a h y) ?_ μ q γ
  apply u.reg.tangent_perp o (congrFun u.last) y
  rw [v.trace₃]
  exact v.tangent₃ y

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
