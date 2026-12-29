/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdAngle

/-! # Elimination of the magnetic terms along the field -/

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


theorem pressure_derivative (a : Regular Q) (j : 0 < Material.J Q t x)
    (h : ContDiffAt ℝ 1 B x) (μ q γ : ℝ) (e : Space) :
    fderiv ℝ (pressure B Q μ q γ t) x e =
      (Material.J Q t x)⁻¹ * ⟪fderiv ℝ (frozen B Q t) x e, Material.F Q t x (B x)⟫ +
      μ*q*((-γ)*(Material.J Q t x)^(-γ-1)) * fderiv ℝ (Material.J Q t) x e := by
  have i : ContDiff ℝ 1 (Material.J Q t) := (smooth_J a).comp (contDiff_const.prodMk contDiff_id)
  have g := (regular a j h μ q γ).1.differentiableAt one_ne_zero
  have n := (((i.differentiable one_ne_zero x).hasFDerivAt.rpow_const (p:=-γ)
    (Or.inl j.ne')).const_mul (μ*q))
  have d : DifferentiableAt ℝ (total (frozen B Q t) 0) x := by
    unfold total
    simp only [add_zero,div_eq_mul_inv]
    exact (g.inner ℝ g).mul_const _
  have w : pressure B Q μ q γ t = total (frozen B Q t) 0 +
      (fun y => μ*q*(Material.J Q t y)^(-γ)) := by
    ext y
    simp only [pressure,total,real_inner_self_eq_norm_sq,Pi.add_apply,add_zero]
  rw [w,fderiv_add d n.differentiableAt,add_apply,total_rate g,n.fderiv]
  simp only [frozen,real_inner_smul_right,smul_apply,smul_eq_mul]
  ring

/-- Gas pressure alone determines the parallel acceleration. The
right side contains only the derivative of the Jacobian along B. -/
theorem parallel (o : IsOpen D) (s : Side D B) (a : Regular Q) (j : Oriented Q t D)
    (r : PiolaBalance D B Q μ q σ γ t) (x : Space) (hx : x ∈ closure D) :
    μ*σ*⟪Material.F Q t x (B x),acceleration Q t x⟫ =
      Material.J Q t x * (μ*q) * γ * (Material.J Q t x)^(-γ-1) *
        fderiv ℝ (Material.J Q t) x (B x) := by
  obtain ⟨U,l,m,k⟩ := s.ext
  have e := k.contDiffAt (l.mem_nhds (m hx))
  have b := j x hx
  rw [material o s a j r x hx,pressure_derivative a b e]
  field_simp
  ring

theorem parallel_zero (o : IsOpen D) (s : Side D B) (a : Regular Q) (j : Oriented Q t D)
    (r : PiolaBalance D B Q μ q σ γ t) (x : Space) (hx : x ∈ closure D)
    (p : 0 < μ*q) (g : 0 < γ) (z : acceleration Q t x = 0) :
    fderiv ℝ (Material.J Q t) x (B x) = 0 := by
  have i := parallel o s a j r x hx
  rw [z,inner_zero_right,mul_zero] at i
  have l := j x hx
  exact (mul_eq_zero.mp i.symm).resolve_left (by positivity)

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
