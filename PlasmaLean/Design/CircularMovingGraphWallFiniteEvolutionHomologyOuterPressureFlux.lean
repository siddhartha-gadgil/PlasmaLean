/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPhysicalPressure

/-! # The shell boundary functional depends only on the physical total pressure -/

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

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem pressure_pair (j : 0 < Material.J R t x) {n : Space} (h : ⟪V x,n⟫ = 0)
    (Z : Space → Space) (μ q γ : ℝ) :
    ⟪surfaceVector V R μ q γ t (Z ∘ R t) x,n⟫ =
    ⟪fluxPull (R t) ((-pressure V R (μ*q) γ t) • Z) x,n⟫ := by
  have i := invertible j
  have z : ⟪pushField (R t) V (R t x),(Material.F R t x).inverse.adjoint n⟫ = 0 := by
    rw [pushField,Homeomorph.symm_apply_apply,real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_right]
    change _ * ⟪(Material.F R t x).inverse (Material.F R t x (V x)),n⟫ = _
    rw [i.inverse_apply_self,h,mul_zero]
  rw [surfaceVector,ContinuousLinearMap.adjoint_inner_left,Function.comp_apply,piolaAt,piola]
  change ⟪Z (R t x),Material.J R t x •
      stressAt V R μ q γ t (R t x) ((Material.F R t x).inverse.adjoint n)⟫ =
    ⟪Material.J R t x • (Material.F R t x).inverse
      (-pressure V R (μ*q) γ t (R t x) • Z (R t x)),n⟫
  rw [stressAt,cauchy_apply,z,zero_smul,zero_sub,real_inner_smul_right,inner_neg_right,
    real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right,real_inner_smul_left,
    map_smul,real_inner_smul_left,pressure]
  ring

include u

theorem pressure_work (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y) (c : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ) :
    (∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y) =
      movedFlux Ψ o (fluxPull (m.shell t) ((-pressure v.G m.shell (μ*q) γ t) • Z)) := by
  have h : ContDiff ℝ 2 (m.shell t) :=
    a.shell.comp (contDiff_const.prodMk contDiff_id)
  rw [shell_work u a ht w (c.comp (h.of_le (by norm_num))) c f (fun _ _ => rfl),
    flux_rate u.reg,flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  rw [areaRate,areaRate,u.last]
  apply congrArg (movedArea Ψ o y * ·)
  apply pressure_pair (shell_positive u a ht y)
  apply u.reg.tangent_perp o (congrFun u.last) y
  rw [v.trace₃]
  exact v.tangent₃ y

theorem pressure_transport (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y) (c : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ)
    (b : Regular R) (p₀ : Oriented R t (core v.S v.w))
    (e : R t '' core v.S v.w = m.gap t '' core v.S v.w) :
    (∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y) =
      movedFlux Ψ o (fluxPull (R t) ((-pressure v.G m.shell (μ*q) γ t) • Z)) := by
  obtain ⟨P,k,l⟩ := pressure_cut a.shell (a.shellPos t ht) (middle_side u) (μ*q) γ
  have i : R t '' range (movedPoint Ψ o) = m.shell t '' range (movedPoint Ψ o) := by
    rw [u.last,Faces.last u,(R t).image_frontier,e,← (m.gap t).image_frontier,
      shell_image v.dom.oi v.dom.oo v.nested (a.shellImage _ ht)]
  have d : EqOn ((-P) • Z) ((-pressure v.G m.shell (μ*q) γ t) • Z)
      (m.shell t '' range (movedPoint Ψ o)) := by
    rw [u.last]
    rintro _ ⟨x,hx,rfl⟩
    have j := ((shell_face v.dom.oi v.dom.oo v.nested).subset ((Faces.last u).subset hx)).1
    rw [Pi.smul_apply',Pi.smul_apply',Pi.neg_apply,Pi.neg_apply,l (mem_image_of_mem _ j)]
  have h := pull_eq u.reg (o:=o) (Φ:=R t)
    (X:=(-P) • Z) (V:=(-pressure v.G m.shell (μ*q) γ t) • Z) (by rw [i]; exact d)
  rw [pressure_work u a ht w c f,← pull_eq u.reg d,← h]
  exact surface_flux u a ht (k.neg.smul c) b p₀ e

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
