/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkGauss

/-! # Cancellation of both material fluxes for the full family of joined tests -/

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

theorem CollarMotion.inner_fixed (a : CollarMotion (shellCollar u Ω) W Q)
    (t : ℝ) (y : Plane) :
    ⇑(Q t) =ᶠ[𝓝 (Forms.torusMap v.R v.z y)] id := by
  obtain ⟨K,c,s,b⟩ := a.support
  have h : Forms.torusMap v.R v.z y ∉ K := fun k => (s k).2
    (frontier_subset_closure ((Faces.first u).subset (mem_range_self _)))
  filter_upwards [c.isClosed.isOpen_compl.mem_nhds h] with x hx
  have w := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (displacement Q t)
    from fun e => hx (b _ e))
  change Q t x - x = 0 at w
  exact sub_eq_zero.mp w

theorem CollarMotion.inner_jump (a : CollarMotion (shellCollar u Ω) W Q)
    (w : Joined (Forms.torusMap v.R v.z) (Q t) X Z) (γ : ℝ) :
    movedFlux Ψ i (stress X v.F (μ*p)) =
      movedFlux Ψ i (surfaceVector v.G Q μ q γ t (Z ∘ Q t)) := by
  have e : ⇑(Q t) ∘ Forms.torusMap v.R v.z = Forms.torusMap v.R v.z :=
    funext fun y => (a.inner_fixed u t y).self_of_nhds
  have k : Joined (Forms.torusMap v.R v.z) (Homeomorph.refl _) X Z := by
    intro y
    obtain ⟨r,f⟩ := w y
    rw [e,show Q t _ = _ from congrFun e y] at f
    exact ⟨r,f⟩
  have j : Joined (Forms.torusMap v.S v.w) (Homeomorph.refl _) Z Z :=
    fun _ => ⟨0,by rw [map_zero,sub_self]⟩
  rw [(Rest.jumps u k j).1,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  rw [areaRate,areaRate,u.first]
  have l := a.inner_fixed u t y
  let x := Forms.torusMap v.R v.z y
  have d : Q t x = x := l.self_of_nhds
  have f : Material.F Q t x = ContinuousLinearMap.id ℝ Space :=
    (l.fderiv_eq (𝕜:=ℝ)).trans (fderiv_id (𝕜:=ℝ))
  have g : Material.J Q t x = 1 := by rw [Material.J,f]; simp [ContinuousLinearMap.det]
  have n : ⟪v.G x,movedNormal Ψ i y⟫ = 0 := by
    apply u.reg.tangent_perp i (congrFun u.first) y
    rw [v.trace₂]
    exact v.tangent₂ y
  rw [pressure_pair (a.positive t x) n]
  rw [fluxPull,Pi.smul_apply',Pi.neg_apply,pull_pressure (a.positive t x) v.G (μ*q) γ,
    g,f,d]
  simp [stress,total,n,inner_sub_left,real_inner_smul_left,
    (show fderiv ℝ (Q t) x = ContinuousLinearMap.id ℝ Space from f),x,
    ContinuousLinearMap.det]
  ring

theorem CollarMotion.outer_jump (a : CollarMotion (shellCollar u Ω) W Q)
    (w : Joined (Forms.torusMap v.S v.w) (Q t) Z V) (γ : ℝ) :
    movedFlux Ψ o (surfaceVector v.G Q μ q γ t (Z ∘ Q t)) =
      movedFlux Ψ o (fluxPull (Q t) ((-pressure v.G Q (μ*q) γ t) • V)) := by
  rw [Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  rw [areaRate,areaRate,u.last]
  let x := Forms.torusMap v.S v.w y
  have n : ⟪v.G x,movedNormal Ψ o y⟫ = 0 := by
    apply u.reg.tangent_perp o (congrFun u.last) y
    rw [v.trace₃]
    exact v.tangent₃ y
  obtain ⟨r,h⟩ := w y
  have d := ((a.chart t).smooth.differentiable (by norm_num)) x
  rw [fderiv_comp y d (v.dom.outer.contDiff_torusMap.differentiable (by norm_num) y),
    ContinuousLinearMap.comp_apply] at h
  let A := fderiv ℝ (Q t) x
  have z : ⟪A.inverse (Z (Q t x)),movedNormal Ψ o y⟫ =
      ⟪A.inverse (V (Q t x)),movedNormal Ψ o y⟫ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left,← map_sub,← h,(invert_chart (a.chart t) x).inverse_apply_self]
    exact u.reg.tangent_perp o (congrFun u.last) y ⟨r,rfl⟩
  rw [pressure_pair (a.positive t x) n]
  simp only [fluxPull,Pi.smul_apply',map_smul,real_inner_smul_left]
  exact congrArg (fun s => _ * (_ * (_ * s))) z

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
