/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchResidual

/-! # The inner curvature jump in the pressure-shifted launch law -/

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
variable {d : ℝ × Space}


open Stress

def innerTerm (Ψ : Space ≃ₜ Space) (i : CurvedFace) (v : TraceVacuum l j A M G F)
    (V : Space → Space) :=
  Load.potential (normalJump (Forms.torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) (trace Ψ i V)

def innerEnergy (Ψ : Space ≃ₜ Space) (i : CurvedFace) (v : TraceVacuum l j A M G F)
    (V : Space → Space) :=
  Load.energy (core v.R v.z) (frozen V v.F) +
    Load.energy (core v.S v.w \ core v.R v.z) (frozen V v.G) + innerTerm Ψ i v V

include u

theorem shell_curl (y : Plane) : fieldCurl v.G (movedPoint Ψ o y) = 0 := by
  obtain ⟨E,s,z,_⟩ := u.pressure.2.2.1
  rw [u.last]
  exact (trace_curls v u.ref.oi u.ref.oo u.ref.nest
    (congrFun u.first) (congrFun u.last) u.inner u.outer s z).2.2.1 y

theorem shifted_jump (c : ContDiff ℝ 2 V) :
    movedFlux Ψ i (endFlux V v.G (μ*0)) - movedFlux Ψ i (endFlux V v.F (μ*(p-q))) =
      innerTerm Ψ i v V := by
  obtain ⟨pl,_,⟨_,vac,sub,_⟩,ji,_⟩ := u.pressure
  obtain ⟨c1,c2,_⟩ := trace_curls v u.ref.oi u.ref.oo u.ref.nest
    (congrFun u.first) (congrFun u.last) u.inner u.outer vac sub
  have bi (z) : WallPath.total v.F (μ*(p-q)) (Forms.torusMap v.R v.z z) =
      WallPath.total v.G (μ*0) (Forms.torusMap v.R v.z z) := by
    rw [WallPath.total,WallPath.total,v.trace₁,v.trace₂,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,norm_smul,
      mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
    have eq : l^2*(‖M z‖^2-‖A z‖^2) = 2*μ*(p-q) := by
      rw [ji z]
      field_simp
    linarith only [eq]
  exact (face_jump u.reg u.first v.dom.inner.immersion c
    v.coreVac.isOpen v.shellVac.isOpen v.coreVac.contDiffOn v.shellVac.contDiffOn
    v.dom.inside c1 c2 (fun z => by rw [v.trace₁]; exact v.tangent₁ z)
    (fun z => by rw [v.trace₂]; exact v.tangent₂ z) bi (f:=trace Ψ i V) (fun _ => rfl)).2

theorem plasma_bulk (c : ContDiff ℝ 2 V) (k : HasCompactSupport V) :
    volumeRate (core v.R v.z) v.F V (μ*(p-q)) +
      volumeRate (core v.S v.w \ core v.R v.z) v.G V (μ*0) =
    innerEnergy Ψ i v V - movedFlux Ψ o (endFlux V v.G (μ*0)) +
      (4/3)*(μ*(p-q))*(∫ x in core v.R v.z, fieldDiv V x ^ 2) := by
  have a := ((inner_side v).variations c k (μ*(p-q))).2
  have b := ((middle_side u).variations c k (μ*0)).2
  rw [← u.inner] at a
  rw [← u.outer,← u.inner,← image_sdiff Ψ.injective] at b
  have x := a.inner u.reg u.ref.oi u.axis u.ref.dom.ci
  have y := b.middle u.reg u.ref.oi u.ref.oo u.axis u.ref.dom.ci u.ref.dom.co u.ref.nest
  rw [u.inner] at x
  rw [image_sdiff Ψ.injective,u.outer,u.inner] at y
  rw [volume_form (inner_side v) c,volume_form (middle_side u) c,
    residual,residual,x,y,innerEnergy,← shifted_jump u c]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
