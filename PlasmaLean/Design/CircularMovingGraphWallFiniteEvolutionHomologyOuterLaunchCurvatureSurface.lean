/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCurvatureLabel

/-! # The exact second fundamental form condition at every material label -/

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

theorem stays_on_face (a : Solution v H W μ p q ρ σ γ m I)
    (r : I ∈ 𝓝[>] (0:ℝ)) (g : SurfaceHistory v m R)
    (hx : x ∈ frontier (core v.S v.w)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), label R m.shell t x ∈ range (movedPoint Ψ o) := by
  rw [u.last,Faces.last u]
  filter_upwards [r,g] with t ht e
  have i := (shell_image v.dom.oi v.dom.oo v.nested (a.motion.shellImage t ht)).trans e
  obtain ⟨y,hy,j⟩ := i.subset (mem_image_of_mem (m.shell t) hx)
  rwa [label,← j,Homeomorph.symm_apply_apply]

theorem quad_test (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : Regular R) (z : R 0 = Homeomorph.refl _) (g : SurfaceHistory v m R)
    (k : Defining Ψ o φ) (y : Plane) :
    let x := movedPoint Ψ o y
    let w := drift m.shell R x
    ⟪w,movedNormal Ψ o y⟫ = 0 ∧ quad φ x w = ⟪sweep R x w,movedNormal Ψ o y⟫ := by
  let x := movedPoint Ψ o y
  let P := fun t => label R m.shell t x
  have b : x ∈ frontier (core v.S v.w) := by
    rw [← Faces.last u,← u.last]
    exact mem_range_self y
  have l := a.launch.2.1
  have m₀ := a.motion.shell
  have j : P 0 = x := zero_label z l x
  have s : ContDiffAt ℝ 2 P 0 := label_smooth m₀ c l z x
  have d : deriv P 0 = drift m.shell R x := (label_rate c m₀ z l x).deriv
  have e : deriv (deriv P) 0 = -sweep R x (drift m.shell R x) := by
    change deriv (deriv (fun t => label R m.shell t x)) 0 = _
    rw [label_second m₀ c l z,show acceleration m.shell 0 x = 0 from outer_acceleration u a h hm y,
      zero_sub]
  have q : ∀ᶠ t in 𝓝[>] (0:ℝ), (φ ∘ P) t = 0 := by
    filter_upwards [stays_on_face u a r g b] with t ht
    obtain ⟨w,hw⟩ := ht
    exact (congrArg φ hw.symm).trans (k.zero w)
  obtain ⟨v,w⟩ := right_first_second (k.smooth.contDiffAt.comp 0 s)
    (by rw [Function.comp_apply,j]; exact k.zero y) q
  have f (v : Space) : fderiv ℝ φ x v = ⟪v,movedNormal Ψ o y⟫ := k.rate y v
  rw [((k.smooth.differentiable (by norm_num) (P 0)).hasFDerivAt.comp_hasDerivAt 0
    (s.differentiableAt (by norm_num)).hasDerivAt).deriv,j,d,f] at v
  rw [chain_two_at k.smooth.contDiffAt s,j,d,e,f,inner_neg_left,← sub_eq_add_neg] at w
  exact ⟨v,sub_eq_zero.mp w⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
