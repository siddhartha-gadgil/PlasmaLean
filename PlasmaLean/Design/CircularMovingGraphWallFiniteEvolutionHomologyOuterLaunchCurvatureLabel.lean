/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCurvatureChain

/-! # The acceleration of the relative surface label -/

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


def sweep (R : ℝ → Space ≃ₜ Space) (x w : Space) :=
  quad (fun p : ℝ × Space => R p.1 p.2) (0,x) (1,w)

def drift (Q R : ℝ → Space ≃ₜ Space) (x : Space) :=
  Material.velocity Q 0 x - Material.velocity R 0 x

theorem label_smooth (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (x : Space) :
    ContDiffAt ℝ 2 (fun t => label R Q t x) 0 := by
  have b := first_inverse c z x
  rw [show ((0:ℝ),x) = ((0:ℝ),Q 0 x) by simp [l] ] at b
  exact b.comp (0:ℝ) (contDiff_id.prodMk (a.comp
    (contDiff_id.prodMk contDiff_const))).contDiffAt

theorem label_second (a : Regular Q) (c : Regular R) (l : Q 0 = Homeomorph.refl _)
    (z : R 0 = Homeomorph.refl _) (x : Space) :
    deriv (deriv (fun t => label R Q t x)) 0 =
      acceleration Q 0 x - sweep R x (drift Q R x) := by
  let y := fun t => label R Q t x
  let g := fun p : ℝ × Space => R p.1 p.2
  have m : ContDiffAt ℝ 2 y 0 := label_smooth a c l z x
  have d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => (s,y s)) (1,deriv y t) t := by
    filter_upwards [m.eventually (by norm_num)] with t ht
    exact (hasDerivAt_id' t).prodMk (ht.differentiableAt (by norm_num)).hasDerivAt
  have e : HasDerivAt (fun t => ((1:ℝ),deriv y t)) (0,deriv (deriv y) 0) 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk
      ((m.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have k := (chain_two (f:=g) c.contDiffAt d e).deriv
  have t : g ∘ (fun s => (s,y s)) = fun s => Q s x := by
    funext s
    exact (R s).apply_symm_apply _
  have i : y 0 = x := zero_label z l x
  have r : deriv y 0 = drift Q R x := (label_rate c a z l x).deriv
  have u := Relative.vertical c 0 x (deriv (deriv y) 0)
  rw [first_F z,ContinuousLinearMap.id_apply] at u
  change fderiv ℝ g (0,x) (0,deriv (deriv y) 0) = _ at u
  rw [t,i,r,u] at k
  exact eq_sub_of_add_eq' k.symm

/-- A global defining scalar with unit inward gradient on the
interface. It need only vanish there, and need not be signed distance
elsewhere. -/
structure Defining (Ψ : Space ≃ₜ Space) (o : CurvedFace) (φ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  zero : ∀ z, φ (movedPoint Ψ o z) = 0
  rate : ∀ z w, fderiv ℝ φ (movedPoint Ψ o z) w = ⟪w,movedNormal Ψ o z⟫

include u in
theorem defining : ∃ φ, Defining Ψ o φ := by
  let B : Space := EuclideanSpace.single (0:Fin 3) 1
  let p := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0
  have j : p B = 1 := by simp [p,B]
  obtain ⟨P,c,_,h,d⟩ := normal_slope u (fun _ => B) contDiff_const (fun _ _ _ => rfl)
  rw [← u.last] at h
  refine ⟨p ∘ P,p.contDiff.comp c,?_,?_⟩
  · intro z
    rw [Function.comp_apply,h (mem_range_self z),Pi.zero_apply,map_zero]
  intro z w
  rw [fderiv_comp _ p.differentiableAt (c.differentiable (by norm_num) _),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,d,map_smul,j,smul_eq_mul,mul_one]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
