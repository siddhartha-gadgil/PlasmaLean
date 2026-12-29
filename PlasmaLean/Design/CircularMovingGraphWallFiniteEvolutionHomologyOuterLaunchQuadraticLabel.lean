/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticLift

/-! # Second time derivative in an arbitrarily slipping vacuum clock -/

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
variable {L₀ : ℝ × Space → ℝ}


/-- First derivative of the prescribed pressure along a label with
relative velocity w at the reference point x. -/
def rate (L : ℝ × Space → ℝ) (x w : Space) :=
  fderiv ℝ L (0,x) (1,w)

/-- The corresponding second derivative when the material acceleration
vanishes. The second term includes the acceleration of the clock. -/
def bend (R : ℝ → Space ≃ₜ Space) (L : ℝ × Space → ℝ) (x w : Space) :=
  quad L (0,x) (1,w) + fderiv ℝ L (0,x) (0,-sweep R x w)

theorem along_jet (r : Regular R) (q : Regular Q)
    (j : R 0 = Homeomorph.refl _) (k : Q 0 = Homeomorph.refl _)
    (a : acceleration Q 0 x = 0) :
    Two (along R Q x) (0,x) (1,drift Q R x) (0,-sweep R x (drift Q R x)) := by
  let y := fun t => label R Q t x
  have c : ContDiffAt ℝ 2 y 0 := label_smooth q r k j x
  have e : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (along R Q x) (1,deriv y t) t := by
    filter_upwards [c.eventually (by norm_num)] with t b
    exact (hasDerivAt_id' t).prodMk (b.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨Prod.ext rfl (zero_label j k x),e.mono (fun _ g => g.differentiableAt),
    e.self_of_nhds.deriv.trans (Prod.ext rfl (label_rate r q j k x).deriv),?_⟩
  have u : HasDerivAt (fun t => ((1:ℝ),deriv y t)) (0,deriv (deriv y) 0) 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk
      ((c.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have g : deriv (deriv y) 0 = -sweep R x (drift Q R x) := by
    rw [show y = (fun t => label R Q t x) from rfl,label_second q r k j x,a,zero_sub]
  rw [g] at u
  exact u.congr_of_eventuallyEq (e.mono fun _ h => h.deriv)

theorem apply_jet {x : Space} (c : ContDiffAt ℝ 2 L₀ (0,x))
    (r : Regular R) (q : Regular Q) (j : R 0 = Homeomorph.refl _) (k : Q 0 = Homeomorph.refl _)
    (a : acceleration Q 0 x = 0) :
    Two (L₀ ∘ along R Q x) (L₀ (0,x)) (rate L₀ x (drift Q R x)) (bend R L₀ x (drift Q R x)) := by
  have i := along_jet r q j k a
  have l : ContDiffAt ℝ 2 L₀ (along R Q x 0) := by rw [i.value]; exact c
  have d : ContDiffAt ℝ 2 (along R Q x) 0 :=
    contDiffAt_id.prodMk (label_smooth q r k j x)
  refine ⟨by rw [Function.comp_apply,i.value],?_,?_,?_⟩
  · exact ((l.comp _ d).eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  · rw [((l.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 i.first).deriv,i.value]
    rfl
  have v := chain_two l (i.near.mono fun _ h => h.hasDerivAt) i.twice
  rw [i.value,i.slope] at v
  exact v

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
