/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdStraight

/-! # Third-order compatibility of the prescribed density -/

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


/-- Mixed derivative of a local time-dependent angular observable. -/
theorem mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D₀ : ℝ → Plane → E} (h : ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ y, ContDiffAt ℝ 2 (Function.uncurry D₀) (t,y)) (z e : Plane) :
    HasDerivAt (fun t => fderiv ℝ (D₀ t) z e)
      (fderiv ℝ (fun y => deriv (fun s => D₀ s y) 0) z e) 0 := by
  let L := fderiv ℝ (Function.uncurry D₀)
  have c := h.self_of_nhds z
  have l : ContDiffAt ℝ 1 L (0,z) := c.fderiv_right (by norm_num)
  have d := (l.differentiableAt one_ne_zero).hasFDerivAt
  have r : (fun y => deriv (fun s => D₀ s y) 0) = fun y => L (0,y) (1,0) := by
    funext y
    have a := ((h.self_of_nhds y).differentiableAt (by norm_num)).hasFDerivAt
    exact (a.comp_hasDerivAt (f:=fun s => (s,y)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ y))).deriv
  have b : fderiv ℝ (fun y => deriv (fun s => D₀ s y) 0) z e =
      fderiv ℝ L (0,z) (1,0) (0,e) := by
    rw [r]
    refine (congrArg (fun L : Plane →L[ℝ] E => L e)
      ((d.comp z (hasFDerivAt_prodMk_right (0:ℝ) z)).clm_apply
        (hasFDerivAt_const (1,(0:Plane)) z)).fderiv).trans ?_
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.inr_apply,
      zero_apply,map_zero,zero_add]
    exact c.isSymmSndFDerivAt (by simp) (0,e) (1,0)
  have w : (fun t => fderiv ℝ (D₀ t) z e) =ᶠ[𝓝 (0:ℝ)] fun t => L (t,z) (0,e) := by
    filter_upwards [h] with t a
    have g := ((a z).differentiableAt (by norm_num)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right t z)
    exact congrArg (fun f : Plane →L[ℝ] E => f e) g.fderiv
  have f : HasDerivAt (fun t => L (t,z)) (fderiv ℝ L (0,z) (1,0)) 0 :=
    d.comp_hasDerivAt (f:=fun t => (t,z)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z))
  rw [b]
  apply HasDerivAt.congr_of_eventuallyEq _ w
  simpa only [map_zero,add_zero] using f.clm_apply (hasDerivAt_const 0 (0,e))

include u

/-- A nonzero derivative along the reference magnetic field of the
first density rate rules out any positive-time continuation preserving
the ballistic labels, regardless of an interior correction. -/
theorem rate_test (k : Prepared u Ω γ R Q S P d) (p₀ : 0 < μ*q) (g : 0 < γ)
    (m : Solution v H W μ p q ρ σ γ (moving S) I) (n : I ∈ 𝓝[>] (0:ℝ)) (z : Plane) :
    fderiv ℝ (firstRate d) z (angle u z) = 0 := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, ContDiffAt ℝ 2 (Function.uncurry d) (t,y) :=
    k.density.2.mono fun _ q y => (q.1 y).of_le (by norm_num)
  exact right_rate (mixed h z (angle u z)) (hasDerivAt_const 0 0)
    ((solution_test u k p₀ g m n).mono fun _ a => a.2 z)

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
