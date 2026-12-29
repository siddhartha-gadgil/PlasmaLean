/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticMatch

/-! # A test on the prescribed vacuum pressure alone -/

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


theorem sweep_zero (r : Regular R) (x : Space) :
    sweep R x 0 = acceleration R 0 x := by
  let f := fun p : ℝ × Space => R p.1 p.2
  let y := fun s : ℝ => (s,x)
  have c : ContDiffAt ℝ 2 f (y 0) := ContDiff.contDiffAt r
  have d : ContDiffAt ℝ 2 y 0 := contDiffAt_id.prodMk contDiffAt_const
  have h := chain_two_at c d
  have e : deriv y = fun _ => ((1:ℝ),(0:Space)) :=
    funext fun _ => ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x)).deriv
  rw [e,deriv_const',map_zero,add_zero] at h
  exact h.symm

include u

theorem fixed_label_jet (h : VacuumLaw u R P) (b : Lift Ψ o P L₀) (r : SmoothClock W R)
    (z : Plane) (d : acceleration R 0 (movedPoint Ψ o z) = 0) :
    let x := movedPoint Ψ o z
    Two (fun t => P t z) (P 0 z) (rate L₀ x 0) (bend R L₀ x 0) := by
  let x := movedPoint Ψ o z
  have i := apply_jet (b.smooth z) r.regular r.regular r.initial r.initial d
  rw [drift,sub_self,b.reads.self_of_nhds z] at i
  apply i.transfer (h.path u z)
  filter_upwards [b.reads.filter_mono nhdsWithin_le_nhds] with t j
  rw [Function.comp_apply,along,label,Homeomorph.symm_apply_apply,j]

/-- The test involves just the fixed equilibrium, the adiabatic exponent
and vacuum pressure as a function of a prescribed image clock. -/
def BallisticTest (_u : WallData v H μ p q b i o U J D W Ψ C)
    (P : ℝ → Plane → ℝ) (k γ : ℝ) :=
  ∀ z, let B := v.G (movedPoint Ψ o z)
       let f := fun t => P t z
       deriv (deriv f) 0 = affineBend (μ*q) γ B k (strain (μ*q) γ B k (deriv f 0))

theorem ballistic_test (h : VacuumLaw u R P) (r : SmoothClock W R)
    (w : Solution v H W μ p q ρ σ γ m I) (hm : 0 < μ*q)
    (c : Cubic m.shell) (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ))
    (i : SurfaceHistory v m R) (e : EqOn (Material.velocity m.shell 0)
      (Outer.Affine.change a) (range (Forms.torusMap v.S v.w)))
    (f : EqOn (Material.velocity R 0) (Outer.Affine.change a)
      (range (Forms.torusMap v.S v.w)))
    (g : EqOn (acceleration R 0) 0 (range (Forms.torusMap v.S v.w))) :
    BallisticTest u P a.1 γ := by
  obtain ⟨L,b⟩ := h.lift u
  have k := compatible u h b r w hm c j n i e
  rw [← u.last] at f g
  intro z
  have r₀ := fixed_label_jet u h b r z (g (mem_range_self z))
  have l := k z
  dsimp only at l ⊢
  rw [f (mem_range_self z),sub_self] at l
  rw [r₀.slope,r₀.twice.deriv]
  exact l

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
