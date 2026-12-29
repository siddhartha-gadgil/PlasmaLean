/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchForm

/-! # The full polarized equation in normal labels -/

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


/-- Equality against all normal test speeds, expressed solely in terms of
the reference equilibrium, its fixed wall response, and the launch jet. -/
def Polarized (u : WallData v H μ p q b i o U J D W Ψ C) (X : Space → Space) (γ : ℝ) :=
  ∀ Z, ContDiff ℝ 2 Z → form u (trace Ψ o X) (trace Ψ o Z) =
    surfaceRate Ψ o v.G X (trace Ψ o Z) (μ*q) γ

include u

/-- The polarized equation characterizes the entire first derivative of
the exterior weak balance on any smooth lift, without a restriction to
compactly supported tests away from the wall. -/
theorem polarized_iff (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 2 V)
    (s : EqOn V 0 Wᶜ) (h : trace Ψ o V = trace Ψ o X) :
    Polarized u X γ ↔ Balanced u X V γ := by
  rw [balanced_iff u b (c.of_le (by norm_num))]
  constructor
  · intro l Z e r
    rw [form_eq u c e s r,h]
    exact l Z e
  intro l Z e
  obtain ⟨Y,d,_,r,j⟩ := wall_lift u e
  have g := l Y d (wall_zero r)
  rwa [form_eq u c d s (wall_zero r),h,j] at g

theorem polarized_of_lift (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 Y) (h : trace Ψ o Y = trace Ψ o (Material.velocity m.shell 0)) :
    Polarized u (Material.velocity m.shell 0) γ := by
  obtain ⟨_,d,k,s,t⟩ := wall_lift u c
  exact (polarized_iff u (vel_reg w.motion.shell) d (wall_zero s) (t.trans h)).mpr
    (balanced_lift u w hn z n d k s (t.trans h))

theorem polarized_jet (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 X)
    (h : EqOn (Material.velocity m.shell 0) X (range (Forms.torusMap v.S v.w)))
    (e : EqOn (fieldDiv (Material.velocity m.shell 0)) (fieldDiv X)
      (range (Forms.torusMap v.S v.w))) :
    Polarized u X γ := by
  have i := trace_agrees u h
  intro Z b
  have j := polarized_of_lift u w hn z n c i.symm Z b
  rw [i] at j
  rw [j,surfaceRate,surfaceRate]
  apply integral_congr_ae
  filter_upwards with y
  have a := pressure_shift u (vel_reg w.motion.shell) (c.of_le (by norm_num)) h 0 (μ*q) γ y
  dsimp only at a
  rw [a,show fieldDiv (Material.velocity m.shell 0) (movedPoint Ψ o y) =
    fieldDiv X (movedPoint Ψ o y) from e (by rw [u.last]; exact mem_range_self y),
    sub_self,mul_zero,sub_zero]

theorem Polarized.scalar (a : Polarized u X γ) (b : ContDiff ℝ 1 X)
    (c : ContDiff ℝ 2 Y) (h : trace Ψ o Y = trace Ψ o X) : Scalar u X γ := by
  obtain ⟨_,d,_,s,t⟩ := wall_lift u c
  exact Balanced.scalar u ((polarized_iff u b d (wall_zero s) (t.trans h)).mp a)
    b d s (t.trans h)

theorem form_swap (f g : Plane → ℝ) :
    form u f g = form u g f := by
  rw [form,form,add_comm f]
  ring

theorem form_diagonal (c : ContDiff ℝ 2 V) :
    form u (trace Ψ o V) (trace Ψ o V) = exteriorCost u (trace Ψ o V) := by
  obtain ⟨_,d,_,s,t⟩ := wall_lift u c
  rw [← t,← form_compact u d d s s,reduced_diagonal u d s]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
