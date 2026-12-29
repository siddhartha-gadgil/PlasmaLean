/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDiagonal

/-! # Sharp separation of scalar inequalities from launch compatibility -/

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


include u

theorem trace_agrees (a : EqOn V X (range (Forms.torusMap v.S v.w))) :
    trace Ψ o V = trace Ψ o X := by
  funext y
  rw [trace,trace,u.last,a (mem_range_self y)]

theorem scalar_jet (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 X)
    (h : EqOn (Material.velocity m.shell 0) X (range (Forms.torusMap v.S v.w)))
    (e : EqOn (fieldDiv (Material.velocity m.shell 0)) (fieldDiv X)
      (range (Forms.torusMap v.S v.w))) :
    Scalar u X γ := by
  have i := trace_agrees u h
  have g := scalar_of_lift u w hn z n c i.symm
  intro T t
  have j := g T (i.symm ▸ t)
  rw [i] at j
  rw [← j,surfaceRate,surfaceRate]
  apply integral_congr_ae
  filter_upwards with y
  have a := pressure_shift u (vel_reg w.motion.shell) (c.of_le (by norm_num)) h 0 (μ*q) γ y
  dsimp only at a
  rw [a,show fieldDiv (Material.velocity m.shell 0) (movedPoint Ψ o y) =
    fieldDiv X (movedPoint Ψ o y) from e (by rw [u.last]; exact mem_range_self y),
    sub_self,mul_zero,sub_zero]

variable (pm : 0 < μ) (pq : q ≤ p) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (c : ContDiff ℝ 2 Y) (n : 0 < budget Ψ o Y)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
include pm pq pr ps pg k c n a h

/-- For every nonzero normal velocity, the transverse derivative can
be chosen to hit the exact scalar vacuum condition. An arbitrary excess
is also possible and gives strict slack in *all* lift inequalities,
yet precludes every genuine continuation with this first jet. -/
theorem tune (r : ℝ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      (∀ T, WallResponse v H W (trace Ψ o Y) T →
        surfaceRate Ψ o v.G X (trace Ψ o Y) (μ*q) γ =
          vacuumCost Ψ o v H W (trace Ψ o Y) T + r) ∧
      (∀ V, ContDiff ℝ 2 V → trace Ψ o V = trace Ψ o Y →
        budget Ψ o V + r ≤ response Ψ o v X V μ p q γ) ∧
      (Scalar u X γ ↔ r = 0) ∧
      ∀ m I, Solution v H W μ p q ρ σ γ m I → IsPreconnected I → 0 ∈ I → I.Nontrivial →
        EqOn (Material.velocity m.shell 0) X (range (Forms.torusMap v.S v.w)) →
        EqOn (fieldDiv (Material.velocity m.shell 0)) (fieldDiv X)
          (range (Forms.torusMap v.S v.w)) → r = 0 := by
  have y : ContDiff ℝ 1 Y := c.of_le (by norm_num)
  have d := (u.stable _ _ _ _ (plasma_test y i o Ψ)).1
  obtain ⟨T,t⟩ := d.exists
  let B := vacuumCost Ψ o v H W (trace Ψ o Y) T - surfaceRate Ψ o v.G Y (trace Ψ o Y) (μ*q) γ
  obtain ⟨X,l,s⟩ := prescribe u pr ps pg k c n a h (B+r)
  have x : ContDiff ℝ 1 X := l.smooth.of_le (by norm_num)
  have g := trace_agrees u l.agrees
  have f : surfaceRate Ψ o v.G X (trace Ψ o Y) (μ*q) γ =
      vacuumCost Ψ o v H W (trace Ψ o Y) T + r := by
    obtain ⟨V,e,j,_,i⟩ := wall_lift u c
    have q₀ := s V (e.of_le (by norm_num)) i
    rw [response_form u x e j,response_form u y e j,i] at q₀
    dsimp only [B] at q₀
    linarith only [q₀]
  have m : Scalar u X γ ↔ r = 0 := by
    unfold Scalar
    rw [g]
    constructor
    · intro j
      linarith only [j T t,f]
    intro i S q
    rw [d.unique q t,f,i,add_zero]
  refine ⟨X,l,?_,?_,m,fun _ _ w hn z ni b e =>
    m.mp (scalar_jet u w hn z ni l.smooth b e)⟩
  · intro S j
    rw [d.unique j t,f]
  intro V e i
  have j : WallResponse v H W (trace Ψ o V) T := i.symm ▸ t
  have b := response_floor u pm pq x e j γ
  rw [i,f] at b
  linarith only [b]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
