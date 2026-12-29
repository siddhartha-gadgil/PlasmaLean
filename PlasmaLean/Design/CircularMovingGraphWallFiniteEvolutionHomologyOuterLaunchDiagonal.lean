/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPlasmaDiagonal

/-! # An exact compatibility equation on the prescribed normal trace -/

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


/-- Equality between the Eulerian pressure response and the cost of
the exterior field at fixed periods. Both terms are independent of the
extension of the prescribed normal speed. -/
def Scalar (_u : WallData v H μ p q b i o U J D W Ψ C) (X : Space → Space) (γ : ℝ) :=
  ∀ T, WallResponse v H W (trace Ψ o X) T →
    surfaceRate Ψ o v.G X (trace Ψ o X) (μ*q) γ =
      vacuumCost Ψ o v H W (trace Ψ o X) T

include u

theorem wall_lift (c : ContDiff ℝ 2 Y) :
    ∃ V, ContDiff ℝ 2 V ∧ HasCompactSupport V ∧ tsupport V ⊆ W ∧
      trace Ψ o V = trace Ψ o Y := by
  obtain ⟨φ,k,r,s,a⟩ := Drift.cutoff_exists v.dom.co u.wall.op u.gap
  refine ⟨φ • Y,(k.of_le (by norm_num)).smul c,r.smul_right,
    (tsupport_smul_subset_left φ Y).trans s,?_⟩
  funext y
  have e := frontier_subset_closure ((Faces.last u).subset (mem_range_self y))
  rw [trace,trace,u.last,Pi.smul_apply',(a _ e).self_of_nhds,one_smul]

theorem Balanced.scalar (a : Balanced u X V γ)
    (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 2 V) (s : tsupport V ⊆ W)
    (h : trace Ψ o V = trace Ψ o X) : Scalar u X γ := by
  obtain ⟨d,l⟩ := a
  intro T t
  rw [← h] at t ⊢
  have k : EqOn V 0 Wᶜ := fun _ hx => image_eq_zero_of_notMem_tsupport (fun j => hx (s j))
  have r := l V c k
  have z := (u.stable _ _ _ _ (plasma_test d i o Ψ)).1.unique
    (projected_response u d s) t
  rw [← z,← vacuum_diagonal u c s d,r,← traction_static u d (μ*q) γ]
  exact (traction_response u b d c.continuous (μ*q) γ).symm

/-- Necessary for every genuine solution. The only extra assumption is
that the normal trace of its launch admits a C² lift. -/
theorem scalar_of_lift (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 Y) (h : trace Ψ o Y = trace Ψ o (Material.velocity m.shell 0)) :
    Scalar u (Material.velocity m.shell 0) γ := by
  obtain ⟨_,d,k,s,t⟩ := wall_lift u c
  have a := balanced_lift u w hn z n d k s (t.trans h)
  exact a.scalar u (vel_reg w.motion.shell) d s (t.trans h)

theorem scalar (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 X) (h : Material.velocity m.shell 0 = X) :
    Scalar u X γ := by
  subst X
  exact scalar_of_lift u w hn z n c rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
