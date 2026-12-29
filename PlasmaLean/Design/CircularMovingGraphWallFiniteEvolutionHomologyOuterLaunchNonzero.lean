/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSimilarity

/-! # Nontrivial similarity speeds and their exact all-mode first jet -/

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


include u

/-- Every nonzero translation or dilation survives the complete first
derivative test if its transverse strain is allowed to vary. The strain
correction is necessarily nonzero, and is shared by every interval
solution with those boundary velocities, if such a solution exists. -/
theorem affine_jet (pm : 0 < μ) (pq : q ≤ p) (p₀ : 0 < q)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
    {d : ℝ × Space} (j : d ≠ 0) :
    let V := Outer.Affine.change d
    ∃ f : Plane → ℝ, FaceRegular o 5 f ∧ f ≠ 0 ∧
      0 < pairingOn (strainWeight u γ) f (trace Ψ o V) ∧
      (∀ m I, Solution v H W μ p q ρ σ γ m I → IsPreconnected I → 0 ∈ I → I.Nontrivial →
        EqOn (Material.velocity m.shell 0) V (range (Forms.torusMap v.S v.w)) →
          divergenceShift Ψ o (Material.velocity m.shell 0) V = f) ∧
      ∃ X, SameTrace v H Ω W μ p q ρ σ γ X V ∧
        divergenceShift Ψ o X V = f ∧ 0 < budget Ψ o X ∧
        Polarized u X γ ∧ Balanced u X X γ := by
  let V := Outer.Affine.change d
  have e : Similar (d.1 • ContinuousLinearMap.id ℝ Space) d.1 := by
    intro z
    change ⟪d.1 • z,z⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  obtain ⟨f,g,r,k,b,X,y,z,w,l⟩ := Similar.jet u e d.2 pm pq p₀ pr ps pg a h
  have n : 0 < budget Ψ o V := definite v.dom.outer u.reg u.last j
  have i : 0 < pairingOn (strainWeight u γ) f (trace Ψ o V) := by
    have t := zero_lt_one.trans pg
    exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg n (by positivity)) k
  refine ⟨f,g,?_,i,?_,X,y,z,?_,w,l⟩
  · intro m
    simp [m,pairingOn] at i
  · intro m I s hn q0 nt u0
    exact (b _ (vel_reg s.motion.shell) u0).mp
      (polarized_of_lift u s hn q0 nt (Outer.Affine.smooth d) (trace_agrees u u0).symm)
  rw [budget,trace_agrees u y.agrees]
  exact n

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
