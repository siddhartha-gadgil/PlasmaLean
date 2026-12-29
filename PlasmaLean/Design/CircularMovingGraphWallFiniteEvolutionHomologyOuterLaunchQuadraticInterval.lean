/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticPrepared

/-! # Reduction of genuine outer motion to the open shell on a common interval -/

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
variable {B : ℝ → Plane → Space} {S : ℝ → Space ≃ₜ Space} {Y₀ : ℝ → Space → Space}


variable {τ : ℝ}

/-- The prepared paths realize both pressure laws, the kinematics,
a nonzero normal speed, the initial equations in the entire plasma
and the prescribed vacuum problem for small positive and negative times.
The remaining equation is imposed strictly inside the shell. -/
structure OuterTrial (u : WallData v H μ p q b i o U J D W Ψ C) (Ω : Set Space)
    (γ τ : ℝ) (R Q S : ℝ → Space ≃ₜ Space) (P d : ℝ → Plane → ℝ) : Prop
    extends Prepared u Ω γ R Q S P d where
  positive : 0 < τ
  match_on : ∀ t ∈ Icc (-τ) τ, Matching u Ω R S γ d (relativeColumn Ψ o R S) t
  load_on : ∀ t ∈ Icc (-τ) τ, ∀ z, surfaceLoad u S γ z t = P t z
  exit_on : ∀ t ∈ Icc (-τ) τ, t ≠ 0 →
    S t (movedPoint Ψ o 0) ∉ frontier (core v.S v.w) ∧
      S t '' frontier (core v.S v.w) ≠ frontier (core v.S v.w) ∧
      S t '' core v.S v.w ≠ core v.S v.w

include u

theorem outer_trial (m : 0 < μ*q) (g : 0 < γ)
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ τ R Q S P d, OuterTrial u Ω γ τ R Q S P d := by
  obtain ⟨R,Q,S,P,d,h⟩ := prepare u m g a b
  have i := h.changes u
  rw [eventually_nhdsWithin_iff] at i
  obtain ⟨δ,p,k⟩ := Metric.eventually_nhds_iff.mp
    (h.matching.and ((h.pressure u g).and i))
  have l (t : ℝ) (e : t ∈ Icc (-(δ/2)) (δ/2)) : dist t 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr e).trans_lt (half_lt_self p)
  exact ⟨δ/2,R,Q,S,P,d,h,half_pos p,fun t ht => (k (l t ht)).1,
    fun t ht => (k (l t ht)).2.1,fun t ht => (k (l t ht)).2.2⟩

variable (h : OuterTrial u Ω γ τ R Q S P d)
include h

theorem OuterTrial.motion : MotionOn v W (moving S) (Icc (-τ) τ) :=
  motion_on u h.collar _

theorem OuterTrial.equations (ρ σ : ℝ) (j : t ∈ Icc (-τ) τ) :
    Equations v H W μ p q ρ σ γ (moving S) t ↔
      PiolaBalance (OpenShell v) v.G S μ q σ γ t :=
  (h.match_on t j).equations u ρ σ

theorem OuterTrial.solution (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) (j : I ⊆ Icc (-τ) τ) :
    Solution v H W μ p q ρ σ γ (moving S) I ↔
      ∀ t ∈ I, PiolaBalance (OpenShell v) v.G S μ q σ γ t :=
  reduce_solution u (fun _ a => h.match_on _ (j a)) h.collar pr ps pg

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
