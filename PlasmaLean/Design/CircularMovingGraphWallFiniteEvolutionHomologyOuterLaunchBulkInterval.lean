/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkForced

/-! # Finite-interval elimination of the vacuum and both pressure interfaces -/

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


/-- Every motion Q with the given material interface history R sees
one common nonlinear scalar boundary condition, independent of how Q
is continued in the shell. -/
structure BoundaryCondition (u : WallData v H μ p q b i o U J D W Ψ C)
    (R : ℝ → Space ≃ₜ Space) (γ τ : ℝ) (d : ℝ → Plane → ℝ) : Prop where
  initial : d 0 = 1
  smooth : ∀ t ∈ Icc (-τ) τ, ∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)
  determines : ∀ t ∈ Icc (-τ) τ, ∀ e, Response u R γ t e ↔ e = d t

include u

theorem interval_track (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y))
    (ht : t ∈ I) : Track (core v.S v.w) W (Q t) (R t) := by
  apply Outer.history (B:=displacement R) v.dom.oo b.regular a.regular
    (a.initial.trans b.initial.symm) b.chart
  intro s hs
  have k : s*t ∈ I := hn.convex.smul_mem_of_zero_mem z ht hs
  refine ⟨a.admissible _,?_⟩
  rw [← Faces.last u,← u.last]
  apply Set.image_congr
  rintro _ ⟨y,rfl⟩
  exact (h _ k y).symm

variable {τ : ℝ}

theorem BoundaryCondition.criterion (f : BoundaryCondition u R γ τ d)
    (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (hn : IsPreconnected I) (z : 0 ∈ I) (k : I ⊆ Icc (-τ) τ)
    (h : ∀ t ∈ I, ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y)) :
    Solution v H W μ p q ρ σ γ (moving Q) I ↔ ∀ t ∈ I,
      materialDensity Ψ o Q t = d t ∧ PiolaBalance (OpenShell v) v.G Q μ q σ γ t := by
  have e (t) (ht : t ∈ I) := (equations_iff u a b (h _ ht)
    (interval_track u a b hn z h ht) ρ σ γ).trans
      (and_congr (f.determines _ (k ht) _) Iff.rfl)
  constructor
  · exact fun w t ht => (e t ht).mp (w.equations t ht)
  exact fun j => ⟨motion_on u b I,⟨rfl,b.initial,b.initial⟩,pr,ps,pg,
    fun t ht => (e t ht).mpr (j t ht)⟩

theorem boundary_condition (a : SmoothClock W R) (p₀ : 0 < μ*q) (g : 0 < γ) :
    ∃ τ > (0:ℝ), ∃ d, BoundaryCondition u R γ τ d := by
  obtain ⟨d,h,b⟩ := finite_response u a p₀ g
  obtain ⟨δ,p,s⟩ := Metric.eventually_nhds_iff.mp b
  have i (t) (ht : t ∈ Icc (-(δ/2)) (δ/2)) : dist t 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt (half_lt_self p)
  exact ⟨δ/2,half_pos p,d,h,fun t ht => (s (i t ht)).1,fun t ht => (s (i t ht)).2⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
