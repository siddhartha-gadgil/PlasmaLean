/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinShell

/-! # Exact interior equations on any one finite test space -/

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

namespace Galerkin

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


/-- The interval and compact support may depend on the chosen test space. -/
structure Projection (u : WallData v H μ p q b i o U J D W Ψ C) (σ γ τ δ₀ : ℝ)
    (R Q S T : ℝ → Space ≃ₜ Space) (P d : ℝ → Plane → ℝ) (L₀ : Set (Space → Space)) : Prop
    extends OuterTrial u univ γ δ₀ R Q T P d where
  shorter : δ₀ ≤ τ
  launch : Modified (OpenShell v) S T
  support : ∃ K, IsCompact K ∧ K ⊆ OpenShell v ∧
    ∀ t ∈ Icc (-δ₀) δ₀, EqOn (T t) (S t) Kᶜ
  balance : ∀ t ∈ Icc (-δ₀) δ₀, ∀ X ∈ Submodule.span ℝ L₀,
    Observed (OpenShell v) v.G T μ q σ γ t X

include u

theorem project (h : OuterTrial u Ω γ τ R Q S P d) (m : μ*σ ≠ 0) (g : 0 < γ)
    (f : L₀.Finite) (tests : ∀ X ∈ L₀, Test (OpenShell v) X) :
    ∃ δ₀ T, Projection u σ γ τ δ₀ R Q S T P d L₀ := by
  obtain ⟨T,k,n,w⟩ := prepare_finite u h.toPrepared m f tests
  obtain ⟨K,p,l,j⟩ := n.support
  have i := k.changes u
  rw [eventually_nhdsWithin_iff] at i
  obtain ⟨δ,r,a⟩ := Metric.eventually_nhds_iff.mp
    (k.matching.and ((k.pressure u g).and (i.and (j.and w))))
  let e := min τ (δ/2)
  have h₁ : 0 < e := lt_min h.positive (half_pos r)
  have h₂ (t : ℝ) (b : t ∈ Icc (-e) e) : dist t 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr b).trans_lt ((min_le_right τ _).trans_lt (half_lt_self r))
  exact ⟨e,T,⟨k,h₁,fun t ht => (a (h₂ t ht)).1,fun t ht => (a (h₂ t ht)).2.1,
    fun t ht => (a (h₂ t ht)).2.2.1⟩,min_le_left τ _,n,
    ⟨K,p,l,fun t ht => (a (h₂ t ht)).2.2.2.1⟩,fun t ht => (a (h₂ t ht)).2.2.2.2⟩

variable (h : Projection u σ γ τ δ₀ R Q S T P d L₀)
include h

theorem Projection.spatial (ht : t ∈ Icc (-δ₀) δ₀) (hx : x ∉ OpenShell v) :
    ⇑(T t) =ᶠ[𝓝 x] ⇑(S t) := by
  obtain ⟨K,k,l,j⟩ := h.support
  exact (j t ht).eventuallyEq_of_mem (k.isClosed.isOpen_compl.mem_nhds
    (show x ∉ K from fun v => hx (l v)))

theorem Projection.time (ht : t ∈ Ioo (-δ₀) δ₀) (hx : x ∉ OpenShell v) :
    (fun s => T s x) =ᶠ[𝓝 t] fun s => S s x := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact (h.spatial u hs hx).self_of_nhds

theorem Projection.sheet (ht : t ∈ Icc (-δ₀) δ₀) (z : Plane) :
    T t (movedPoint Ψ o z) = S t (movedPoint Ψ o z) ∧
    fderiv ℝ (T t) (movedPoint Ψ o z) = fderiv ℝ (S t) (movedPoint Ψ o z) := by
  have a := h.spatial u ht (outside u z)
  exact ⟨a.self_of_nhds,a.fderiv_eq⟩

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
