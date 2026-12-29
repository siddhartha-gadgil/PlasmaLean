/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkInterval

/-! # Realization and exact reduction with one shared nonlinear boundary density -/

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


variable {τ : ℝ}

include u

theorem BoundaryCondition.realize (f : BoundaryCondition u R γ τ d) (p : 0 < τ)
    (a : SmoothClock W R) (b : SlipData o T) (e : IsOpen Ω)
    (m : frontier (core v.S v.w) ⊆ Ω) :
    ∃ Q, CollarMotion (shellCollar u Ω) W Q ∧
      ∃ S ∈ Ioc (0:ℝ) τ, ∀ t ∈ Icc (-S) S,
        Matching u Ω R Q γ d T t ∧ materialDensity Ψ o Q t = d t := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧
      Response u R γ t (d t) := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr p) p] with t ht
    exact ⟨f.smooth _ ht,(f.determines _ ht _).mpr rfl⟩
  have i := smooth_change u a b f.initial h
  obtain ⟨Q,r,w⟩ := prescribed_path u a i.1 i.2 e m
  have j := motion_track u a r (w.mono fun _ k y => (k y).1)
  have n : ∀ᶠ t in 𝓝 (0:ℝ), Matching u Ω R Q γ d T t := by
    filter_upwards [h,w,j] with t ht wt jt
    exact ⟨a,r,jt,ht.2,fun y => (wt y).1,fun y => (wt y).2⟩
  obtain ⟨δ,l,q⟩ := Metric.eventually_nhds_iff.mp n
  refine ⟨Q,r,min (δ/2) τ,⟨lt_min (half_pos l) p,min_le_right _ _⟩,fun t ht => ?_⟩
  have v := q (show dist t 0 < δ by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self l)))
  refine ⟨v,?_⟩
  funext y
  rw [materialDensity,v.jac u,inv_inv]

/-- An arbitrary smooth outer interface, arbitrary prescribed transverse
slip and any chosen collar. The residual is precisely the *open* shell
momentum equation with compactly supported interior tests. -/
theorem collar_reduction (a : SmoothClock W R) (p₀ : 0 < μ*q) (pg : 1 < γ)
    (b : SlipData o T) (e : IsOpen Ω) (m : frontier (core v.S v.w) ⊆ Ω) :
    ∃ S > (0:ℝ), ∃ Q d, CollarMotion (shellCollar u Ω) W Q ∧
      (∀ t ∈ Icc (-S) S, Matching u Ω R Q γ d T t) ∧
      (∀ t ∈ Icc (-S) S, ∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧
      ∀ (ρ σ : ℝ), 0 < ρ → 0 < σ → ∀ I : Set ℝ, I ⊆ Icc (-S) S →
        (Solution v H W μ p q ρ σ γ (moving Q) I ↔
        ∀ t ∈ I, PiolaBalance (OpenShell v) v.G Q μ q σ γ t) := by
  obtain ⟨τ,p,d,f⟩ := boundary_condition u a p₀ (zero_lt_one.trans pg)
  obtain ⟨Q,r,S,h,k⟩ := f.realize u p a b e m
  refine ⟨S,h.1,Q,d,r,fun t ht => (k t ht).1,
    fun t ht => f.smooth t ⟨(neg_le_neg h.2).trans ht.1,ht.2.trans h.2⟩,?_⟩
  exact fun _ _ pr ps _ sub => reduce_solution u (fun _ ht => (k _ (sub ht)).1) r pr ps pg

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
