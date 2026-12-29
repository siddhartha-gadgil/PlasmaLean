/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchChart

/-! # Comparisons following the exact observed sheet with a prescribed launch -/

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

/-- An arbitrary smooth extension of the physical normal speed can be
used as the initial velocity of a comparison chart following the same
surface for all sufficiently small times. -/
theorem extension (a : MotionOn v W m I) (l : Launch m)
    (c : ContDiff ℝ 2 V) (h : Normal Ψ o m.shell V) :
    ∃ R, Extension (core v.S v.w) W m.shell V R :=
  (candidate u a.shell l.2.1 c h).elim fun _ i => i.extend

variable (a : Extension (core v.S v.w) W m.shell V R)
include a

theorem Extension.face : ∀ᶠ t in 𝓝 (0:ℝ),
    m.shell t '' frontier (core v.S v.w) = R t '' frontier (core v.S v.w) := by
  filter_upwards [a.covered] with t ht
  exact (face_eq u (by rwa [Faces.last u])).symm

theorem Extension.work (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) :
    ∀ᶠ t in 𝓝[I] 0, ∃ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R t) Y ∧
      effort (W \ core v.S v.w) R t Y =
        movedFlux Ψ o (fluxPull (R t) ((-pressure v.G m.shell (μ*q) γ t) •
          spatialVelocity R t)) := by
  obtain ⟨δ,p,l⟩ := Metric.eventually_nhds_iff.mp (a.face u)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) p)]
    with t ht k
  have i := hn.ordConnected.uIcc_subset z ht
  have j := (convex_ball (0:ℝ) δ).isPreconnected.ordConnected.uIcc_subset (mem_ball_self p) k
  have c : Follows v W m [[0,t]] R := by
    refine ⟨a.regular,a.charts,a.base,?_⟩
    intro s hs
    obtain ⟨_,_,e⟩ := MotionOn.face_images u w.motion (i hs)
    rw [Faces.last u] at e
    rw [← e]
    exact l (j hs)
  exact c.work u w i isPreconnected_uIcc left_mem_uIcc right_mem_uIcc

omit u in
theorem Extension.wall (t : ℝ) :
    EqOn (Material.velocity R t) 0 Wᶜ := by
  intro x hx
  have e : (fun s => R s x) = fun _ => x := funext fun s => (a.charts s).fixed hx
  rw [Material.velocity,e,deriv_const]
  rfl

omit u in
theorem Extension.oriented (t : ℝ) (D : Set Space) : Oriented R t D :=
  fun x _ => Gap.positive (a.charts t) x

omit u in
theorem Extension.motion : MotionOn v W (Drift.paths R) univ :=
  ⟨a.regular,a.regular,a.regular,fun _ _ => a.oriented _ _,fun _ _ => a.oriented _ _,
    fun _ _ => a.charts _,fun _ _ => rfl,fun _ _ => rfl⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
