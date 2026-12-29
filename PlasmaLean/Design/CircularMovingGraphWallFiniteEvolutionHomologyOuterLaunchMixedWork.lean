/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixture

/-! # One vacuum for both charts and every independent test -/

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


open scoped ShapeCoefficient
variable {Q : ℝ → Space ≃ₜ Space} {e : Plane}

theorem chart_vacuum {Ω : Set Space} {B : Space → Space} {P : Space ≃ₜ Space}
    (b : Side Ω B) (k : Chart W V P) : ∃ Y, Gap.Static Ω B P Y := by
  obtain ⟨y,j,h,_⟩ := least_vacuum b k
  exact ⟨y,j,fun _ n => Gap.NullFlux.orthogonal n h⟩

theorem SmoothClock.compose_test (a : SmoothClock W Q)
    (z : ContDiff ℝ 2 Z) (d : EqOn Z 0 Wᶜ) (s : ℝ) :
    ContDiff ℝ 2 (Z ∘ (Q s).symm) ∧ EqOn (Z ∘ (Q s).symm) 0 Wᶜ := by
  obtain ⟨_,c⟩ := a.chart s
  refine ⟨z.comp c.backward,fun x hx => ?_⟩
  rw [Function.comp_apply,show (Q s).symm x = x from (Q s).symm_apply_eq.mpr (c.fixed hx).symm]
  exact d hx

include u

/-- Time changes the physical domain. The second parameter relabels
the boundary without changing the vacuum or its fixed periods. -/
theorem mixed_work (a : SmoothClock W R) (l : Angular Ψ o (core v.S v.w) W e Q) :
    ∃ F : Plane → ShapeCoefficient →L[ℝ] ℝ, ContDiffAt ℝ 13 F 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z : Space → Space, ContDiff ℝ 2 Z →
        ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) →
        ∀ Y : Space → Space, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R t) Y →
          F (t,s) G = ∫ y in R t '' (W \ core v.S v.w),
            first ((Z ∘ (Q s).symm) ∘ (R t).symm) Y 0 y := by
  have h := mixed_charts u.wall.cp a l.toSmoothClock
  obtain ⟨F,c,g⟩ := h.action (outer_side u) (gap_visible u)
  refine ⟨F,c,?_⟩
  obtain ⟨δ,p,d⟩ := Metric.eventually_nhds_iff.mp g
  filter_upwards [ball_mem_nhds (0:ℝ) p] with s hs
  filter_upwards [ball_mem_nhds (0:ℝ) p] with t ht Z z G i Y m
  have b : (t,s) ∈ ball (0:Plane) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    simpa [mem_ball] using And.intro ht hs
  obtain ⟨_,k⟩ := h.chart (t,s)
  obtain ⟨_,j⟩ := a.chart t
  have n := l.track v.dom.oo a t s
  have f := Track.static u n k j m
  rw [d b Z z G i Y f,n.gap]
  rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
