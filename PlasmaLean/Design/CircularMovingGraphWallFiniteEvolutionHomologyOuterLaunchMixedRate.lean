/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStaticDensity

/-! # Angular regularity of both vacuum work and its launch derivative -/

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

/-- Differentiate the entire family in just the material-time direction.
No further derivatives are lost by taking angular orbits. -/
theorem first_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E →L[ℝ] ℝ} (c : ContDiffAt ℝ 13 F 0) :
    ∃ A : ℝ → E →L[ℝ] ℝ, ContDiffAt ℝ 12 A 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ g, HasDerivAt (fun t => F (t,s) g) (A s g) (0:ℝ) := by
  let A := fun s => fderiv ℝ F (0,s) (1,0)
  have b : ContDiffAt ℝ 12 (fderiv ℝ F) 0 := c.fderiv_right (by norm_num)
  have d : ContDiffAt ℝ 12 (fun s => fderiv ℝ F (0,s)) (0:ℝ) :=
    b.comp (f:=fun s => (0,s)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨A,d.clm_apply contDiffAt_const,?_⟩
  have r : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [r.eventually (c.eventually (by simp))] with s hs g
  have k : HasDerivAt (fun t : ℝ => (t,s)) ((1:ℝ),0) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have u : HasDerivAt (fun t => F (t,s)) (A s) (0:ℝ) :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 k
  exact (ContinuousLinearMap.apply ℝ ℝ g).hasFDerivAt.comp_hasDerivAt 0 u

include u

theorem mixed_rate (a : SmoothClock W R) (l : Angular Ψ o (core v.S v.w) W e Q) :
    ∃ F A : ℝ → ShapeCoefficient →L[ℝ] ℝ, ContDiffAt ℝ 12 F 0 ∧ ContDiffAt ℝ 12 A 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), ∀ Z : Space → Space, ∀ c : ContDiff ℝ 2 Z, ∀ h : EqOn Z 0 Wᶜ,
        ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) →
        F s G = (∫ z, staticDensity u z * trace Ψ o (Z ∘ (Q s).symm) z ∂cellMeasure) ∧
        A s G = vacuumRate (outer_side u) (vel_reg a.regular)
          ((l.toSmoothClock.compose_test c h s).1.of_le (by norm_num)) := by
  obtain ⟨F,d,g⟩ := mixed_work u a l
  obtain ⟨A,z,b⟩ := first_slice d
  have p : ContDiffAt ℝ 12 (fun s => F (0,s)) (0:ℝ) :=
    (d.of_le (by norm_num : (12:ℕ∞ω) ≤ 13)).comp (f:=fun s => (0,s)) 0
      (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨_,A,p,z,?_⟩
  filter_upwards [b,g] with s hs h Z c i G q
  obtain ⟨w,f⟩ := l.toSmoothClock.compose_test c i s
  constructor
  · obtain ⟨Y,y,k⟩ := static_integral u
    have m := h.self_of_nhds Z c G q
    rw [a.initial] at m
    rw [m Y y]
    simpa [Homeomorph.refl] using k _ w f
  obtain ⟨j,r,n⟩ := vacuum_derivative (W:=W) (outer_side u) a.regular a.initial w (gap_visible u)
  have eq : (fun t => F (t,s) G) =ᶠ[𝓝 (0:ℝ)] j := by
    filter_upwards [n,h] with t nt ht
    obtain ⟨_,k⟩ := a.chart t
    obtain ⟨Y,y⟩ := chart_vacuum (outer_side u) k
    exact (ht Z c G q Y y).trans (nt _ k Y y).symm
  exact (hs G).unique (r.congr_of_eventuallyEq eq)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
