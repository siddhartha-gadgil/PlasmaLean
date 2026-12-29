/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticColumn

/-! # Three spatial derivatives of both vacuum launch derivatives -/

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

open FourierTest

variable {P : ℝ → Plane → ℝ}


/-- The action has a C³ curve of coefficients in a space continuously
embedded in C³ of the *two* angular variables. -/
theorem modes_of_orbit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} (a : JointOrbit M L)
    (b : ∀ᶠ t in 𝓝 (0:ℝ), Continuous (P t) ∧ Periodic (P t) ∧
      ∀ h, ContDiff ℝ 2 h → Periodic h → L t h = ∫ z, P t z * h z ∂cellMeasure) :
    ∃ x : ℝ → ScalarModes, ContDiffAt ℝ 3 x 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), P t = synthesis 7 (x t) := by
  obtain ⟨A,c,h⟩ := a.recover
  obtain ⟨B,j⟩ := a.modes
  let x := fun t => ((2*π)^2)⁻¹ • B (A t)
  have s : ContDiffAt ℝ 3 x 0 :=
    (contDiffAt_const (c:=((2*π)^2)⁻¹)).smul (B.contDiff.contDiffAt.comp _ c)
  refine ⟨x,s,?_⟩
  filter_upwards [b,h,a.linear] with t q e r
  apply representation_unique q.1 q.2.1 (synthesis_continuous (by norm_num) _)
    (synthesis_periodic _)
  intro u v w
  rw [← q.2.2 u v w]
  refine r.represent (synthesis_continuous (by norm_num) _) ?_ v w
  intro k
  rw [realLoad_synthesis (by norm_num)]
  change (2*π)^2 * (((2*π)^2)⁻¹ * B (A t) k / R k 0 ^ 7) = _
  rw [j,JointOrbit.coefficient,e]
  have p := zero_lt_one.trans_le (one_le k 0)
  have w := JointOrbit.weight_pos k
  field_simp

def firstRate (P : ℝ → Plane → ℝ) (z : Plane) := deriv (fun t => P t z) 0
def secondRate (P : ℝ → Plane → ℝ) (z : Plane) :=
  deriv (deriv (fun t => P t z)) 0

theorem modes_regular {x : ℝ → ScalarModes} (c : ContDiffAt ℝ 3 x 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), P t = synthesis 7 (x t)) :
    ContDiff ℝ 3 (firstRate P) ∧ ContDiff ℝ 3 (secondRate P) := by
  have u : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ x t :=
    (c.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have a (z) : (fun t => P t z) =ᶠ[𝓝 (0:ℝ)] Frequency.evaluate (s:=7) (by norm_num) z ∘ x := by
    filter_upwards [h] with t e
    rw [e,Function.comp_apply,evaluate_apply]
  have b (z) : deriv (fun t => P t z) =ᶠ[𝓝 (0:ℝ)]
      Frequency.evaluate (s:=7) (by norm_num) z ∘ deriv x := by
    filter_upwards [(a z).eventuallyEq_nhds,u] with t i j
    rw [i.deriv_eq]
    exact ((Frequency.evaluate (s:=7) (by norm_num) z).hasFDerivAt.comp_hasDerivAt
      t j.hasDerivAt).deriv
  have j : firstRate P = synthesis 7 (deriv x 0) := by
    funext z
    rw [firstRate,(b z).self_of_nhds,Function.comp_apply,evaluate_apply]
  have r : ContDiffAt ℝ 2 (deriv x) 0 := by
    have p : ContDiffAt ℝ 2 (fderiv ℝ x) 0 := c.fderiv_right (by norm_num)
    exact p.clm_apply (contDiffAt_const (c:=(1:ℝ)))
  have e : secondRate P = synthesis 7 (deriv (deriv x) 0) := by
    funext z
    rw [secondRate,(b z).deriv_eq,← evaluate_apply (by norm_num)]
    exact ((Frequency.evaluate (s:=7) (by norm_num) z).hasFDerivAt.comp_hasDerivAt
      0 (r.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [j,e]
  exact ⟨synthesis_smooth (m:=3) (by norm_num) _,synthesis_smooth (m:=3) (by norm_num) _⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
