/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellCurl

/-! # The shell curl action on physical tests -/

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

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient


open scoped BoundedContinuousFunction

theorem energy_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ShellL2 D} {C : ℝ → E →L[ℝ] (Space →ᵇ Space)}
    {n : ℕ∞ω} (k : IsCompact (closure D))
    (g : ContDiffAt ℝ n u 0) (c : ContDiffAt ℝ n C 0) :
    ∃ A : ℝ → E →L[ℝ] ℝ, ContDiffAt ℝ n A 0 ∧
      ∀ t v, A t v = ∫ x in D, ⟪u t x,C t v x⟫ := by
  let : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) k.measure_lt_top⟩
  let L : (Space →ᵇ Space) →L[ℝ] ShellL2 D :=
    BoundedContinuousFunction.toLp 2 (volume.restrict D) ℝ
  let I : ShellL2 D →L[ℝ] ShellL2 D →L[ℝ] ℝ := innerSL ℝ
  refine ⟨_,(I.contDiff.contDiffAt.comp _ g).clm_comp
    ((contDiffAt_const (c:=L)).clm_comp c),?_⟩
  intro t v
  change ⟪u t,L (C t v)⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict D) ℝ (C t v)]
    with x hx
  exact congrArg (⟪u t x,·⟫) hx

theorem Sweep.curl_action {K : Set Space} (a : Sweep D W R)
    (b : Side D B) (j : NoThrough D K B) :
    ∃ A : ℝ → ShapeCoefficient →L[ℝ] ℝ, ContDiffAt ℝ 13 A 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z : Space → Space, ContDiff ℝ 2 Z →
        ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) →
          (∫ y in D, ⟪B y,fieldCurl (Z ∘ (R t).symm) y⟫) = A t G := by
  obtain ⟨C,d,e⟩ := a.curl_test
  obtain ⟨A,h,w⟩ := energy_test b.cp (a.transported b j) d
  refine ⟨A,h,?_⟩
  filter_upwards [e] with t ht Z z G g
  obtain ⟨_,c⟩ := a.chart t
  have f := push_pair b.md (c.smooth.of_le (by norm_num)) (c.backward.of_le (by norm_num))
    (pushField (R (-t)) B) (fieldCurl (Z ∘ (R t).symm))
  rw [a.back,a.cell] at f
  rw [w,f]
  apply integral_congr_ae
  filter_upwards [((a.path (-t)).push_mem b).coeFn_toLp] with x hx
  rw [ht Z z G g,Sweep.pulled,hx]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
