/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellMetric

/-! # Angular transforms of curl tests in the energy norm -/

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


open scoped UniformOperator BoundedContinuousFunction

def curlKernel (A : Matrix) : Matrix →L[ℝ] Space :=
  A.adjoint.comp (curlCLM.comp ((ContinuousLinearMap.compL ℝ Space Space Space).flip A.inverse))

theorem curl_kernel_regular {A : Matrix} {n : ℕ∞ω} (a : A.IsInvertible) :
    ContDiffAt ℝ n curlKernel A := by
  let adj : Matrix →L[ℝ] Matrix :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let J := ContinuousLinearMap.compL ℝ Space Space Space
  have b := adj.contDiff.contDiffAt (n:=n) (x:=A)
  have d := (contDiffAt_const (c:=curlCLM)).clm_comp
    (J.flip.contDiff.contDiffAt.comp A (a.contDiffAt_map_inverse (n:=n)))
  exact b.clm_comp d

theorem applyFields_regular {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    {A : ℝ → (Space →ᵇ (E →L[ℝ] F))} (h : ContDiffAt ℝ n A 0) :
    ContDiffAt ℝ n (fun p => applyFieldL (A p)) 0 :=
  (applyFieldL (E:=E) (G:=F)).contDiff.contDiffAt.comp _ h

theorem curl_chart (c : Chart W V (R t)) (z : ContDiff ℝ 2 Z) (x : Space) :
    curlKernel (fderiv ℝ (R t) x) (fderiv ℝ Z x) =
      (fderiv ℝ (R t) x).adjoint (fieldCurl (Z ∘ (R t).symm) (R t x)) := by
  have i : (fderiv ℝ (R t) x).IsInvertible := invertible (Gap.positive c x)
  have e : fderiv ℝ (R t).symm (R t x) = (fderiv ℝ (R t) x).inverse := by
    have a := fderiv_comp x (c.backward.differentiable (by norm_num) (R t x))
      (c.smooth.differentiable (by norm_num) x)
    rw [(R t).symm_comp_self,fderiv_id] at a
    ext1 y
    have g := congrArg (fun L : Matrix => L ((fderiv ℝ (R t) x).inverse y)) a
    simpa only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,i.self_apply_inverse]
      using g.symm
  rw [curl_linear,Function.comp_apply,
    fderiv_comp _ (z.differentiable (by norm_num) _)
      (c.backward.differentiable (by norm_num) _),e,(R t).symm_apply_apply]
  rfl

theorem Sweep.curl_test (a : Sweep D W R) :
    ∃ C : ℝ → ShapeCoefficient →L[ℝ] (Space →ᵇ Space), ContDiffAt ℝ 13 C 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z : Space → Space, ContDiff ℝ 2 Z →
        ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) → ∀ x,
          C t G x = (fderiv ℝ (R t) x).adjoint (fieldCurl (Z ∘ (R t).symm) (R t x)) := by
  obtain ⟨A,d,e⟩ := a.family.coefficients curlKernel (fun _ i => curl_kernel_regular i)
  have q : ContDiffAt ℝ 13 (fun t => A (t,0)) (0:ℝ) :=
    d.comp (f:=fun t => (t,0)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have l : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨_,applyFields_regular q,?_⟩
  filter_upwards [l.eventually e] with t ht Z z G g x
  obtain ⟨_,c⟩ := a.chart t
  change A (t,0) x (G x) = _
  rw [ht x,g x]
  exact curl_chart c z x

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
