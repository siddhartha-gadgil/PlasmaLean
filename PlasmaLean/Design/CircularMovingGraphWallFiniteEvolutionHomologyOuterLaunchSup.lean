/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional

/-! # Smooth operator families in the uniform coefficient norm -/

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

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set Space} {n : ℕ}
open scoped BoundedContinuousFunction

namespace UniformOperator
scoped instance (priority := high) : SeminormedAddCommGroup (Space →ᵇ (E →L[ℝ] G)) :=
  (inferInstance : NormedAddCommGroup (Space →ᵇ (E →L[ℝ] G))).toSeminormedAddCommGroup
scoped instance (priority := high) : Module ℝ (Space →ᵇ (E →L[ℝ] G)) :=
  (inferInstance : NormedSpace ℝ (Space →ᵇ (E →L[ℝ] G))).toModule
scoped instance (priority := high) : AddCommMonoid (Space →ᵇ (E →L[ℝ] G)) :=
  (inferInstance : SeminormedAddCommGroup (Space →ᵇ (E →L[ℝ] G))).toAddCommGroup.toAddCommMonoid
scoped instance (priority := high) : TopologicalSpace (Space →ᵇ (E →L[ℝ] G)) :=
  (inferInstance : SeminormedAddCommGroup (Space →ᵇ (E →L[ℝ] G))).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end UniformOperator
open scoped UniformOperator


def applyConstant (A : Space →ᵇ (E →L[ℝ] G)) : E →L[ℝ] (Space →ᵇ G) :=
  let B := fun v : E => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x v)
    (A.continuous.clm_apply continuous_const) (‖A‖ * ‖v‖)
    (fun x => (A x).le_of_opNorm_le (A.norm_coe_le_norm x) v)
  let J : E →ₗ[ℝ] Space →ᵇ G :=
    { toFun := B
      map_add' := fun v w => BoundedContinuousFunction.ext fun x => (A x).map_add v w
      map_smul' := fun c v => BoundedContinuousFunction.ext fun x => (A x).map_smul c v }
  J.mkContinuous ‖A‖ (fun v => (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (fun x => (A x).le_of_opNorm_le (A.norm_coe_le_norm x) v))

def applyConstantL :
    (Space →ᵇ (E →L[ℝ] G)) →L[ℝ] E →L[ℝ] (Space →ᵇ G) :=
  let J : (Space →ᵇ (E →L[ℝ] G)) →ₗ[ℝ] E →L[ℝ] (Space →ᵇ G) :=
    { toFun := applyConstant
      map_add' := by intro a b; ext1 v; exact BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := by intro a b; ext1 v; exact BoundedContinuousFunction.ext fun _ => rfl }
  J.mkContinuous 1 (fun A => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
        (A x).le_of_opNorm_le (A.norm_coe_le_norm x) v)

def applyField (A : Space →ᵇ (E →L[ℝ] G)) : (Space →ᵇ E) →L[ℝ] (Space →ᵇ G) :=
  let w := fun (v : Space →ᵇ E) x =>
    ((A x).le_of_opNorm_le (A.norm_coe_le_norm x) (v x)).trans
      (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) (norm_nonneg _))
  let B := fun v : Space →ᵇ E => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x (v x))
    (A.continuous.clm_apply v.continuous) (‖A‖ * ‖v‖) (w v)
  let J : (Space →ᵇ E) →ₗ[ℝ] Space →ᵇ G :=
    { toFun := B
      map_add' := fun v z => BoundedContinuousFunction.ext fun x => (A x).map_add (v x) (z x)
      map_smul' := fun c v => BoundedContinuousFunction.ext fun x => (A x).map_smul c (v x) }
  J.mkContinuous ‖A‖ (fun v => (BoundedContinuousFunction.norm_le (by positivity)).mpr (w v))

def applyFieldL :
    (Space →ᵇ (E →L[ℝ] G)) →L[ℝ] (Space →ᵇ E) →L[ℝ] (Space →ᵇ G) :=
  let J : (Space →ᵇ (E →L[ℝ] G)) →ₗ[ℝ] (Space →ᵇ E) →L[ℝ] (Space →ᵇ G) :=
    { toFun := applyField
      map_add' := by intro a b; ext1 v; exact BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := by intro a b; ext1 v; exact BoundedContinuousFunction.ext fun _ => rfl }
  J.mkContinuous 1 (fun A => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
        ((A x).le_of_opNorm_le (A.norm_coe_le_norm x) (v x)).trans
          (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) (norm_nonneg _)))

/-- The one-derivative compact support estimate iterates without losing
any parameter derivatives, also for operator-valued coefficient fields. -/
theorem smooth_sup (n : ℕ) (F : E → Space → G) (cp : IsCompact K) {a : G}
    (fix : ∀ t x, x ∉ K → F t x = a)
    (sm : ∀ᶠ t in 𝓝 (0:E), ∀ x, ContDiffAt ℝ (n+1 : ℕ∞ω) (Function.uncurry F) (t,x)) :
    ∃ A : E → (Space →ᵇ G), ContDiffAt ℝ (n+1 : ℕ∞ω) A 0 ∧
      ∀ᶠ t in 𝓝 (0:E), ∀ x, A t x = F t x := by
  induction n generalizing G with
  | zero =>
    norm_num at sm ⊢
    exact sup_regular F cp fix sm
  | succ n ih =>
    push_cast at sm ⊢
    obtain ⟨A,b,h⟩ := sup_regular F cp fix (sm.mono fun _ t x => (t x).of_le (by simp))
    let J := fun t x => fderiv ℝ (fun u => F u x) t
    have z (u x) (hx : x ∉ K) : J u x = 0 := by simp [J,fix _ x hx]
    have g : ∀ᶠ t in 𝓝 (0:E), ∀ x,
        ContDiffAt ℝ (n+1 : ℕ∞ω) (Function.uncurry J) (t,x) := by
      filter_upwards [sm] with t ht x
      have v : ContDiffAt ℝ (n+1+1 : ℕ∞ω)
          (Function.uncurry (fun p : E × Space => fun u => F u p.2)) ((t,x),t) := by
        apply ContDiffAt.comp (g:=Function.uncurry F) (f:=fun p : (E × Space) × E => (p.2,p.1.2))
        · exact ht x
        exact contDiffAt_snd.prodMk contDiffAt_fst.snd
      exact v.fderiv contDiffAt_fst le_rfl
    obtain ⟨B,d,j⟩ := ih J z g
    refine ⟨A,?_,h⟩
    rw [show (n+1 : ℕ∞ω) = ↑(n+1 : ℕ) by simp,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun t => applyConstantL (B t),?_,?_⟩
    · have m : ∀ᶠ t in 𝓝 (0:E), HasFDerivAt A (applyConstantL (B t)) t := by
        filter_upwards [b.eventually (by simp),j,h.eventually_nhds] with t p q r
        have l := (p.differentiableAt one_ne_zero).hasFDerivAt
        convert l using 1
        ext1 v
        apply BoundedContinuousFunction.ext
        intro x
        let e : (Space →ᵇ G) →L[ℝ] G := BoundedContinuousFunction.evalCLM ℝ x
        have y : HasFDerivAt (fun u => F u x) (e.comp (fderiv ℝ A t)) t := by
          refine (e.hasFDerivAt.comp t l).congr_of_eventuallyEq ?_
          filter_upwards [r] with u k
          exact (k x).symm
        change B t x v = _
        rw [q x]
        exact congrArg (fun f : E →L[ℝ] G => f v) y.fderiv
      exact ⟨_,m,fun _ i => i⟩
    simpa using! (applyConstantL (E:=E) (G:=G)).contDiff.contDiffAt.comp (0:E) d

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
