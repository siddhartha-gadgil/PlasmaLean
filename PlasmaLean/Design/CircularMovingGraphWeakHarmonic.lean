/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPoisson
public import PlasmaLean.Design.CircularMovingGraphWeakShape

/-! # Interior regularity for weak harmonic gradient fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

theorem laplace_split {φ : Space → ℝ} (c : ContDiff ℝ 3 φ) (e : Space) (x : Space) :
    fieldDiv (gradient φ) x • e =
      gradient (fun y => ⟪gradient φ y,e⟫) x +
        fieldCurl (fun y => cross e (gradient φ y)) x := by
  obtain ⟨cg,z⟩ := gradient_test (c.of_le (by norm_num) : ContDiff ℝ 2 φ)
  have d := cg.differentiable one_ne_zero x
  have de : DifferentiableAt ℝ (fun _ : Space => e) x := differentiableAt_const _
  have eq := transport_curl de d (by simp [fieldDiv,divOp])
  rw [contraction_gradient d de (z x),← eq]
  simp

theorem grad_test_support {φ : Space → ℝ} {E : Type} [NormedAddCommGroup E]
    {Z : Space → E} (h : ∀ x, gradient φ x = 0 → Z x = 0) : tsupport Z ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra n
  have a := notMem_tsupport_iff_eventuallyEq.mp n
  exact hx (h x (by simp [_root_.gradient,a.fderiv_eq,Pi.zero_def]))

theorem component_poisson (mu : MeasurableSet U) (v : gradientSpace U)
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (e : Space) :
    WeakPoisson U (U.indicator (fun x => ⟪e,v.val x⟫)) 0 := by
  intro φ c k sub
  let ψ := fun y => ⟪gradient φ y,e⟫
  let Z := fun y => cross e (gradient φ y)
  have dg : ContDiff ℝ 2 (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (c.fderiv_right (by norm_num))
  have cp : ContDiff ℝ 2 ψ := dg.inner ℝ contDiff_const
  have cz : ContDiff ℝ 1 Z := (crossBilinear e).contDiff.comp (dg.of_le (by norm_num))
  have sp : tsupport ψ ⊆ tsupport φ :=
    grad_test_support fun _ h => by simp only [ψ,h,inner_zero_left]
  have sz : tsupport Z ⊆ tsupport φ := grad_test_support fun x h => by
    change crossBilinear e (gradient φ x) = _
    rw [h,map_zero]
  have kp : HasCompactSupport ψ := k.of_isClosed_subset (isClosed_tsupport _) sp
  have kz : HasCompactSupport Z := k.of_isClosed_subset (isClosed_tsupport _) sz
  have a := div ψ cp kp (sp.trans sub)
  have b := weak_curl cz kz (sz.trans sub) v
  simp only [ContinuousLinearMap.id_apply,mul_zero,integral_zero,neg_zero] at a
  have gi : IntegrableOn (fun x => ⟪gradient ψ x,v.val x⟫) U := by
    have m := test_gradient_mem U cp kp
    apply (L2.integrable_inner (𝕜 := ℝ) (m.toLp _) v.val).congr
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
  have cc : Continuous (fieldCurl Z) := by
    have da := cz.continuous_fderiv one_ne_zero
    unfold fieldCurl curlOp
    fun_prop
  have kc : HasCompactSupport (fieldCurl Z) := by
    refine (kz.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  have eq : (fun x => U.indicator (fun y => ⟪e,v.val y⟫) x * fieldDiv (gradient φ) x) =
      U.indicator (fun x => ⟪gradient ψ x,v.val x⟫ + ⟪fieldCurl Z x,v.val x⟫) := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,indicator_of_mem hx,mul_comm,← real_inner_smul_left,
        laplace_split c,inner_add_left]
    · simp [hx]
  rw [eq,integral_indicator mu,integral_add gi (integrable_pair cc kc v),a,b]
  simp

theorem interior_recovery (mu : MeasurableSet U) (v : gradientSpace U)
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    {R : ℝ} (p : 0 < R) :
    ∃ W : Space → Space, ContDiff ℝ 1 W ∧
      ∀ᵐ y ∂volume, Metric.closedBall y R ⊆ U → W y = v.val y := by
  let u (j : Fin 3) : Space → ℝ := U.indicator (fun x => v.val x j)
  have l (j) : LocallyIntegrable (u j) volume := by
    have m : MemLp (u j) 2 volume := by
      apply (memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp v.val
    exact m.locallyIntegrable (by norm_num)
  let W (y : Space) := WithLp.toLp 2 (fun j => recover (u j) 0 R y)
  have zero : HasCompactSupport (0 : Space → ℝ) := by simp [HasCompactSupport]
  refine ⟨W,(contDiff_piLp 2).mpr (fun j => recover_regular (l j) contDiff_const
    zero p),?_⟩
  have h (j : Fin 3) : WeakPoisson U (u j) 0 := by
    simpa [u] using component_poisson mu v div (EuclideanSpace.single j 1)
  have all : ∀ᵐ y ∂volume, ∀ j : Fin 3, Metric.closedBall y R ⊆ U →
      u j y = recover (u j) 0 R y :=
    ae_all_iff.mpr fun j => (h j).ae (l j) continuous_const zero p
  filter_upwards [all] with y hy sub
  ext j
  exact (hy j sub).symm.trans (indicator_of_mem (sub (Metric.mem_closedBall_self p.le)) _)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
