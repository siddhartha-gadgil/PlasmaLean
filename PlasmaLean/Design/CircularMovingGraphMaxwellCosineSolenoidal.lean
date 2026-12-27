/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosine
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest

/-! # Translated gradients are invisible to solenoidal magnetic data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel

open Vacuum
open scoped ContDiff

theorem scalar_divergence {A : Space → Space} (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) :
    ContDiff ℝ ∞ (fieldDiv A) ∧ HasCompactSupport (fieldDiv A) := by
  constructor
  · have d : ContDiff ℝ ∞ (fderiv ℝ A) := c.fderiv_right (by simp)
    unfold fieldDiv divOp
    exact ContDiff.sum fun i _ =>
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp
        (d.clm_apply contDiff_const)
  exact (k.fderiv ℝ).comp_left (g := divOp) (by simp [divOp])

theorem scalar_gradient {f : Space → ℝ} (c : ContDiff ℝ ∞ f)
    (y : Space) (ψ : ScalarTest) (e : ∀ x, ψ x = (f (x-y):ℂ)) (x : Space) :
    gradients 0 ψ x = magnetic (gradient f (x-y)) := by
  have h (i) : lineDeriv ℝ ψ x (coord i) = (gradient f (x-y) i : ℂ) := by
    have g := Complex.ofRealCLM.hasFDerivAt.comp x
      (((c.differentiable (by simp) (x-y)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).sub_const y))
    change HasFDerivAt (fun z => (f (z-y):ℂ)) _ x at g
    rw [show (fun z => (f (z-y):ℂ)) = ⇑ψ from (funext e).symm] at g
    rw [g.differentiableAt.lineDeriv_eq_fderiv,g.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,← inner_gradient_left]
    rw [coord,EuclideanSpace.inner_single_right]
    simp
  ext i
  fin_cases i <;> simp [gradients,part_apply,h,magnetic] <;> simp [lineDeriv]

/-- The translated longitudinal test annihilates weakly solenoidal
magnetic initial data. Compact support is preserved by translation. -/
theorem mag_solenoidal {U W : State} {A : Space → Space}
    (d : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0)
    (w : ∀ᵐ x, W x = -magnetic (gradient (fieldDiv A) x))
    (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) (y : Space) :
    inner ℂ U (moved y W) = 0 := by
  obtain ⟨m,l⟩ := scalar_divergence c k
  let f := fun x => (fieldDiv A (x-y) : ℂ)
  have p : HasCompactSupport f :=
    (l.comp_homeomorph (Homeomorph.subRight y)).comp_left (map_zero Complex.ofRealCLM)
  have b : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (m.comp (contDiff_id.sub contDiff_const))
  let ψ := p.toSchwartzMap b
  have e : moved y W = -(gradients 0 ψ).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [moved_ae y W,(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae w,
      Lp.coeFn_neg ((gradients 0 ψ).toLp 2 volume),
      (gradients 0 ψ).coeFn_toLp (p := 2) (by norm_num)] with x a b l z
    rw [a,b,l,Pi.neg_apply,z,scalar_gradient m y ψ (fun _ => rfl)]
  rw [inner_eq_zero_symm,e,inner_neg_left]
  exact d 0 ψ p

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
