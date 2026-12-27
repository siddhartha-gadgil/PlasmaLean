/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffDriven
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosinePhysical
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The even Maxwell propagator and longitudinal correction -/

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

variable {A : Space → Space} {g : ℝ → State} {ρ : ℝ → Space → ℝ} {t : ℝ}

def ChargeLaw (g : ℝ → State) (ρ : ℝ → Space → ℝ) (t : ℝ) :=
  ∀ s ∈ Icc 0 t, ∀ φ : ScalarTest, HasCompactSupport (⇑φ) →
    divergence (∫ y in (0:ℝ)..s, g y) φ 0 = ∫ x, ρ s x • conj (φ x)

theorem div_elec (φ : Test) (e : ⇑φ = injection ∘ A)
    (c : ContDiff ℝ ∞ A) : divB φ = 0 ∧ ∀ x, divE φ x = (fieldDiv A x:ℂ) := by
  constructor
  · ext x
    simp only [add_apply,divB,entry_apply,e,fderiv_comp x injection.differentiableAt
      (c.differentiable (by simp) x),injection.fderiv]
    simp [injection]
  intro x
  simp only [add_apply,divE,entry_apply,e,fderiv_comp x injection.differentiableAt
    (c.differentiable (by simp) x),injection.fderiv]
  simp [injection,fieldDiv,divOp,coord,coordVec,Fin.sum_univ_three]

theorem translate_gradient (φ : ScalarTest) (x y : Space) :
    gradients (SchwartzMap.compSubConstCLM ℂ y φ) 0 x = gradients φ 0 (x-y) := by
  have h (i : Fin 3) : lineDeriv ℝ (SchwartzMap.compSubConstCLM ℂ y φ) x (coord i) =
      lineDeriv ℝ φ (x-y) (coord i) := by
    have a := (φ.differentiable (x-y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    change HasFDerivAt (⇑(SchwartzMap.compSubConstCLM ℂ y φ)) _ x at a
    rw [a.differentiableAt.lineDeriv_eq_fderiv,a.fderiv,
      (φ.differentiable (x-y)).lineDeriv_eq_fderiv]
    rfl
  simp [gradients,part_apply,h]
  simp [lineDeriv]

theorem ChargeLaw.shift (d : ChargeLaw g ρ t) {s : ℝ} (hs : s ∈ Icc 0 t) (φ : Test)
    (e : ⇑φ = injection ∘ A) (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) (y : Space) :
    inner ℂ (∫ r in (0:ℝ)..s, g r) (moved y ((longitudinal φ).toLp 2 volume)) =
      Complex.ofReal (∫ x, ρ s x * fieldDiv A (x-y)) := by
  obtain ⟨u,w⟩ := div_elec φ e c
  let ψ := SchwartzMap.compSubConstCLM ℂ y (divE φ)
  have b : HasCompactSupport ⇑ψ := by
    have e' : ⇑ψ = Complex.ofRealCLM ∘ (fieldDiv A ∘ (Homeomorph.subRight y)) :=
      funext fun x => w (x-y)
    rw [e']
    exact ((scalar_divergence c k).2.comp_homeomorph _).comp_left (map_zero Complex.ofRealCLM)
  have j : moved y ((longitudinal φ).toLp 2 volume) = -(gradients ψ 0).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [moved_ae y ((longitudinal φ).toLp 2 volume),
      (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae
        ((longitudinal φ).coeFn_toLp (p:=2) (by norm_num) volume),
      Lp.coeFn_neg ((gradients ψ 0).toLp 2 volume),
      (gradients ψ 0).coeFn_toLp (p:=2) (by norm_num)] with x a h i l
    rw [a,h,longitudinal,neg_apply,u,i,Pi.neg_apply,l,translate_gradient]
  have v := d s hs ψ b
  rw [j,← inner_conj_symm,inner_neg_left,← divergence,v,← integral_conj,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [show ψ x = _ from w (x-y)]
  simp [Complex.real_smul]

theorem ChargeLaw.long (d : ChargeLaw g ρ t) {s : ℝ} (hs : s ∈ Icc 0 t) (φ : Test)
    (e : ⇑φ = injection ∘ A) (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) (r : ℝ) :
    signal (∫ y in (0:ℝ)..s, g y) ((longitudinal φ).toLp 2 volume) r =
      Complex.ofReal (r/(4*π) * ∫ θ : Ray, (∫ x, ρ s x * fieldDiv A (x-r • (θ:Space))) ∂sphereLaw) := by
  unfold signal
  simp_rw [d.shift hs φ e c k,integral_complex_ofReal]
  push_cast
  rfl

theorem pair_electric (x y : Space) :
    inner ℂ (injection x) (injection y) = (⟪x,y⟫:ℂ) := by
  simp [injection,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

theorem cosine_current {U V : State} {J : Space → Space}
    (u : ∀ᵐ x, U x = -injection (J x)) (v : ∀ᵐ x, V x = injection (A x))
    (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) (r : ℝ) :
    cosPair U V r = Complex.ofReal (1/(4*π) * ∫ θ : Ray,
      (∫ x, -⟪J x,A (x-r • (θ:Space)) - r • fderiv ℝ A (x-r • (θ:Space)) (θ:Space)⟫) ∂sphereLaw) := by
  unfold cosPair
  rw [cosine_shift (A:=injection ∘ A) U v (injection.contDiff.comp (c.of_le (by simp)))
    (k.comp_left (map_zero injection)),Complex.ofReal_mul,← integral_complex_ofReal]
  congr 1
  · push_cast; rfl
  apply integral_congr_ae
  filter_upwards with θ
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [u] with x j
  rw [j,inner_neg_left,fderiv_comp _ injection.differentiableAt (c.differentiable (by simp) _),
    injection.fderiv,ContinuousLinearMap.comp_apply,Function.comp_apply,← map_smul,
    ← map_sub,pair_electric,Complex.ofReal_neg]
end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
