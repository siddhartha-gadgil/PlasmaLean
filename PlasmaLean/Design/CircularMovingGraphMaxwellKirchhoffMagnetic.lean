/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffDiv
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineSolenoidal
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

theorem div_mag {A : Space → Space} (φ : Test) (e : ⇑φ = magnetic ∘ A)
    (c : ContDiff ℝ ∞ A) : divE φ = 0 ∧ ∀ x, divB φ x = (fieldDiv A x:ℂ) := by
  constructor
  · ext x
    simp only [add_apply,divE,entry_apply,e,fderiv_comp x magnetic.differentiableAt
      (c.differentiable (by simp) x),magnetic.fderiv]
    simp [magnetic]
  intro x
  simp only [add_apply,divB,entry_apply,e,fderiv_comp x magnetic.differentiableAt
    (c.differentiable (by simp) x),magnetic.fderiv]
  simp [magnetic,fieldDiv,divOp,coord,coordVec,
    Fin.sum_univ_three]

theorem magnetic_pair {U V : State} {A : Space → Space}
    (d : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0)
    (u : reverse U = -U) (v : ∀ᵐ x, V x = magnetic (A x))
    (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) (t : ℝ) :
    inner ℂ (free t U) V =
      ∫ ξ, (Real.cos (freq ξ * t):ℂ) * inner ℂ (fourier U ξ) (fourier V ξ) := by
  let φ : Test := (show HasCompactSupport (magnetic ∘ A) from
    k.comp_left (map_zero magnetic)).toSchwartzMap (magnetic.contDiff.comp c)
  have e : V = φ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [v,φ.coeFn_toLp (p:=2) (by norm_num)] with x j h
    exact j.trans h.symm
  have iv : reverse V = -V := by
    apply Lp.ext
    filter_upwards [reverse_ae V,Lp.coeFn_neg V,v] with x r i j
    rw [r,i,Pi.neg_apply,j]
    ext l
    fin_cases l <;> simp [parity,magnetic]
  let W := (longitudinal φ).toLp 2 volume
  have w : ∀ᵐ x, W x = -magnetic (gradient (fieldDiv A) x) := by
    have r := div_mag φ (A:=A) rfl c
    have g := scalar_gradient (scalar_divergence c k).1 0 (divB φ)
      (fun x => by rw [sub_zero,r.2])
    filter_upwards [(longitudinal φ).coeFn_toLp (p:=2) (by norm_num)] with x j
    rw [show W x = longitudinal φ x from j,longitudinal,neg_apply,r.1,g,sub_zero]
  have a := even_pair U V W (by rw [e]; exact schwartz_long φ) t
  rw [same_parity u iv] at a
  simpa [mag_solenoidal d w c k,← two_mul] using a

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
