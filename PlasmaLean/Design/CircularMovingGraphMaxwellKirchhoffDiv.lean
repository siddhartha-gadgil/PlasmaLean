/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffEven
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
def entry (j : Fin 6) : Fiber →L[ℂ] ℂ := PiLp.proj 2 _ j

def divEntry (φ : Test) (i : Fin 3) (j : Fin 6) : ScalarTest :=
  SchwartzMap.postcompCLM (entry j) (LineDeriv.lineDerivOp (coord i) φ)

theorem entry_apply (φ : Test) (i : Fin 3) (j : Fin 6) (x : Space) :
    divEntry φ i j x = fderiv ℝ φ x (coord i) j := by
  rw [divEntry,SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply,
    (φ.differentiable x).lineDeriv_eq_fderiv]
  rfl

theorem entry_post (j : Fin 6) (φ : Test) (ξ : Space) :
    𝓕 (SchwartzMap.postcompCLM (entry j) φ) ξ = 𝓕 φ ξ j := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
  change _ = entry j _
  rw [← (entry j).integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr φ.integrable)]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.postcompCLM_apply,Circle.smul_def,Circle.smul_def,map_smul]

theorem transform_entry (φ : Test) (i : Fin 3) (j : Fin 6) (ξ : Space) :
    𝓕 (divEntry φ i j) ξ = 2 * (π:ℂ) * Complex.I * (ξ i * 𝓕 φ ξ j) := by
  have h : Function.HasTemperateGrowth (fun x : Space => inner ℝ x (coord i)) := by fun_prop
  rw [divEntry,entry_post,SchwartzMap.fourier_lineDerivOp_eq,smul_apply,SchwartzMap.smulLeftCLM_apply h]
  simp only [coord,EuclideanSpace.inner_single_right,one_mul,conj_trivial,Complex.real_smul,
    smul_eq_mul,PiLp.smul_apply]

def divE (φ : Test) := divEntry φ 0 0 + divEntry φ 1 1 + divEntry φ 2 2
def divB (φ : Test) := divEntry φ 0 3 + divEntry φ 1 4 + divEntry φ 2 5
def longitudinal (φ : Test) := -gradients (divE φ) (divB φ)

theorem transform_long (φ : Test) (ξ : Space) :
    𝓕 (longitudinal φ) ξ =
    symbol ξ (symbol ξ (𝓕 φ ξ)) + freq ξ^2 • 𝓕 φ ξ := by
  have r : ‖ξ‖^2 = (ξ 0)^2+(ξ 1)^2+(ξ 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ,add_assoc]
  simp only [longitudinal,gradients,FourierAdd.fourier_add,FourierTransform.fourier_neg,
    neg_apply,add_apply,transform_part,divE,divB,transform_entry]
  let a := 2*(π:ℂ)*Complex.I
  change _ = a • block ξ (a • block ξ (𝓕 φ ξ)) + freq ξ^2 • 𝓕 φ ξ
  unfold freq
  rw [← Complex.coe_smul,mul_pow,r]
  push_cast
  ext i
  fin_cases i <;> simp [a,block] <;> ring_nf <;> simp <;> ring

theorem schwartz_long (φ : Test) :
    ∀ᵐ ξ, fourier ((longitudinal φ).toLp 2 volume) ξ =
      symbol ξ (symbol ξ (fourier (φ.toLp 2 volume) ξ)) +
      (freq ξ)^2 • fourier (φ.toLp 2 volume) ξ := by
  change ∀ᵐ ξ, (𝓕 ((longitudinal φ).toLp 2 volume) : State) ξ =
    symbol ξ (symbol ξ ((𝓕 (φ.toLp 2 volume) : State) ξ)) +
    (freq ξ)^2 • (𝓕 (φ.toLp 2 volume) : State) ξ
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (longitudinal φ)).coeFn_toLp (p:=2) (by norm_num),
    (𝓕 φ).coeFn_toLp (p:=2) (by norm_num)] with ξ a b
  rw [a,b,transform_long]

theorem same_parity {U V : State} (u : reverse U = -U) (v : reverse V = -V) (t : ℝ) :
    inner ℂ (free (-t) U) V = inner ℂ (free t U) V := by
  have h := reverse_pair (free t U) V
  rw [reverse_free,u,v,map_neg,inner_neg_left,inner_neg_right] at h
  exact neg_injective h

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
