/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffDual
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Time reversal for Maxwell electric tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

def parity : Fiber →L[ℂ] Fiber :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => !₂[v 0,v 1,v 2,-v 3,-v 4,-v 5]
    map_add' := by intros; ext i; fin_cases i <;> simp [add_comm]
    map_smul' := by intros; ext i; fin_cases i <;> simp }

theorem flipSymbol (ξ : Space) (v : Fiber) :
    parity (symbol ξ v) = -symbol ξ (parity v) := by
  let a := 2*(π:ℂ)*Complex.I
  change parity (a • block ξ v) = -(a • block ξ (parity v))
  rw [map_smul,← smul_neg]
  congr 1
  ext i
  fin_cases i <;> simp [parity,block] <;> ring

theorem flipMode {ξ : Space} (h : ξ ≠ 0) (v : Fiber) (t : ℝ) :
    parity (mode ξ t v) = mode ξ (-t) (parity v) := by
  rw [explicit h,explicit h,map_add,map_add,parity.map_smul_of_tower,
    parity.map_smul_of_tower,flipSymbol,flipSymbol,flipSymbol,map_neg,neg_neg,
    show sine ξ (-t) = -sine ξ t by simp [sine,neg_div],mul_neg,Real.cos_neg,
    neg_smul,smul_neg]

def reverse : State →L[ℂ] State := parity.compLpL 2 volume

theorem reverse_ae (U : State) : ∀ᵐ x, reverse U x = parity (U x) :=
  parity.coeFn_compLpL U

theorem parity_test (φ : Test) : reverse (φ.toLp 2 volume) =
    (SchwartzMap.postcompCLM parity φ).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [reverse_ae (φ.toLp 2 volume),φ.coeFn_toLp (p:=2) (by norm_num),
    (SchwartzMap.postcompCLM parity φ).coeFn_toLp (p:=2) (by norm_num)] with x i j k
  rw [i,j,k,SchwartzMap.postcompCLM_apply]

theorem transform_reverse (U : State) : fourier (reverse U) = reverse (fourier U) := by
  have d := SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure Space))
    (F := Fiber) (p := 2) ENNReal.ofNat_ne_top
  refine d.induction_on U ?_ ?_
  · apply isClosed_eq <;> fun_prop
  intro φ
  change 𝓕 (reverse (φ.toLp 2 volume)) = reverse (𝓕 (φ.toLp 2 volume))
  rw [parity_test,SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq,parity_test]
  congr 1
  ext x
  rw [transform_post,SchwartzMap.postcompCLM_apply]

theorem reverse_free (U : State) (t : ℝ) : reverse (free t U) = free (-t) (reverse U) := by
  apply fourier.injective
  rw [transform_reverse,free_spec,free_spec,transform_reverse]
  apply Lp.ext
  filter_upwards [reverse_ae (act t (fourier U)),reverse_ae (fourier U),
    act_ae t (fourier U),act_ae (-t) (reverse (fourier U)),nonzero_ae] with ξ i j k r p
  rw [i,k,r,j,flipMode p]

theorem reverse_pair (U V : State) : inner ℂ (reverse U) V = inner ℂ U (reverse V) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reverse_ae U,reverse_ae V] with x i j
  rw [i,j]
  simp [parity,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

theorem free_electric {U V W : State} (b : reverse U = -U) (e : reverse V = V)
    (d : Graph V W) (t : ℝ) : inner ℂ (free t U) V =
      -((t:ℂ)/(4*π)) * ∫ ω : Ray, inner ℂ U (Kernel.moved (t • (ω:Space)) W) ∂sphereLaw := by
  have h := reverse_pair (free t U) V
  rw [reverse_free,e,b,map_neg,inner_neg_left] at h
  have a := dual_odd U d t
  rw [inner_sub_left,sub_eq_add_neg,h] at a
  linear_combination a/2

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
