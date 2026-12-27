/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTest
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

abbrev Fiber := EuclideanSpace ℂ (Fin 6)
abbrev State := Lp (α := Space) Fiber 2 volume

/-- Frequency action in the order E₁,E₂,E₃,B₁,B₂,B₃. -/
def block (ξ : Space) (v : Fiber) : Fiber :=
  !₂[ξ 1*v 5 - ξ 2*v 4, ξ 2*v 3 - ξ 0*v 5, ξ 0*v 4 - ξ 1*v 3,
     ξ 2*v 1 - ξ 1*v 2, ξ 0*v 2 - ξ 2*v 0, ξ 1*v 0 - ξ 0*v 1]

def blockL (ξ : Space) : Fiber →ₗ[ℂ] Fiber where
  toFun := block ξ
  map_add' v w := by
    ext i
    fin_cases i <;> simp [block] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [block] <;> ring

def symbol (ξ : Space) : Fiber →L[ℂ] Fiber :=
  (2 * (Real.pi : ℂ) * Complex.I) • (blockL ξ).toContinuousLinearMap

theorem symm (ξ : Space) (v w : Fiber) :
    inner ℂ (block ξ v) w = inner ℂ v (block ξ w) := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,block, RCLike.inner_apply]
  ring

theorem skew (ξ : Space) (v w : Fiber) :
    inner ℂ (symbol ξ v) w + inner ℂ v (symbol ξ w) = 0 := by
  let a := 2 * (Real.pi : ℂ) * Complex.I
  change inner ℂ (a • block ξ v) w + inner ℂ v (a • block ξ w) = 0
  rw [inner_smul_left,inner_smul_right,symm]
  simp [a,map_ofNat]

theorem symbol_cont : Continuous symbol := by
  rw [continuous_clm_apply]
  intro v
  change Continuous (fun ξ => (2 * (Real.pi : ℂ) * Complex.I) • block ξ v)
  suffices h : Continuous (fun ξ => block ξ v) from h.const_smul (2*(Real.pi : ℂ)*Complex.I)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℂ)).comp
    (f := fun ξ => (block ξ v).ofLp)
  apply continuous_pi
  intro i
  fin_cases i <;> simp [block] <;> fun_prop

def mode (ξ : Space) (t : ℝ) := exp ((t:ℂ) • symbol ξ)

theorem mode_zero (ξ : Space) : mode ξ 0 = 1 := by
  unfold mode
  rw [Complex.ofReal_zero,zero_smul ℂ (symbol ξ),exp_zero]

theorem mode_add (ξ : Space) (s t : ℝ) :
    mode ξ (s+t) = mode ξ s * mode ξ t := by
  unfold mode
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (Fiber →L[ℂ] Fiber)
  rw [Complex.ofReal_add,add_smul (s:ℂ) (t:ℂ) (symbol ξ)]
  apply exp_add_of_commute
  apply ContinuousLinearMap.ext
  intro v
  change (s:ℂ) • symbol ξ ((t:ℂ) • symbol ξ v) =
    (t:ℂ) • symbol ξ ((s:ℂ) • symbol ξ v)
  rw [map_smul,map_smul,smul_comm]

theorem mode_deriv (ξ : Space) (v : Fiber) (t : ℝ) :
    HasDerivAt (fun s => mode ξ s v) (symbol ξ (mode ξ t v)) t := by
  have d := (hasDerivAt_exp_smul_const' (symbol ξ) (t:ℂ)).clm_apply (hasDerivAt_const _ v)
  rw [map_zero,add_zero] at d
  have h := (d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  simp at h
  exact h

theorem mode_inner (ξ : Space) (v w : Fiber) (t : ℝ) :
    inner ℂ (mode ξ t v) (mode ξ t w) = inner ℂ v w := by
  let f (s : ℝ) := inner ℂ (mode ξ s v) (mode ξ s w)
  have d (s) : HasDerivAt f 0 s := by
    have h := (mode_deriv ξ v s).inner ℂ (mode_deriv ξ w s)
    rw [add_comm,skew] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  unfold f at h
  rw [mode_zero] at h
  exact h

theorem mode_norm (ξ : Space) (v : Fiber) (t : ℝ) :
    ‖mode ξ t v‖ = ‖v‖ := by
  have h := mode_inner ξ v v t
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow]
  exact h

theorem mode_cont (t : ℝ) : Continuous (fun ξ => mode ξ t) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (Fiber →L[ℂ] Fiber)
  exact exp_continuous.comp (symbol_cont.const_smul (t:ℂ))

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
