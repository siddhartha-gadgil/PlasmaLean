/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupGauss

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

abbrev ScalarTest := SchwartzMap Space ℂ

def axis (j : Fin 6) : ℂ →L[ℂ] Fiber :=
  (1 : ℂ →L[ℂ] ℂ).smulRight (EuclideanSpace.single j 1)

def part (i : Fin 3) (j : Fin 6) (φ : ScalarTest) : Test :=
  SchwartzMap.postcompCLM (axis j) (LineDeriv.lineDerivOp (coord i) φ)

theorem part_apply (i : Fin 3) (j : Fin 6) (φ : ScalarTest) (x : Space) :
    part i j φ x = lineDeriv ℝ φ x (coord i) • (EuclideanSpace.single j (1:ℂ) : Fiber) := by
  rw [part,SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply]
  rfl

theorem transform_axis (j : Fin 6) (φ : ScalarTest) (ξ : Space) :
    𝓕 (SchwartzMap.postcompCLM (axis j) φ) ξ = axis j (𝓕 φ ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq,
    ← (axis j).integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr φ.integrable)]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.postcompCLM_apply,Circle.smul_def,Circle.smul_def,map_smul]

theorem transform_part (i : Fin 3) (j : Fin 6) (φ : ScalarTest) (ξ : Space) :
    𝓕 (part i j φ) ξ =
    (2 * (Real.pi:ℂ) * Complex.I * (ξ i * 𝓕 φ ξ)) • (EuclideanSpace.single j (1:ℂ) : Fiber) := by
  have h : Function.HasTemperateGrowth (fun x : Space => inner ℝ x (coord i)) := by fun_prop
  rw [part,transform_axis,SchwartzMap.fourier_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply h]
  simp only [coord,EuclideanSpace.inner_single_right,one_mul,conj_trivial,Complex.real_smul,
    smul_eq_mul]
  rfl

/-- Electric and magnetic scalar gradients as one test field. -/
def gradients (φ ψ : ScalarTest) : Test :=
  part 0 0 φ + part 1 1 φ + part 2 2 φ + part 0 3 ψ + part 1 4 ψ + part 2 5 ψ

theorem gradient_kernel (φ ψ : ScalarTest) (ξ : Space) :
    block ξ (𝓕 (gradients φ ψ) ξ) = 0 := by
  simp only [gradients,FourierAdd.fourier_add]
  change block ξ (𝓕 (part 0 0 φ) ξ + 𝓕 (part 1 1 φ) ξ + 𝓕 (part 2 2 φ) ξ +
    𝓕 (part 0 3 ψ) ξ + 𝓕 (part 1 4 ψ) ξ + 𝓕 (part 2 5 ψ) ξ) = 0
  simp only [transform_part]
  ext i
  fin_cases i <;> simp [block] <;> ring

theorem gradient_graph (φ ψ : ScalarTest) : Graph ((gradients φ ψ).toLp 2 volume) 0 := by
  unfold Graph
  rw [map_zero]
  change ∀ᵐ ξ, (0 : State) ξ = symbol ξ ((𝓕 ((gradients φ ψ).toLp 2 volume) : State) ξ)
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [Lp.coeFn_zero Fiber 2 (volume : Measure Space),
    (𝓕 (gradients φ ψ)).coeFn_toLp (p:=2) (by norm_num)] with ξ a b
  rw [a,b]
  change (0 : Fiber) = (2 * (Real.pi:ℂ) * Complex.I) • block ξ (𝓕 (gradients φ ψ) ξ)
  rw [gradient_kernel,smul_zero]

def divergence (u : State) (φ ψ : ScalarTest) := -inner ℂ ((gradients φ ψ).toLp 2 volume) u

/-- Propagation of the two distributional Gauss laws from initial data and charge continuity. -/
theorem propagate (u : State) {g : ℝ → State} {t : ℝ} (c : IntervalIntegrable g volume 0 t)
    (ρ : ℝ → ScalarTest → ℂ)
    (init : ∀ φ ψ, divergence u φ ψ = ρ 0 φ)
    (law : ∀ φ ψ, ρ t φ = ρ 0 φ + ∫ s in (0:ℝ)..t, divergence (g s) φ ψ)
    (φ ψ : ScalarTest) : divergence (forced u g t) φ ψ = ρ t φ := by
  rw [law φ ψ,← init φ ψ]
  unfold divergence
  rw [gauss u c (gradient_graph φ ψ),intervalIntegral.integral_neg,neg_add]

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
