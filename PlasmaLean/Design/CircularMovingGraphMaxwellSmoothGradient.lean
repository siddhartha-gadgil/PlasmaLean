/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCoupled
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel
variable (k : Kernel)

def mollify (φ : ScalarTest) (h : HasCompactSupport (⇑φ)) : ScalarTest :=
  (k.compact.convolution (μ:=volume) (ContinuousLinearMap.lsmul ℝ ℝ) h).toSchwartzMap
    (h.contDiff_convolution_right _ k.smooth.continuous.locallyIntegrable (φ.smooth ⊤))

theorem mollify_deriv (φ : ScalarTest) (h : HasCompactSupport (⇑φ)) (x v : Space) :
    lineDeriv ℝ (k.mollify φ h) x v = ∫ y, k.f (x-y) • lineDeriv ℝ φ y v := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have m := k.smooth.continuous.locallyIntegrable (μ:=(volume : Measure Space))
  have e := h.hasFDerivAt_convolution_right L m (φ.smooth 1) x
  change lineDeriv ℝ (convolution k.f (⇑φ) L volume) x v = _
  rw [e.differentiableAt.lineDeriv_eq_fderiv,e.fderiv,convolution_precompR_apply L m
    (h.fderiv ℝ) ((φ.smooth 1).continuous_fderiv (by simp)), ← convolution_flip L]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [(φ.differentiable y).lineDeriv_eq_fderiv]; rfl)

def test (φ : Test) (x : Space) := ∫ y, k.f (x-y) • φ y

theorem test_int (φ : Test) (x : Space) : Integrable (fun y => k.f (x-y) • φ y) := by
  refine (k.observe_int (φ.toLp 2 volume) x).congr ?_
  filter_upwards [φ.coeFn_toLp (p:=2) (by norm_num)] with y b
  rw [b]

theorem test_add (φ ψ : Test) (x : Space) :
    k.test (φ+ψ) x = k.test φ x + k.test ψ x := by
  rw [test,test,test,← integral_add (k.test_int φ x) (k.test_int ψ x)]
  simp only [add_apply,smul_add]

theorem test_part (φ : ScalarTest) (h : HasCompactSupport (⇑φ)) (x : Space)
    (i : Fin 3) (j : Fin 6) :
    k.test (part i j φ) x = part i j (k.mollify φ h) x := by
  have b : Integrable (fun y => k.f (x-y) • lineDeriv ℝ φ y (coord i)) := by
    have e := k.test_int (part i j φ) x
    let P := EuclideanSpace.proj j (𝕜:=ℂ) (ι:=Fin 6)
    refine (P.integrable_comp e).congr ?_
    filter_upwards with y
    simp [P,part_apply,← Complex.coe_smul]
  rw [part_apply,mollify_deriv,test]
  change _ = axis j (∫ y, k.f (x-y) • lineDeriv ℝ φ y (coord i))
  rw [← (axis j).integral_comp_comm b]
  apply integral_congr_ae
  filter_upwards with y
  rw [part_apply]
  exact ((axis j).restrictScalars ℝ).map_smul _ _ |>.symm

theorem test_gradient (φ ψ : ScalarTest) (h : HasCompactSupport (⇑φ))
    (i : HasCompactSupport (⇑ψ)) (x : Space) :
    k.observe ((gradients φ ψ).toLp 2 volume) x =
      gradients (k.mollify φ h) (k.mollify ψ i) x := by
  have a : k.observe ((gradients φ ψ).toLp 2 volume) x = k.test (gradients φ ψ) x := by
    apply integral_congr_ae
    filter_upwards [(gradients φ ψ).coeFn_toLp (p:=2) (by norm_num)] with y b
    rw [b]
  rw [a]
  simp only [gradients,test_add,test_part k φ h,test_part k ψ i,add_apply]


theorem mollify_support (φ : ScalarTest) (h : HasCompactSupport (⇑φ)) :
    HasCompactSupport (⇑(k.mollify φ h)) :=
  k.compact.convolution (μ:=volume) (ContinuousLinearMap.lsmul ℝ ℝ) h

theorem charge (φ ψ : ScalarTest) (h : HasCompactSupport (⇑φ))
    (i : HasCompactSupport (⇑ψ)) (J : Current) :
    divergence (-k.source J) φ ψ = ∫ y,
      inner ℂ (gradients (k.mollify φ h) (k.mollify ψ i) y) (J y) := by
  rw [divergence,inner_neg_right,neg_neg,work]
  simp_rw [test_gradient k φ ψ h i]

theorem coupled_gauss {S : ℝ} (p : 0 ≤ S) (u : State) (J : Currents S) (x : History S)
    (e : ∀ t : Window S, x t = forced u (extend p (k.drive J)) t.val)
    (ρ : ℝ → ScalarTest → ℂ)
    (init : ∀ φ ψ : ScalarTest, ∀ h : HasCompactSupport (⇑φ), HasCompactSupport (⇑ψ) →
      divergence u φ ψ = ρ 0 (k.mollify φ h))
    (law : ∀ (t : Window S) (φ ψ : ScalarTest), HasCompactSupport (⇑φ) →
      HasCompactSupport (⇑ψ) → ρ t.val φ = ρ 0 φ +
        ∫ s in (0:ℝ)..t.val, ∫ y, inner ℂ (gradients φ ψ y) (J (projIcc 0 S p s) y))
    (t : Window S) (φ ψ : ScalarTest) (h : HasCompactSupport (⇑φ))
    (i : HasCompactSupport (⇑ψ)) :
    divergence (x t) φ ψ = ρ t.val (k.mollify φ h) := by
  rw [law t _ _ (k.mollify_support φ h) (k.mollify_support ψ i),← init φ ψ h i,e t]
  have c := (extend_cont p (k.drive J)).intervalIntegrable (μ:=volume) 0 t.val
  rw [divergence,divergence,gauss u c (gradient_graph φ ψ),neg_add,← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun s _ => k.charge φ ψ h i _

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
