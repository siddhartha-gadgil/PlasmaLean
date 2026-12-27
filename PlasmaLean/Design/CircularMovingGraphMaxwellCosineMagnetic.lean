/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosinePhysical
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffMagnetic

/-! # Magnetic field in duality with smooth compact vector tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel

open Bath.Burn.Rel.Flight.Species Vacuum
open scoped ContDiff

theorem pair_injB (u : Fiber) (x : Space) :
    (inner ℂ u (magnetic x)).re = ⟪readB u,x⟫ := by
  simp [readB,magnetic,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

theorem magnetic_test {U : State} {B A : Space → Space}
    (d : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0)
    (u : ∀ᵐ x, U x = magnetic (B x)) (a : ContDiff ℝ ∞ A) (k : HasCompactSupport A) (t : ℝ) :
    (∫ x, ⟪readB (free t U x), A x⟫) =
      1/(4*π) * ∫ θ : Ray, (∫ x, ⟪B x,A (x - t • (θ:Space)) -
        t • fderiv ℝ A (x - t • (θ:Space)) (θ:Space)⟫) ∂sphereLaw := by
  let g := magnetic ∘ A
  have cg : ContDiff ℝ 1 g := magnetic.contDiff.comp (a.of_le (by simp))
  have kg : HasCompactSupport g := k.comp_left (map_zero magnetic)
  have m : MemLp g 2 volume := cg.continuous.memLp_of_hasCompactSupport kg
  let V := m.toLp g
  have v : ∀ᵐ x, V x = magnetic (A x) := m.coeFn_toLp
  have p : reverse U = -U := by
    apply Lp.ext
    filter_upwards [reverse_ae U,Lp.coeFn_neg U,u] with x r i j
    rw [r,i,Pi.neg_apply,j]
    ext l
    fin_cases l <;> simp [parity,magnetic]
  have p₁ : (∫ x, ⟪readB (free t U x), A x⟫) = (inner ℂ (free t U) V).re := by
    rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [v] with x i
    rw [i]
    exact (pair_injB _ _).symm
  have p₂ (θ : Ray) :
      (∫ x, inner ℂ (U x) (g (x - t • (θ:Space)) -
        t • fderiv ℝ g (x - t • (θ:Space)) (θ:Space))) =
      Complex.ofReal (∫ x, ⟪B x,A (x - t • (θ:Space)) -
        t • fderiv ℝ A (x - t • (θ:Space)) (θ:Space)⟫) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [u] with x i
    rw [i,← pair_mag,map_sub,map_smul]
    simp only [g,Function.comp_apply,fderiv_comp _ magnetic.differentiableAt
      (a.differentiable (by simp) _),magnetic.fderiv,ContinuousLinearMap.comp_apply]
  rw [p₁,magnetic_pair d p v a k t,cosine_shift U (A:=g) v cg kg t]
  simp_rw [p₂]
  rw [integral_complex_ofReal]
  norm_cast

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
