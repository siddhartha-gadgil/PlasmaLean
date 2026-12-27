/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffParity
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundScaled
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

open Bath.Burn.Rel.Flight.Species Vacuum
def injection : Space →L[ℝ] Fiber :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => !₂[(v 0:ℂ),v 1,v 2,0,0,0]
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp [Complex.real_smul] }

theorem pair_inj (u : Fiber) (x : Space) :
    (inner ℂ u (injection x)).re = ⟪readE u,x⟫ := by
  simp [readE,injection,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

theorem pair_mag (x y : Space) :
    inner ℂ (magnetic x) (magnetic y) = (⟪x,y⟫:ℂ) := by
  simp [magnetic,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

theorem curl_inj {A : Space → Space} (x : Space) (d : DifferentiableAt ℝ A x) :
    curlFull (injection ∘ A) x = -magnetic (fieldCurl A x) := by
  simp only [curlFull,Pi.add_apply,curlPart,fderiv_comp x injection.differentiableAt d,
    injection.fderiv,ContinuousLinearMap.comp_apply]
  ext i
  fin_cases i <;> simp [block,magnetic,injection,coord,fieldCurl,curlOp,coordVec] <;> ring


/-- The electric field as a spherical average of the distributional curl,
tested against arbitrary compactly supported C¹ fields. -/
theorem electric_test {U : State} {B A : Space → Space}
    (u : ∀ᵐ x, U x = magnetic (B x)) (a : ContDiff ℝ 1 A) (k : HasCompactSupport A) (t : ℝ) :
    (∫ x, ⟪readE (free t U x), A x⟫) =
      t/(4*π) * ∫ ω : Ray, (∫ x, ⟪B x,fieldCurl A (x - t • (ω:Space))⟫) ∂sphereLaw := by
  let g := injection ∘ A
  have cg : ContDiff ℝ 1 g := injection.contDiff.comp a
  have kg : HasCompactSupport g := k.comp_left (map_zero injection)
  have m : MemLp g 2 volume := cg.continuous.memLp_of_hasCompactSupport kg
  have b := curl_reg cg kg
  have n : MemLp (curlFull g) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  let V := m.toLp g
  let W := n.toLp (curlFull g)
  have p : reverse U = -U := by
    apply Lp.ext
    filter_upwards [reverse_ae U,Lp.coeFn_neg U,u] with x r i j
    rw [r,i,Pi.neg_apply,j]
    ext l
    fin_cases l <;> simp [parity,magnetic]
  have q : reverse V = V := by
    apply Lp.ext
    filter_upwards [reverse_ae V,m.coeFn_toLp] with x r i
    rw [r,show V x = g x from i]
    ext l
    fin_cases l <;> simp [g,parity,injection]
  have d : Graph V W := classical_graph cg kg m.coeFn_toLp n.coeFn_toLp
  have p₁ : (∫ x, ⟪readE (free t U x), A x⟫) = (inner ℂ (free t U) V).re := by
    rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x i
    rw [show V x = g x from i]
    exact (pair_inj _ _).symm
  have p₂ (x : Space) : inner ℂ U (Kernel.moved x W) =
      -Complex.ofReal (∫ y, ⟪B y,fieldCurl A (y-x)⟫) := by
    rw [L2.inner_def,← integral_complex_ofReal,← integral_neg]
    apply integral_congr_ae
    filter_upwards [u,Kernel.moved_ae x W,
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
        (show ∀ᵐ y, W y = curlFull (injection ∘ A) y from n.coeFn_toLp)] with y i j l
    rw [i,j,l,curl_inj _ (a.differentiable (by simp) _),inner_neg_right,pair_mag]
  rw [p₁,free_electric p q d]
  simp_rw [p₂]
  rw [integral_neg,integral_complex_ofReal,neg_mul_neg]
  norm_cast

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
