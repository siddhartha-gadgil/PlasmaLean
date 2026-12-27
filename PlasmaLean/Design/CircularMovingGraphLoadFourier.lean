/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadBound
public import PlasmaLean.Design.CircularMovingRealLoad

/-! # Testing arbitrary periodic heights on a finite set of frequencies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real MeasureTheory CoilControl CoilControl.Newton CoilControl.SmoothBoundary
open scoped ComplexConjugate

namespace Frequency

variable (S : Finset FaceMode) {h : Label}

/-- Move the derivative onto the finite dual test before taking coefficients.
No symmetry of the frequency set or convergence of a Fourier series is required. -/
theorem partial_test (ch : ContDiff ℝ 1 h) (ph : Periodic h)
    (g : FaceMode → ℤ) (d : Plane) (hd : d = (1,0) ∨ d = (0,1))
    (dx : ∀ a q, fderiv ℝ (facePoly S a) q d =
      facePoly S (fun k => Complex.I * (g k : ℂ) * a k) q) :
    angularTest h (Complex.reCLM ∘ facePoly S (dualMode (loadCoeff h) g)) d =
      (2*π)^2 * ∑ k ∈ S, (g k : ℝ)^2 * ‖loadCoeff h k‖^2 / R k 0 := by
  let a := loadCoeff h
  let b := dualMode a g
  let c := fun k => Complex.I * (g k : ℂ) * b k
  have e : angularTest (Complex.reCLM ∘ facePoly S b) h d =
      (2*π)^2 * ∑ k ∈ S, (c k * conj (a k)).re := by
    change SmoothBoundary.cell
      (fun q => h q * fderiv ℝ (fun z => (facePoly S b z).re) q d) = _
    simp_rw [facePoly_real_fderiv,dx,mul_comm (h _)]
    exact facePoly_load S c ch.continuous
  have ek (k) : (c k * conj (a k)).re = -((g k : ℝ)^2 * ‖a k‖^2 / R k 0) := by
    have eq : c k * conj (a k) =
        -((g k : ℂ)^2 * (a k * conj (a k)) / (R k 0 : ℂ)) := by
      dsimp only [c,b,dualMode]
      rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_assoc,← sq,mul_pow,Complex.I_sq]
      ring
    rw [eq,Complex.mul_conj,← Complex.sq_norm]
    norm_cast
  change angularTest h (Complex.reCLM ∘ facePoly S b) d = _
  erw [Load.test_parts ch ph (facePoly_real_smooth S b) (facePoly_real_periodic S b) d hd,e]
  simp only [ek,Finset.sum_neg_distrib,mul_neg,neg_neg]
  rfl

theorem partial_test_fst (ch : ContDiff ℝ 1 h) (ph : Periodic h) :
    angularTest h (Complex.reCLM ∘ facePoly S (dualMode (loadCoeff h) Prod.fst)) (1,0) =
      (2*π)^2 * ∑ k ∈ S, (k.1 : ℝ)^2 * ‖loadCoeff h k‖^2 / R k 0 :=
  partial_test S ch ph Prod.fst _ (.inl rfl) (facePoly_fst S)

theorem partial_test_snd (ch : ContDiff ℝ 1 h) (ph : Periodic h) :
    angularTest h (Complex.reCLM ∘ facePoly S (dualMode (loadCoeff h) Prod.snd)) (0,1) =
      (2*π)^2 * ∑ k ∈ S, (k.2 : ℝ)^2 * ‖loadCoeff h k‖^2 / R k 0 :=
  partial_test S ch ph Prod.snd _ (.inr rfl) (facePoly_snd S)

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
