/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialTensor

/-! # The exact scalar pressure law for a spherical momentum distribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {ρ : Measure Space} [IsFiniteMeasure ρ] {m cap : ℝ}

/-- Physical pressure observation is half the trace of the stress integral,
with the trace taken in any three-dimensional orthonormal basis. -/
theorem stress_trace (hm : 0 < m) (cut : ∀ᵐ p ∂ρ, shellK m p ≤ cap)
    (b : OrthonormalBasis (Fin 3) ℝ Space) :
    ∑ i, stress ρ m (b i) (b i) = 2 * pressureMoment ρ m := by
  unfold stress pressureMoment
  rw [← integral_finsetSum _ (fun i _ => stress_int hm cut (b i) (b i)),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [(Profile.physical_pair m p).1]
  rw [← b.sum_inner_mul_inner p (Profile.speedVector m p)]
  simp only [real_inner_comm _ p]
  ring

/-- All unit directions see the trace divided by three. -/
theorem stress_unit (s : Spherical ρ) (hm : 0 < m) (cut : ∀ᵐ p ∂ρ, shellK m p ≤ cap)
    {a : Space} (ha : ‖a‖ = 1) : stress ρ m a a = 2/3*pressureMoment ρ m := by
  let b : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun _ _
  have h := stress_trace hm cut b
  have e (i) : stress ρ m (b i) (b i) = stress ρ m a a := by
    rw [stress_diagonal s m _ ha,b.norm_eq_one,one_pow,one_mul]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  linarith only [h]

/-- Polarization is valid because the relativistic velocity is a scalar
multiple of momentum. Both diagonal integrals are absolutely convergent. -/
theorem stress_polarize (hm : 0 < m) (cut : ∀ᵐ p ∂ρ, shellK m p ≤ cap)
    (a b : Space) :
    stress ρ m (a+b) (a+b)-stress ρ m (a-b) (a-b) = 4*stress ρ m a b := by
  unfold stress
  rw [← integral_sub (stress_int hm cut _ _) (stress_int hm cut _ _),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Profile.speedVector,inner_add_left,inner_sub_left,real_inner_smul_right]
  ring

/-- Scalar pressure law for the full tensor. The equality is for all pairs of
vectors, so it determines off-diagonal entries as well as the trace. -/
theorem stress_scalar (s : Spherical ρ) (hm : 0 < m) (cut : ∀ᵐ p ∂ρ, shellK m p ≤ cap)
    (a b : Space) : stress ρ m a b = 2/3*pressureMoment ρ m*⟪a,b⟫ := by
  let f : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun _ _
  have u := f.norm_eq_one 0
  have q := stress_polarize hm cut a b
  rw [stress_diagonal s m (a+b) u,stress_diagonal s m (a-b) u,
    stress_unit s hm cut u,norm_add_sq_real,norm_sub_sq_real] at q
  linarith only [q]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
