/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSerreBox

/-! # Spectral evaluation of a centered second moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Serre
open Fields Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace

def cov (μ : Measure Space) (m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∫ v : Space, (v i-m i)*(v j-m j) ∂μ

variable {μ : Measure Space} [IsFiniteMeasure μ] {F : ℝ}

omit [IsFiniteMeasure μ] in
theorem projection {m : Fin 3 → ℝ}
    (h : ∀ i j, Integrable (fun v : Space => (v i-m i)*(v j-m j)) μ)
    (x : Space) :
    Integrable (fun v : Space => (⟪x,v⟫ - m ⬝ᵥ star x.ofLp)^2) μ ∧
    (∫ v : Space, (⟪x,v⟫ - m ⬝ᵥ star x.ofLp)^2 ∂μ) =
      star x.ofLp ⬝ᵥ (cov μ m) *ᵥ x.ofLp := by
  let g := fun i j (v : Space) => x i * ((v i-m i)*(v j-m j)*x j)
  have i (k l) : Integrable (g k l) μ := ((h k l).mul_const _).const_mul _
  have j (k) : Integrable (fun v => ∑ l, g k l v) μ :=
    integrable_finsetSum _ (fun l _ => i k l)
  have e (v : Space) : (⟪x,v⟫ - m ⬝ᵥ star x.ofLp)^2 = ∑ k, ∑ l, g k l v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,← sub_dotProduct,sq]
    simp only [dotProduct,Pi.sub_apply,Pi.star_apply,star_trivial,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    unfold g
    ring
  simp_rw [e]
  refine ⟨integrable_finsetSum _ (fun k _ => j k),?_⟩
  rw [integral_finsetSum _ (fun k _ => j k)]
  simp only [dotProduct,mulVec,Pi.star_apply,star_trivial]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => i k l),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [g,cov,of_apply,integral_const_mul,integral_mul_const]

theorem covariance_det (cap : Cap μ F) (p : 0 < μ.real univ) {m : Fin 3 → ℝ}
    (h : ∀ i j, Integrable (fun v : Space => (v i-m i)*(v j-m j)) μ) :
    (μ.real univ)^5 ≤ 55296*F^2*(cov μ m).det := by
  have sym : (cov μ m).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,cov,of_apply,star_trivial]
    simp_rw [mul_comm (_ - m j) (_ - m i)]
  let b := sym.eigenvectorBasis
  let y := fun v => (b.repr v).ofLp
  let a := fun i => m ⬝ᵥ star (b i).ofLp
  have mp : MeasurePreserving y volume volume :=
    (PiLp.volume_preserving_ofLp _).comp b.measurePreserving_repr
  have ig (j) : Integrable (fun v => (y v j-a j)^2) μ := by
    simp only [y,OrthonormalBasis.repr_apply_apply]
    exact (projection h (b j)).1
  apply (box cap p y mp a ig).trans
  apply le_of_eq
  rw [sym.det_eq_prod_eigenvalues]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [y,a,OrthonormalBasis.repr_apply_apply,(projection h (b j)).2]
  rw [sym.eigenvalues_eq]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Serre
