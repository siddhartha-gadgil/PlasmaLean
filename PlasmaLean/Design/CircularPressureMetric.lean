/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDominatedRegular

/-! # A periodic pressure metric and its dominated seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

/-- The weighted tangent map inducing the length bound for pressure increase `t`. -/
def pressureMetric (K B : ℝ × ℝ → Space) (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] Space :=
  Real.sqrt (‖B q‖^2 + 2*t) • fderiv ℝ K q

theorem pressureMetric_regular {R z : ℝ → ℝ → ℝ} {B : ℝ × ℝ → Space} {m t : ℝ}
    (emb : EmbeddedTorus R z) (b : TraceForm (torusMap R z) B 1 m) (ht : 0 ≤ t) :
    let A := pressureMetric (torusMap R z) B t
    Continuous A ∧ (∀ x y, A (x+2*π,y) = A (x,y)) ∧ (∀ x y, A (x,y+2*π) = A (x,y)) ∧
    ∃ H : ℝ × ℝ → ℝ, Dominated A H ∧
      (∀ x y, H (x+2*π,y) = H (x,y)) ∧ (∀ x y, H (x,y+2*π) = H (x,y)+m) := by
  intro A
  obtain ⟨cb,bx,by',_,H,ch,hx,hy,dual⟩ := b
  have shift (a : ℝ × ℝ) (hk : ∀ q, torusMap R z (q+a) = torusMap R z q)
      (hb : ∀ q, B (q+a) = B q) (q : ℝ × ℝ) : A (q+a) = A q := by
    unfold A pressureMetric
    rw [hb, ← fderiv_comp_add_right,funext hk]
  refine ⟨?_,?_,?_,H,?_,hx,hy⟩
  · exact ((cb.continuous.norm.pow 2).add continuous_const).sqrt.smul
      (emb.contDiff_torusMap.continuous_fderiv (by norm_num))
  · intro x y
    simpa using shift (2*π,0) emb.torusMap_add_θ (by rintro ⟨x,y⟩; simp [bx]) (x,y)
  · intro x y
    simpa using shift (0,2*π) emb.torusMap_add_φ (by rintro ⟨x,y⟩; simp [by']) (x,y)
  apply dominated_of_derivative (ch.differentiable (by norm_num))
  intro q v
  unfold A pressureMetric
  rw [← dual, smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (by positivity))

end PlasmaLean.Circular.Construction.Flow
