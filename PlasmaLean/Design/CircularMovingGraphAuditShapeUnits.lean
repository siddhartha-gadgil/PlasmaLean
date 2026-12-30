/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeResult

/-! # Positive changes of physical units preserve the order-one estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

theorem Shape.scale {L : Pair →L[ℝ] Pair} (a : Shape i o L) {c : ℝ} (p : 0 < c) :
    Shape i o (c • L) := by
  have ker : (c • L).ker = L.ker := LinearMap.ker_smul L.toLinearMap c p.ne'
  have ran : (c • L).range = L.range := LinearMap.range_smul L.toLinearMap c p.ne'
  have eq (x : Pair) : (c • L) x = 0 ↔ L x = 0 := by
    change c • L x = 0 ↔ L x = 0
    simp [p.ne']
  have fd : FiniteDimensional ℝ (c • L).ker := ker.symm ▸ a.finite
  have fred : (c • L).IsFredholm := by
    apply closed_fredholm _ (by rw [ran]; exact a.fredholm.isClosed_range) fd
    rw [ran]
    exact a.fredholm.finite_coker
  refine ⟨?_,?_,?_,fred,fd,fun x z => a.smooth x ((eq x).mp z),?_⟩
  · intro x y
    change areaPair i o 1 x (c • L y) = areaPair i o 1 y (c • L x)
    rw [map_smul,map_smul,a.symmetric]
  · obtain ⟨C,h,b⟩ := a.order
    let D := max (c*C) (max C (C/c))
    have m : c*C ≤ D ∧ C ≤ D ∧ C/c ≤ D := by simp only [← max_le_iff]; exact le_rfl
    refine ⟨D,(mul_pos p h).trans_le m.1,?_⟩
    intro x
    change ‖c • L x‖ ≤ _ ∧ ‖x‖ ≤ D*(‖c • L x‖ + ‖down x‖)
    rw [norm_smul,Real.norm_of_nonneg p.le]
    obtain ⟨lo,hi⟩ := b x
    constructor
    · exact (mul_le_mul_of_nonneg_left lo p.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right m.1 (norm_nonneg _))
    refine hi.trans ?_
    rw [mul_add,mul_add,← mul_assoc D]
    exact add_le_add (mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp m.2.2) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right m.2.1 (norm_nonneg _))
  · obtain ⟨C,N,h,k,g⟩ := a.garding
    refine ⟨C/c,N,by positivity,k,?_⟩
    intro S T u v x hu hv
    have w : (C/c) * (-areaPair i o 1 x ((c • L) x)) =
        C * (-areaPair i o 1 x (L x)) := by
      change (C/c) * (-areaPair i o 1 x (c • L x)) = _
      rw [map_smul,smul_eq_mul]
      field_simp
    rw [w]
    exact g S T u v x hu hv
  intro y
  rw [ran,a.annihilator]
  simp only [eq]

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
