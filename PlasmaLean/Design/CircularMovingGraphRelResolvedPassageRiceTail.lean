/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSupported

/-! # Which visitors account for the measured passages? -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

/-- A tail under counting passages, distinct from a fraction of distinct
visitors. Only a first moment is used. -/
theorem passage_tail [IsFiniteMeasure P] {E : Set Book} {f : Book → ℝ}
    (g : Measurable f) (p : ∀ z, 0 ≤ f z) (k : Integrable f P)
    {M C : ℝ} (e : (∫ z in E, f z ∂P) = C) (m : M * P.real E ≤ C)
    (h : 0 ≤ M) {ε : ℝ} (s : 0 ≤ ε) :
    (1-ε) * C ≤ ∫ z in {z | ε*M < f z}, f z ∂P := by
  let H := {z | ε*M < f z}
  have a : MeasurableSet H := measurableSet_lt measurable_const g
  have b : (∫ z in Hᶜ, f z ∂P.restrict E) ≤ ε*C := by
    have l : ∀ᵐ z ∂(P.restrict E).restrict Hᶜ, f z ≤ ε*M :=
      (ae_restrict_mem a.compl).mono fun z y => le_of_not_gt y
    apply (integral_mono_ae k.restrict.restrict (integrable_const _) l).trans
    rw [setIntegral_const,smul_eq_mul]
    have u : (P.restrict E).real Hᶜ ≤ P.real E := by
      unfold Measure.real
      rw [Measure.restrict_apply a.compl]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)
    exact (mul_le_mul_of_nonneg_right u (mul_nonneg s h)).trans
      (by linarith [mul_le_mul_of_nonneg_left m s])
  have v := integral_add_compl a (k.restrict (s:=E))
  rw [e] at v
  have i : (∫ z in H, f z ∂P.restrict E) ≤ ∫ z in H, f z ∂P := by
    rw [Measure.restrict_restrict a]
    exact setIntegral_mono_set k.restrict (ae_of_all _ p)
      (Eventually.of_forall inter_subset_left)
  exact le_trans (by linarith) i

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
