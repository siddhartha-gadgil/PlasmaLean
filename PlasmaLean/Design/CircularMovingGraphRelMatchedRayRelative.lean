/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayFibre

/-! # Relative smallness and a derivative bound for stress corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- The thickness r appears in the stress, while the derivative is
bounded independently of r. -/
def Relative (W : Set Space) (θ : Space → ℝ) (r C : ℝ) (f : Space → Space) :=
  ∃ S : MatrixField, Solves S f ∧ (∀ x ∉ W, S x = 0) ∧
    ∀ x v : Space, ‖v‖ ≤ 1 →
      ‖S x v‖ ≤ C * r * θ x ∧ ‖fderiv ℝ (fun y => S y v) x‖ ≤ C

variable {ψ θ : Space → ℝ} {f g : Space → Space} {W K : Set Space} {C D r : ℝ}

theorem Relative.mono (h : Relative W θ r C f)
    (n : ∀ x, 0 ≤ θ x) (p : 0 ≤ r) (l : C ≤ D) : Relative W θ r D f := by
  obtain ⟨S,a,b,e⟩ := h
  refine ⟨S,a,b,?_⟩
  intro x v hv
  have t := e x v hv
  exact ⟨t.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l p) (n x)),
    t.2.trans l⟩

theorem Relative.add (h : Relative W θ r C f) (k : Relative W θ r D g) :
    Relative W θ r (C+D) (fun z => f z + g z) := by
  obtain ⟨S,a,b,e⟩ := h
  obtain ⟨T,q,u,l⟩ := k
  refine ⟨S+T,a.add q,fun x hx => by rw [Pi.add_apply,b x hx,u x hx,zero_add],?_⟩
  intro x v hv
  obtain ⟨i,j⟩ := e x v hv
  obtain ⟨m,n⟩ := l x v hv
  simp only [Pi.add_apply,LinearMap.add_apply]
  rw [add_mul,add_mul,fderiv_fun_add ((a.smooth v).differentiable (by simp) x)
    ((q.smooth v).differentiable (by simp) x)]
  exact ⟨(norm_add_le _ _).trans (add_le_add i m),(norm_add_le _ _).trans (add_le_add j n)⟩

theorem region_mono (A : Set Space) (s : K ⊆ W) : region A K ⊆ region A W :=
  union_subset_union Subset.rfl (image_mono (Set.prod_mono (Set.prod_mono Subset.rfl s) Subset.rfl))

theorem move_off (a : Anchor ψ) (h : Load f) {z : Space}
    (e : z ∉ region (tsupport ψ) (tsupport f)) :
    moveStress a h z = 0 := by
  apply LinearMap.ext
  intro v
  change sweep (tensor ψ f v) z = 0
  exact integral_eq_zero_of_ae
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht => vanish_mix v ht e)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
