/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorEndpoint

/-! # Strict selection in both calibrated fuel populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel.Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

theorem variance_positive (h : t ∈ Icc 0 10) :
    0 < Selection.variance (law a.ht) (law a.ht) (kernel c a.θ) z.u z.v t ∧
    0 < Selection.variance (law a.ht) (law a.ht) (fun w => kernel c a.θ w.swap) z.v z.u t := by
  have k := (kernel_smooth c a.θ).continuous
  constructor
  · apply lt_of_le_of_ne (Selection.variance_nonneg z.d h)
    intro e
    refine conditional_not_constant a.ht
      (Selection.conditional_continuous z.d h (fun y =>
        k.comp (show Continuous (fun x : Space => (x,y)) by fun_prop)))
      (mul_pos (Selection.mean_pos z.d h) (Selection.mass_pos z.d h)) ?_
      (Selection.constant_of_zero z.d h e.symm)
    intro x w
    simp [marginal,kernel,w]
  apply lt_of_le_of_ne (Selection.variance_nonneg z.d.flip h)
  intro e
  refine conditional_not_constant a.ht
    (Selection.conditional_continuous z.d.flip h (fun x =>
      k.comp (show Continuous (fun y : Space => (x,y)) by fun_prop)))
    (mul_pos (Selection.mean_pos z.d.flip h) (Selection.mass_pos z.d.flip h)) ?_
    (Selection.constant_of_zero z.d.flip h e.symm)
  intro y w
  simp [marginal,kernel,w]

/-- Velocity selection strictly decreases the surviving reactivity. -/
theorem selected_strict :
    StrictAntiOn (Selection.mean (law a.ht) (law a.ht) (kernel c a.θ) z.u z.v) (Icc 0 10) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (Selection.mean_continuous z.d)
  rw [interior_Icc]
  intro s hs
  rw [(Selection.mean_deriv z.d hs).deriv]
  have e := Ioo_subset_Icc_self hs
  have i := z.variance_positive e
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (div_pos (mul_pos (by norm_num) z.density_positive) (by norm_num)))
    (Selection.mass_pos z.d e)) (add_pos i.1 i.2)

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
