/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianThin
public import PlasmaLean.Design.CircularFlatten

/-! # Cylindrical lifts on the complement of the vertical axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Vacuum Set Construction.Flow Forms Axis Topology

def tubeChart (q : ℝ × (ℝ × ℝ)) : Space := position q.1 q.2.1 q.2.2

theorem tube_fiber {q q' : ℝ × (ℝ × ℝ)} (hq : 0 < 1 + q.2.1) (hq' : 0 < 1 + q'.2.1)
    (eq : tubeChart q = tubeChart q') : q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + n • (2*π) := by
  unfold tubeChart at eq
  rw [← cyl_position q.1 q.2,← cyl_position q'.1 q'.2] at eq
  obtain ⟨hr,hz,n,hn⟩ := (cylPoint_eq_iff_of_pos hq hq').mp eq
  exact ⟨Prod.ext (add_left_cancel hr) hz,n,by rw [zsmul_eq_mul,mul_comm (n : ℝ)]; exact hn⟩

theorem tube_smooth : ContDiff ℝ 2 tubeChart := by
  unfold tubeChart position circle
  fun_prop

theorem tube_deriv (q v : ℝ × (ℝ × ℝ)) :
    fderiv ℝ tubeChart q v =
      v.2.1 • circle q.1 + (1+q.2.1) • (v.1 • tangent q.1) + v.2.2 • coordVec 2 := by
  let f := fun t : ℝ => (q.1+t*v.1,q.2.1+t*v.2.1,q.2.2+t*v.2.2)
  have r (x y : ℝ) : HasDerivAt (fun t : ℝ => x+t*y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x)
  have df : HasDerivAt f v 0 :=
    (r _ _).prodMk ((r _ _).prodMk (r _ _))
  have d := ((tube_smooth.differentiable (by norm_num)) (f 0)).hasFDerivAt.comp_hasDerivAt 0 df
  have dc := (circle_deriv (q.1+0*v.1)).scomp (0:ℝ) (r q.1 v.1)
  have dg := (((r q.2.1 v.2.1).const_add 1).smul dc).add ((r q.2.2 v.2.2).smul_const (coordVec 2))
  simpa [f,add_comm] using d.unique dg

theorem tube_inj (q : ℝ × (ℝ × ℝ)) (hq : 0 < 1 + q.2.1) :
    Function.Injective (fderiv ℝ tubeChart q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  rw [tube_deriv] at h
  have a := congrArg (fun x : Space => x 0) h
  have b := congrArg (fun x : Space => x 1) h
  have c := congrArg (fun x : Space => x 2) h
  simp [circle,tangent] at a b c
  refine Prod.ext ?_ (Prod.ext ?_ c)
  · change v.1 = 0
    apply (mul_eq_zero.mp (show (1+q.2.1)*v.1 = 0 by
      linear_combination -sin q.1 * a + cos q.1 * b -
        (1+q.2.1)*v.1 * sin_sq_add_cos_sq q.1)).resolve_left hq.ne'
  · change v.2.1 = 0
    linear_combination cos q.1 * a + sin q.1 * b - v.2.1 * sin_sq_add_cos_sq q.1

theorem chart_lift {Φ : ℝ × ℝ × ℝ → Space} (sm : ContDiff ℝ 2 Φ) (q : ℝ × (ℝ × ℝ)) (hi : Function.Injective (fderiv ℝ Φ q)) :
    ∃ g : Space → ℝ × (ℝ × ℝ), g (Φ q) = q ∧
      DifferentiableAt ℝ g (Φ q) ∧ ∀ᶠ x in 𝓝 (Φ q), Φ (g x) = x := by
  have de : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = Module.finrank ℝ Space := by
    simp [Module.finrank_prod]
  let L := (LinearEquiv.ofBijective (fderiv ℝ Φ q).toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank de).mp hi⟩).toContinuousLinearEquiv
  have h : HasFDerivAt Φ (L : (ℝ × (ℝ × ℝ)) →L[ℝ] Space) q :=
    (sm.differentiable (by norm_num) q).hasFDerivAt
  have cf := sm.contDiffAt (x := q)
  have strict := cf.hasStrictFDerivAt h (by norm_num)
  let d := strict.toOpenPartialHomeomorph Φ
  have mem : q ∈ d.source := strict.mem_toOpenPartialHomeomorph_source
  exact ⟨d.symm,d.left_inv mem,(cf.to_localInverse h (by norm_num)).differentiableAt (by norm_num),
    d.eventually_right_inverse (d.map_source mem)⟩

theorem tube_lift (q : ℝ × (ℝ × ℝ)) (hq : 0 < 1 + q.2.1) :
    ∃ g : Space → ℝ × (ℝ × ℝ), g (tubeChart q) = q ∧
      DifferentiableAt ℝ g (tubeChart q) ∧ ∀ᶠ x in 𝓝 (tubeChart q), tubeChart (g x) = x := by
  exact chart_lift tube_smooth q (tube_inj q hq)

end PlasmaLean.Circular.CoilControl
