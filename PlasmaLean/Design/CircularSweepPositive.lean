/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepJoint

/-! # Positivity of radius along the perturbed trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open Vacuum

variable {V : Set Space} {B : Space → Space}

theorem sweep_positive {y : ℝ → Plane} (vac : VacuumField V B)
    (path : ∀ t ∈ Icc (-(2*π)) (2*π), HasDerivAt y (speedOf B t (y t)) t ∧
      point (t,y t) ∈ V ∧ 0 < angular t (B (point (t,y t))))
    (init : 0 < 1+(y 0).1) : ∀ t ∈ Ico 0 (2*π), 0 < 1+(y t).1 := by
  let S := Ioo (-(2*π)) (2*π)
  let v := fun t => B (point (t,y t))
  let g := fun t => radial t (v t) / angular t (v t)
  let R := fun t => 1+(y t).1
  have cg : ContinuousOn g S := by
    intro t ht
    obtain ⟨dy,m,p⟩ := path t (Ioo_subset_Icc_self ht)
    have cv : ContinuousAt v t := (vac.analyticOnNhd _ m).continuousAt.comp
      (f := fun s => point (s,y s)) (point_smooth.continuous.continuousAt.comp
        (f := fun s => (s,y s)) (continuousAt_id.prodMk dy.continuousAt))
    have co (i : Fin 3) : ContinuousAt (fun s => v s i) t :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.continuousAt.comp cv
    apply ContinuousAt.continuousWithinAt
    exact ((continuous_cos.continuousAt.mul (co 0)).add
      (continuous_sin.continuousAt.mul (co 1))).div
        ((continuous_sin.continuousAt.neg.mul (co 0)).add
          (continuous_cos.continuousAt.mul (co 1))) p.ne'
  let A := fun s => ∫ u in (0:ℝ)..s, g u
  let F := fun s => R s * exp (-A s)
  have d (s : ℝ) (hs : s ∈ Ico 0 (2*π)) : HasDerivAt F 0 s := by
    have sub : uIcc 0 s ⊆ S := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Ioo (neg_neg_of_pos two_pi_pos) hs.2
    have m := sub right_mem_uIcc
    have da : HasDerivAt A (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (cg.mono sub).intervalIntegrable
        (cg.stronglyMeasurableAtFilter isOpen_Ioo _ m) (cg.continuousAt (isOpen_Ioo.mem_nhds m))
    have dr : HasDerivAt R (R s * g s) s := by
      have dx : HasDerivAt (fun u => (y u).1) (speedOf B s (y s)).1 s :=
        (path s (Ioo_subset_Icc_self m)).1.fst
      simpa only [R,g,v,point,speedOf,mul_div_assoc] using dx.const_add 1
    convert dr.mul da.neg.exp using 1
    ring
  intro t ht
  have same : F t - F 0 = 0 := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun _ => 0)
      (a := 0) (b := t) (fun s h => d s (by
        rw [uIcc_of_le ht.1] at h
        exact ⟨h.1,h.2.trans_lt ht.2⟩)) intervalIntegrable_const
    simpa using e.symm
  have pf : 0 < F t := (sub_eq_zero.mp same).symm ▸ mul_pos init (exp_pos _)
  exact pos_of_mul_pos_left pf (exp_pos _).le

end PlasmaLean.Circular.Construction.Flow.Persist
