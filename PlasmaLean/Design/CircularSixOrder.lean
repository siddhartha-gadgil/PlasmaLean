/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixConstruction

/-! # Signed order of disjoint invariant curves under the twist condition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

theorem six_order {T : Plane → Plane} {f : ℝ → ℝ} {H : ℝ ≃o ℝ} {Z : ℝ → Plane}
    {Ω ω σ c r : ℝ} (cf : Continuous f) (cz : Continuous Z)
    (dz : ∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane)) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (sg : |σ| = 1) (pc : 0 < c) (pr : 0 < r)
    (center : ∀ t, T (H t,f (H t)) = (H (t+Ω),f (H (t+Ω))))
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (inv : ∀ t, T (Z t) = Z (t+ω)) (ins : ∀ t, Z t ∈ band f r)
    (off : ∀ t, (Z t).2 ≠ f (Z t).1) (ne : ω ≠ Ω) :
    ∀ t, 0 < σ*(ω-Ω)*((Z t).2-f (Z t).1) := by
  obtain ⟨a,b,eq,step⟩ := phase_coincides cz.fst H.continuous H.strictMono
    (fun t => congrArg Prod.fst (dz t)) dh ω
  let x := (Z a).1
  let U := {u : ℝ | |u-f x| < r}
  let F := fun u => (T (x,u)).1
  have cv : Convex ℝ U := by
    rw [show U = Metric.ball (f x) r by ext; simp [U,Real.dist_eq]]
    exact convex_ball _ _
  have df (t : ℝ) (h : t ∈ U) : DifferentiableAt ℝ F t :=
    ((dt (x,t) h).comp t (f := fun u => (x,u)) (by fun_prop)).fst
  have mono : StrictMonoOn (fun u => σ * F u) U := by
    apply strictMonoOn_of_deriv_pos cv
    · exact fun u h => ((df u h).continuousAt.const_mul σ).continuousWithinAt
    intro u hu
    have m := interior_subset hu
    rw [((df u m).hasDerivAt.const_mul σ).deriv]
    exact pc.trans (tw (x,u) m)
  have left : F (Z a).2 = H (b+ω) := (congrArg Prod.fst (inv a)).trans step
  have right : F (f x) = H (b+Ω) := by
    change (T ((Z a).1,f (Z a).1)).1 = _
    rw [eq,center]
  have mem : f x ∈ U := by simp [U,pr]
  have signed : 0 < σ*(H (b+ω)-H (b+Ω))*((Z a).2-f x) := by
    rw [← left,← right,mul_sub σ]
    rcases lt_or_gt_of_ne (off a) with lt|gt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (mono (ins a) mem lt)) (sub_neg.mpr lt)
    · exact mul_pos (sub_pos.mpr (mono mem (ins a) gt)) (sub_pos.mpr gt)
  let D := fun t => σ*(ω-Ω)*((Z t).2-f (Z t).1)
  have good : 0 < D a := by
    have e : 0 < (ω-Ω)*(H (b+ω)-H (b+Ω)) := by
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr lt)
          (sub_neg.mpr (H.strictMono (add_lt_add_right lt _)))
      · exact mul_pos (sub_pos.mpr gt) (sub_pos.mpr (H.strictMono (add_lt_add_right gt _)))
    apply pos_of_mul_pos_left (b := (H (b+ω)-H (b+Ω))^2) _ (sq_nonneg _)
    convert mul_pos signed e using 1
    unfold D x
    ring
  have cd : Continuous D := continuous_const.mul (cz.snd.sub (cf.comp cz.fst))
  intro t
  change 0 < D t
  by_contra! ht
  obtain ⟨u,hu⟩ := intermediate_value_univ t a cd (show (0:ℝ) ∈ Icc (D t) (D a) from ⟨ht,good.le⟩)
  exact mul_ne_zero (mul_ne_zero (show σ ≠ 0 by intro e; simp [e] at sg) (sub_ne_zero.mpr ne))
    (sub_ne_zero.mpr (off u)) hu

end PlasmaLean.Circular.Construction.Flow.Persist
