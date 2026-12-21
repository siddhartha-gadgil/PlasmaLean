/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReversible

/-! # Two-sided contact at a critical anchor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}


variable {m : ℝ}

theorem PeriodLift.opposite (h : PeriodLift A m F) : PeriodLift A (-m) (-F) := by
  refine ⟨h.1.opposite,fun x t => by simp [h.2.1],fun x t => ?_⟩
  simp [h.2.2,add_comm]

theorem CriticalAnchor.opposite (h : CriticalAnchor A m q) (ca : Continuous A) :
    CriticalAnchor A (-m) q := by
  intro H per δ pd slack
  have neg := per.opposite
  rw [neg_neg] at neg
  apply h _ neg (δ/2) (half_pos pd)
  obtain ⟨U,hu,b⟩ := slack
  have near := ca.continuousAt (x := q) |>.preimage_mem_nhds
    (Metric.ball_mem_nhds (A q) (by positivity : 0 < δ/4))
  refine ⟨_,inter_mem hu near,?_⟩
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
  have l := b y hy x hx
  rw [← neg_sub y x,norm_neg,map_neg,norm_neg] at l
  have le : ‖A y - A x‖ ≤ δ/2 := by
    rw [← dist_eq_norm]
    have a : dist (A x) (A q) < δ/4 := ex
    have d : dist (A y) (A q) < δ/4 := ey
    linarith [dist_triangle_right (A y) (A x) (A q)]
  have e := ((A y-A x).le_opNorm (y-x)).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  rw [sub_apply] at e
  simp only [Pi.neg_apply]
  linarith [norm_sub_norm_le (A y (y-x)) (A x (y-x))]

theorem CriticalAnchor.lower_contact (h : CriticalAnchor A m q) (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (per : PeriodLift A m F) : LowerContact F q := by
  obtain ⟨H,pH,sol,eq,le⟩ := anchor_envelope ca px pt q (h.opposite ca) per.opposite
  obtain ⟨D,R,pd,pr,k⟩ := second_bound sol pH.1 cp Cp lo hi lip
  obtain ⟨M,b⟩ := bounded_metric ca px pt
  obtain ⟨G,dg,e,below⟩ := k.upper_contact pd pr (pH.1.lipschitz b) q
  refine ⟨G,dg,by simpa [eq] using e,?_⟩
  filter_upwards [below] with x hx
  exact hx.trans (by simpa using neg_le_neg (le x))

end PlasmaLean.Circular.Construction.Flow
