/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAnchorContact

/-! # All maximal lifts have a common derivative at critical anchors -/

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

private theorem sandwich_derivative {H : ℝ × ℝ → ℝ} {P : ℝ × ℝ →L[ℝ] ℝ}
    (dg : HasFDerivAt G P q) (dh : HasFDerivAt H P q) (eg : G q = F q) (eh : H q = F q)
    (lo : ∀ᶠ x in 𝓝 q, G x ≤ F x) (hi : ∀ᶠ x in 𝓝 q, F x ≤ H x) :
    HasFDerivAt F P q := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε pe
  filter_upwards [lo,hi,dg.isLittleO.bound pe,dh.isLittleO.bound pe] with x a b l u
  simp only [Real.norm_eq_abs,abs_le] at l u ⊢
  constructor <;> linarith [l.1,u.2]

theorem CriticalAnchor.differentiable (h : CriticalAnchor A m q) (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (per : PeriodLift A m F) : DifferentiableAt ℝ F q := by
  obtain ⟨G,dg,eq,below⟩ := h.lower_contact ca px pt cp Cp lo hi lip per
  obtain ⟨H,pH,sol,e,le⟩ := anchor_envelope ca px pt q h per
  obtain ⟨D,R,pd,pr,k⟩ := second_bound sol pH.1 cp Cp lo hi lip
  have dh := k.contact pd pr dg (eq.trans e.symm) (below.mono fun x hx => hx.trans (le x))
  exact (sandwich_derivative dg.hasFDerivAt dh eq e below (Eventually.of_forall le)).differentiableAt

private theorem max_lift (f : PeriodLift A m F) (g : PeriodLift A m G) (a : ℝ) :
    PeriodLift A m (fun x => max (F x) (G x+a)) := by
  refine ⟨?_,fun x t => by simp [f.2.1,g.2.1],?_⟩
  · intro x y M b
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [f.1 x y M b,le_max_left (F x) (G x+a)])
      (by linarith [g.1 x y M b,le_max_right (F x) (G x+a)])
  · intro x t
    dsimp only
    rw [f.2.2,g.2.2,add_right_comm (G (x,t)),max_add_add_right]

theorem CriticalAnchor.common (h : CriticalAnchor A m q) (ca : Continuous A)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖)
    (f : PeriodLift A m F) (g : PeriodLift A m G) :
    HasFDerivAt G (fderiv ℝ F q) q := by
  have diff := fun {H} => h.differentiable ca px pt cp Cp lo hi lip (F := H)
  let a := F q-G q
  let H := fun x => max (F x) (G x+a)
  have dh : DifferentiableAt ℝ H q := diff (max_lift f g a)
  have eq : G q+a = F q := by unfold a; ring
  have mf : IsLocalMin (H-F) q := by
    apply Eventually.of_forall
    intro x
    change H q-F q ≤ H x-F x
    simp [H,eq]
  have mg : IsLocalMin (H-G) q := by
    apply Eventually.of_forall
    intro x
    change H q-G q ≤ H x-G x
    unfold H
    rw [eq,max_self]
    linarith [le_max_right (F x) (G x+a)]
  have e := mf.fderiv_eq_zero
  have d := mg.fderiv_eq_zero
  rw [fderiv_sub dh (diff f),sub_eq_zero] at e
  rw [fderiv_sub dh (diff g),sub_eq_zero] at d
  rw [← e,d]
  exact (diff g).hasFDerivAt

end PlasmaLean.Circular.Construction.Flow
