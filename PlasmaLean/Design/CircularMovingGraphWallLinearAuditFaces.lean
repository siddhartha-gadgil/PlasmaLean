/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditBalance

/-! # Normal traces and independent pressure equations at the two sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

/-- Normal component in the actual, inward reference convention. -/
def component (Ψ : Space ≃ₜ Space) (i : CurvedFace) (Y : Space → Space) : Label :=
  fun z => ⟪Y (movedPoint Ψ i z), movedNormal Ψ i z⟫

@[simp] theorem component_zero (Ψ : Space ≃ₜ Space) (i : CurvedFace) :
    component Ψ i 0 = 0 := by ext; simp [component]

private theorem descend {α : Type} (P : α → Prop) (f : α → Label) (F : α → ℝ)
    (h : ∀ a b, P a → P b → f a = f b → F a = F b) :
    ∃ g : Label → ℝ, ∀ a, P a → F a = g (f a) := by
  classical
  let g (t : Label) := if z : ∃ a, P a ∧ f a = t then F z.choose else 0
  refine ⟨g,fun a ha => ?_⟩
  have z : ∃ b, P b ∧ f b = f a := ⟨a,ha,rfl⟩
  rw [show g (f a) = F z.choose from dite_eq_left z]
  exact h a _ ha z.choose_spec.1 z.choose_spec.2.symm

/-- All three Green residuals factor through scalar normal tests. P and Q
are the two pressure actions on the inner sheet, R and S those on the outer.
The jump equations are separate. Only values on normal tests are used. -/
def Tractions (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (r : Charges) : Prop :=
  ∃ P Q R S : Label → ℝ,
    (∀ I : Space → Space, ContDiff ℝ 1 I → r.inner I = P (component Ψ i I)) ∧
    (∀ J : Space → Space, ContDiff ℝ 1 J →
      r.middle J = R (component Ψ o J) - Q (component Ψ i J)) ∧
    (∀ Z : Space → Space, ContDiff ℝ 1 Z → tsupport Z ⊆ W → r.gap Z = -S (component Ψ o Z)) ∧
    (∀ h, P h - Q h + r.first h = 0) ∧ (∀ h, R h - S h + r.last h = 0)

variable {r : Charges}

include u in
theorem Balanced.faces (h : Balanced i o Ψ W r) : Tractions i o Ψ W r := by
  have lift (Y : Space → Space) (c : ContDiff ℝ 1 Y) :
      ∃ Z, WallMotion i o Ψ W (component Ψ i Y) (component Ψ o Y) Y Y Z :=
    PlasmaMotion.launch ⟨c,c,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ u.ref.oo u.wall.op
      (by rw [u.outer]; exact u.gap)
  have a (I J : Space → Space) (c : ContDiff ℝ 1 I) (d : ContDiff ℝ 1 J)
      (e : component Ψ i I = component Ψ i J) : r.inner I = r.inner J := by
    obtain ⟨Z,t⟩ := lift J d
    have b : WallMotion i o Ψ W (component Ψ i J) (component Ψ o J) I J Z :=
      ⟨c,d,t.cz,t.supp,congrFun e,t.inner,t.outer,t.last⟩
    linarith only [h b,h t]
  have d (Z V : Space → Space) (c : ContDiff ℝ 1 Z ∧ tsupport Z ⊆ W)
      (d : ContDiff ℝ 1 V ∧ tsupport V ⊆ W)
      (e : component Ψ o Z = component Ψ o V) : -r.gap Z = -r.gap V := by
    have t : WallMotion i o Ψ W (component Ψ i V) (component Ψ o V) V V V :=
      ⟨d.1,d.1,d.1,d.2,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    have b : WallMotion i o Ψ W (component Ψ i V) (component Ψ o V) V V Z :=
      ⟨d.1,d.1,c.1,c.2,t.first,t.inner,t.outer,congrFun e⟩
    linarith only [h b,h t]
  obtain ⟨P,hP⟩ := descend (ContDiff ℝ 1) (component Ψ i) r.inner a
  obtain ⟨S,hS⟩ := descend (fun Z => ContDiff ℝ 1 Z ∧ tsupport Z ⊆ W)
    (component Ψ o) (fun Z => -r.gap Z) d
  refine ⟨P,P + r.first,S - r.last,S,hP,?_,?_,by intro; simp,by intro; simp⟩
  · intro Y c
    obtain ⟨Z,t⟩ := lift Y c
    have m := hS Z ⟨t.cz,t.supp⟩
    rw [show component Ψ o Z = component Ψ o Y from funext t.last] at m
    simp only [Pi.add_apply,Pi.sub_apply]
    linarith only [m,hP Y c,h t]
  intro Z c a
  exact (neg_neg _).symm.trans (congrArg Neg.neg (hS Z ⟨c,a⟩))

theorem Tractions.balance (h : Tractions i o Ψ W r) : Balanced i o Ψ W r := by
  obtain ⟨P,Q,R,S,a,b,c,l,m⟩ := h
  intro f g I J Z d
  rw [a I d.cx,b J d.cy,c Z d.cz d.supp,
    show component Ψ i I = f from funext d.first,
    show component Ψ i J = f from funext d.inner,
    show component Ψ o J = g from funext d.outer,
    show component Ψ o Z = g from funext d.last]
  linarith only [l f,m g]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
