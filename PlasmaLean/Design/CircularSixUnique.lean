/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixLift
public import PlasmaLean.Design.CircularSixOrder

/-! # Irrational invariant lifts at the same frequency agree up to translation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {T : Plane → Plane} {H I : ℝ → ℝ} {Ω a b : ℝ} {Y Z : ℝ → Plane}

theorem LiftCurve.translate_of_hit (y : LiftCurve T H I Ω a Y) (z : LiftCurve T H I Ω b Z)
    (irr : Irrational (Ω/(2*π))) {s t : ℝ} (hit : Y s = Z t) :
    ∀ u, Y (s+u) = Z (t+u) := by
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hd : DenseRange (fun n : ℕ => n • (Ω : AddCircle (2*π))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  let D := fun u => Y (s+u) - Z (t+u)
  have per : Function.Periodic D (2*π) := by
    intro u
    simp only [D,← add_assoc,y.2.1,z.2.1,add_sub_add_right_eq_sub]
  have same (n : ℕ) : Y (s+n • Ω) = Z (t+n • Ω) := by
    induction n with
    | zero => simpa using hit
    | succ n ih =>
      rw [succ_nsmul,← add_assoc,← add_assoc,← y.2.2.2.1,← z.2.2.2.1,ih]
  intro u
  by_contra h
  have cd : Continuous D := (y.1.continuous.comp (continuous_const.add continuous_id)).sub
    (z.1.continuous.comp (continuous_const.add continuous_id))
  have op : IsOpen ((fun v : ℝ => (v : AddCircle (2*π))) '' {v | D v ≠ 0}) :=
    QuotientAddGroup.isOpenMap_coe _ (isOpen_ne_fun cd continuous_const)
  obtain ⟨n,v,hv,e⟩ := hd.exists_mem_open op ⟨_,u,sub_ne_zero.mpr h,rfl⟩
  change (v : AddCircle (2*π)) = n • (Ω : AddCircle (2*π)) at e
  rw [← AddCircle.coe_nsmul] at e
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp e)
  apply hv
  rw [← per.sub_zsmul_eq k,hk,sub_sub_cancel]
  exact sub_eq_zero.mpr (same n)

theorem LiftCurve.unique_shift {f : ℝ → ℝ} {σ c r : ℝ}
    (y : LiftCurve T H I Ω a Y) (z : LiftCurve T H I Ω b Z)
    (irr : Irrational (Ω/(2*π))) (pc : 0 < c)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (iy : ∀ t, Y t ∈ band f r) (iz : ∀ t, Z t ∈ band f r) :
    ∃ v : ℝ, ∀ t, Y t = Z (t+v) := by
  have monoZ : StrictMono (fun t => (Z t).1) :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (z.2.2.1 t)
  obtain ⟨a,b,eq,step⟩ := phase_coincides y.1.continuous.fst z.1.continuous.fst monoZ
    (fun t => congrArg Prod.fst (y.2.1 t)) (fun t => congrArg Prod.fst (z.2.1 t)) Ω
  change (Y a).1 = (Z b).1 at eq
  change (Y (a+Ω)).1 = (Z (b+Ω)).1 at step
  let x := (Y a).1
  let U := {u : ℝ | |u-f x| < r}
  let F := fun u => (T (x,u)).1
  have cv : Convex ℝ U := by
    rw [show U = Metric.ball (f x) r by ext; simp [U,Real.dist_eq] ]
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
  have hit : Y a = Z b := by
    apply Prod.ext eq
    have hb : (Z b).2 ∈ U := by
      change |(Z b).2-f (Y a).1| < r
      rw [eq]
      exact iz b
    apply mono.injOn (show (Y a).2 ∈ U from iy a) hb
    have l : F (Y a).2 = (Y (a+Ω)).1 := congrArg Prod.fst (y.2.2.2.1 a)
    have g : F (Z b).2 = (Z (b+Ω)).1 := by
      change (T ((Y a).1,(Z b).2)).1 = _
      rw [eq,Prod.mk.eta,z.2.2.2.1]
    simp only [l,g,step]
  refine ⟨b-a,fun t => ?_⟩
  convert y.translate_of_hit z irr hit (t-a) using 2 <;> ring

end Persist

end PlasmaLean.Circular.Construction.Flow
