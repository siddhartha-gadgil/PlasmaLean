/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNormalize
public import PlasmaLean.Design.CircularWallBackEstimate

/-! # One-sided invariant curves for an analytic flux density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist CoilControl

theorem weighted_accumulation {F : Plane → Plane} {ρ : Plane → ℝ} {α ζ r : ℝ}
    (pr : 0 < r) (af : AnalyticOnNhd ℝ F (flatBand r)) (df : degree F)
    (eq : ∀ t, F (t,0) = (t+2*π*α,0))
    (a : AnalyticOnNhd ℝ ρ (flatBand r)) (pos : ∀ x ∈ flatBand r, 0 < ρ x)
    (per : Function.Periodic ρ ((2*π,0):Plane))
    (law : ∀ x ∈ flatBand r, ρ (F x) * (fderiv ℝ F x).det = ρ x)
    (pz : 0 < ζ) (ha : α ∈ retained ζ 3) (τ : ℝ) (pt : 0 < τ) :
    ∃ (β m : ℝ) (Z : ℝ → Plane), Irrational β ∧ (∃ γ : ℝ, 0 < γ ∧ β ∈ retained γ 3) ∧ |β-α| < τ ∧ 0 < m ∧
      (∀ t, m ≤ (Z t).2) ∧ LiftCurve F id (fun _ => 0) (2*π*β) τ Z := by
  obtain ⟨D,G,s,ps,dd,dg,ad,ag,fix,rot,det,side,conj⟩ :=
    normalize_area pr af df eq a pos per law
  obtain ⟨δ,pd,bound⟩ := back_estimate ps ad dd fix τ pt
  let u := min τ (min δ (s/2))
  have pu : 0 < u := by unfold u; positivity
  have ud : u ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have us : u < s := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self ps)
  obtain ⟨β,m,Y,ib,ret,near,pm,hi,ay,dy,low,inv,cl⟩ := analytic_accumulation ps ag dg det rot pz ha u pu
  have ins (t : ℝ) : Y t ∈ flatBand s := by
    have e := (cl t).1
    rw [Prod.dist_eq,max_le_iff] at e
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using e.2 : |(Y t).2-0| ≤ u) us
  let Z := D ∘ Y
  have az : AnalyticOnNhd ℝ Z univ := fun t _ => (ad _ (ins t)).comp (ay _ (mem_univ t))
  have dz (t : ℝ) : Z (t+2*π) = Z t + ((2*π,0):Plane) := by simp [Z,dy,dd (Y t)]
  obtain ⟨t,ht,lt⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr two_pi_pos.le) az.continuous.snd.continuousOn
  have hp := (side _ (ins t)).2 (pm.trans_le (hi t))
  refine ⟨β,_,Z,ib,ret,near.trans_le (min_le_left _ _),hp,?_,az,dz,?_,?_,?_⟩
  · intro x
    have pp : Function.Periodic (fun t => (Z t).2) (2*π) := fun y => by simp [dz]
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    rw [zero_add] at hk
    exact (lt (Ico_subset_Icc_self hk)).trans_eq (pp.sub_zsmul_eq k)
  · have e : (fun t => (Z t).1) = fun t => (Y t).1 := funext fun t => (side _ (ins t)).1
    rw [e]
    exact low
  · intro x
    exact (conj _ (ins x) (by rw [inv]; exact ins _)).trans (congrArg D (inv x))
  · intro x
    have hx := cl x
    simp only [deriv_id,deriv_const',id_eq] at hx ⊢
    have e := (ad _ (ins x)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      (ay x (mem_univ x)).differentiableAt.hasDerivAt
    unfold Z
    rw [e.deriv]
    exact bound x _ _ (hx.1.trans ud) (hx.2.trans ud)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
