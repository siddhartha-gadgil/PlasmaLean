/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumPair

/-! # Analytic regularity of a continuous choice of unit normal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology Module
open scoped RealInnerProductSpace

theorem normal_sign {D : Plane →L[ℝ] Space} (inj : Function.Injective D) {u v : Space}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (nu : ∀ p, ⟪D p,u⟫ = 0) (nv : ∀ p, ⟪D p,v⟫ = 0) : u = v ∨ u = -v := by
  let L := D.toLinearMap.range
  have h : finrank ℝ Lᗮ = 1 := by
    have e := L.finrank_add_finrank_orthogonal
    have d : finrank ℝ L = finrank ℝ Plane := LinearMap.finrank_range_of_inj inj
    rw [d] at e
    have two : finrank ℝ Plane = 2 := by
      change finrank ℝ (ℝ × ℝ) = 2
      simp [Module.finrank_prod]
    simp [two, Space] at e
    exact Nat.add_left_cancel (show 2 + finrank ℝ Lᗮ = 2 + 1 from e)
  have mem {w : Space} (n : ∀ p, ⟪D p,w⟫ = 0) : w ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨p,rfl⟩
    exact n p
  let a : Lᗮ := ⟨u,mem nu⟩
  let b : Lᗮ := ⟨v,mem nv⟩
  have nz : b ≠ 0 := by
    intro e
    have f : v = 0 := congrArg Subtype.val e
    simp [f] at hv
  have s := (finrank_eq_one_iff_of_ne_zero b nz).mp h
  have ha : a ∈ Submodule.span ℝ {b} := by rw [s]; trivial
  obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp ha
  have E : r • v = u := congrArg Subtype.val eq
  have ar : |r| = 1 := by simpa [← E,norm_smul,hv] using hu
  rcases (abs_eq zero_le_one).mp ar with rfl | rfl
  · exact Or.inl (by simpa using E.symm)
  · exact Or.inr (by simpa using E.symm)

theorem CurvedFace.normal_analytic (i : CurvedFace) : AnalyticOnNhd ℝ i.N univ := by
  obtain ⟨N,a,u,n,_⟩ := face_normal_analytic i.toClockFace
  have sg (z) := normal_sign (i.emb.immersion z) (i.unit z) (u z) (i.normal z) (n z)
  have c : Continuous (fun t => ⟪i.N t,N t⟫) := i.cn.inner a.continuous
  have e (z) : ⟪N z,N z⟫ = 1 := by rw [real_inner_self_eq_norm_sq,u,one_pow]
  intro z hz
  rcases sg z with h|h
  · have pos : 0 < ⟪i.N z,N z⟫ := by rw [h,e]; norm_num
    apply (a z hz).congr
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds pos)] with y hy
    apply Eq.symm
    exact (sg y).resolve_right (fun h' => by
      change 0 < ⟪i.N y,N y⟫ at hy
      rw [h',inner_neg_left,e] at hy
      norm_num at hy)
  · have neg : ⟪i.N z,N z⟫ < 0 := by rw [h,inner_neg_left,e]; norm_num
    apply (a z hz).neg.congr
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds neg)] with y hy
    apply Eq.symm
    exact (sg y).resolve_left (fun h' => by
      change ⟪i.N y,N y⟫ < 0 at hy
      rw [h',e] at hy
      norm_num at hy)

end PlasmaLean.Circular.Construction.Flow.Persist
