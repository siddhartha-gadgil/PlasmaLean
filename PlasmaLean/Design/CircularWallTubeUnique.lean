/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellEndpoints

/-! # Uniform injectivity on balls centered on the reference face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Metric
namespace CurvedFace
variable (i : CurvedFace)

theorem tube_separated : ∃ a : ℝ, 0 < a ∧ ∀ r s : ℝ, |r| < a → |s| < a →
    ∀ q p : Plane, i.tube (r,q) = i.tube (s,p) →
      r = s ∧ i.toTestFace.map q = i.toTestFace.map p := by
  have reduce (q : Plane) : ∃ p ∈ angularCell, ∀ r, i.tube (r,p) = i.tube (r,q) := by
    obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
    rw [zero_add] at hm hn
    let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
    refine ⟨p,⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,?_⟩
    let v : Plane := (2*π*m,2*π*n)
    have eq : p + v = q := by ext <;> simp [p,v,zsmul_eq_mul,mul_comm]
    have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
    intro r
    rw [← eq]
    simp only [tube,ray,per,i.per v per]
  obtain ⟨a,pa,sep⟩ := i.separated
  refine ⟨a,pa,?_⟩
  intro r s hr hs q p eq
  obtain ⟨x,hx,ex⟩ := reduce q
  obtain ⟨y,hy,ey⟩ := reduce p
  obtain ⟨e,h⟩ := sep r s hr hs x hx y hy ((ex _).trans (eq.trans (ey _).symm))
  exact ⟨e,(show i.toTestFace.map q = i.toTestFace.map x by simpa [tube,ray] using (ex 0).symm).trans
    (h.trans (by simpa [tube,ray] using ey 0))⟩

theorem tube_unique_small : ∃ a : ℝ, 0 < a ∧ ∀ q : Plane, InjOn i.tube (ball ((0:ℝ),q) a) := by
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  refine ⟨min a π,lt_min pa pi_pos,?_⟩
  rintro q ⟨r,x⟩ hx ⟨s,y⟩ hy eq
  have near {t : ℝ} {z : Plane} (h : (t,z) ∈ ball ((0:ℝ),q) (min a π)) :
      |t| < a ∧ |z.1-q.1| < π ∧ |z.2-q.2| < π := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at h
    exact ⟨by simpa [Real.dist_eq] using (lt_min_iff.mp h.1).1,
      by simpa [Prod.dist_eq,Real.dist_eq,max_lt_iff] using (lt_min_iff.mp h.2).2⟩
  obtain ⟨hr,hx₁,hx₂⟩ := near hx
  obtain ⟨hs,hy₁,hy₂⟩ := near hy
  obtain ⟨e,h⟩ := sep r s hr hs x y eq
  obtain ⟨m,n,mn⟩ := i.emb.injective x y h
  have unique {x y q : ℝ} {k : ℤ} (u : |x-q| < π) (v : |y-q| < π)
      (l : y = x + 2*π*k) : x = y := by
    rw [abs_lt] at u v
    have p : x-q+π ∈ Ioo 0 (2*π) := ⟨by linarith,by linarith⟩
    have t : y-q+π ∈ Ioo 0 (2*π) := ⟨by linarith,by linarith⟩
    linarith [angle_unique p t (n := k) (by linarith)]
  exact Prod.ext e (Prod.ext (unique hx₁ hy₁ (k := m) (congrArg Prod.fst mn))
    (unique hx₂ hy₂ (k := n) (congrArg Prod.snd mn)))

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
