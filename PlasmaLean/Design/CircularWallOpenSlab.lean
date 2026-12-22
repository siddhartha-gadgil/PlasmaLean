/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumShellEndpoints

/-! # An open radial slab of a periodic shell chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Metric

open scoped ComplexConjugate

open MeasureTheory


def slab (d : ℝ) : Set BoxPoint := Ioo (-d) (1+d) ×ˢ (univ : Set Plane)

theorem isOpen_slab (d : ℝ) : IsOpen (slab d) := isOpen_Ioo.prod isOpen_univ

theorem convex_slab (d : ℝ) : Convex ℝ (slab d) := (convex_Ioo _ _).prod convex_univ

theorem cutBox_sub_slab {d : ℝ} (pd : 0 < d) : cutBox 1 ⊆ slab d :=
  fun _ h => ⟨⟨(neg_lt_zero.mpr pd).trans_le h.1.1,h.1.2.trans_lt (lt_add_of_pos_right _ pd)⟩,
    trivial⟩

theorem slab_near {U : Set Space} {Q : BoxPoint → Space} (op : IsOpen U)
    (cq : Continuous Q) (ang : Angles Q) (sub : MapsTo Q (cutBox 1) U) :
    ∃ d : ℝ, 0 < d ∧ MapsTo Q (slab d) U := by
  obtain ⟨d,pd,inc⟩ := (compact_cutBox 1).exists_thickening_subset_open
    (op.preimage cq) sub
  refine ⟨d,pd,?_⟩
  rintro ⟨r,x,y⟩ ⟨hr,_⟩
  change -d < r ∧ r < 1+d at hr
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
  rw [zero_add] at hm hn
  let a := x - m • (2*π)
  let b := y - n • (2*π)
  have px : Function.Periodic (fun t => Q (r,t,y)) (2*π) := fun t => ang.1 r t y
  have py : Function.Periodic (fun t => Q (r,a,t)) (2*π) := ang.2 r a
  have eq : Q (r,a,b) = Q (r,x,y) := (py.sub_zsmul_eq n).trans (px.sub_zsmul_eq m)
  rw [← eq]
  let s := min 1 (max 0 r)
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  refine inc (mem_thickening_iff.mpr ⟨(s,a,b),
    ⟨hs,Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,?_⟩)
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg (r-s))]
  unfold s
  rw [abs_lt]
  constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

end PlasmaLean.Circular.Construction.Flow.Persist
