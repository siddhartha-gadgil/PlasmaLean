/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSweepRadius

/-! # A connected side of a curved interface and its null boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist



open MeasureTheory

namespace CurvedFace
variable (i : CurvedFace)

def side (d : ℝ) := i.tube '' (Ioo 0 d ×ˢ univ)

theorem side_path {d : ℝ} (pd : 0 < d) : IsPathConnected (i.side d) :=
  (((convex_Ioo 0 d).isPathConnected (nonempty_Ioo.mpr pd)).prod
    isPathConnected_univ).image (i.tube_analytic i.normal_analytic).continuous

theorem tube_cell (r : ℝ) (q : Plane) :
    ∃ p ∈ angularCell, i.tube (r,p) = i.tube (r,q) := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
  refine ⟨p,⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,?_⟩
  let v : Plane := (2*π*m,2*π*n)
  have eq : p + v = q := by ext <;> simp [p,v,zsmul_eq_mul,mul_comm]
  have per (z) : i.toTestFace.map (z+v) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
  rw [← eq]
  simp only [tube,ray,per,i.per v per]

theorem side_off : ∃ d : ℝ, 0 < d ∧ Disjoint (i.side d) (range i.toTestFace.map) := by
  obtain ⟨d,pd,sep⟩ := i.separated
  refine ⟨d,pd,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩ ⟨z,hz⟩
  change r ∈ Ioo 0 d at hr
  obtain ⟨u,hu,eu⟩ := i.tube_cell r q
  obtain ⟨v,hv,ev⟩ := i.tube_cell 0 z
  have eq : i.tube (r,u) = i.tube (0,v) := by
    rw [eu,ev,← hz]
    simp [tube,ray]
  exact hr.1.ne' (sep r 0 (by rw [abs_of_pos hr.1]; exact hr.2)
    (by simpa using pd) u hu v hv eq).1

theorem torus_null : volume (range i.toTestFace.map) = 0 := by
  have e := seam_null (P := i.tube) (h := 0)
    (fun x _ => (i.tube_analytic i.normal_analytic x trivial).contDiffAt)
  have n : volume (i.tube '' cutBox 0) = 0 := by
    rw [measure_congr e]
    simp [openCell]
  apply measure_mono_null _ n
  rintro _ ⟨q,rfl⟩
  obtain ⟨p,hp,ep⟩ := i.tube_cell 0 q
  exact ⟨(0,p),⟨by simp,hp⟩,ep.trans (by simp [tube,ray])⟩

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
