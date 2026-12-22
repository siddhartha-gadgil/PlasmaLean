/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDomainComparison

/-! # Compact normal bands and an interior strip -/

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

namespace CurvedFace
variable (i : CurvedFace)

def cellBand (a : ℝ) : Set BoxPoint := Icc (-a) a ×ˢ angularCell

theorem compact_cellBand (a : ℝ) : IsCompact (cellBand a) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem tube_dist (r s : ℝ) (q : Plane) : dist (i.tube (r,q)) (i.tube (s,q)) = |r-s| := by
  unfold tube ray
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,norm_neg,i.unit,mul_one,Real.norm_eq_abs]

theorem small_strip {Ω : Set Space} (op : IsOpen Ω) (sub : range i.toTestFace.map ⊆ Ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, |r| ≤ d → ∀ q, i.tube (r,q) ∈ Ω := by
  obtain ⟨d,pd,h⟩ :=
    i.emb.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open op sub
  refine ⟨d,pd,fun r hr q => h (mem_cthickening_of_dist_le _ _ _ _ (mem_range_self q) ?_)⟩
  simpa [tube,ray,TestFace.map] using (i.tube_dist r 0 q).trans_le (by simpa using hr)

theorem band_interior {a : ℝ} (pa : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ d ≤ a ∧
      ∀ r : ℝ, |r| ≤ d → ∀ q, i.tube (r,q) ∈ interior (i.tube '' cellBand a) := by
  have sub : range i.toTestFace.map ⊆ interior (i.tube '' cellBand a) := by
    rintro _ ⟨q,rfl⟩
    rw [mem_interior_iff_mem_nhds]
    apply mem_of_superset (i.tube_neighbourhood pa q)
    rintro _ ⟨⟨r,p⟩,⟨hr,_⟩,rfl⟩
    obtain ⟨z,hz,e⟩ := i.tube_cell r p
    exact ⟨(r,z),⟨Ioo_subset_Icc_self hr,hz⟩,e⟩
  obtain ⟨d,pd,h⟩ := i.small_strip isOpen_interior sub
  exact ⟨min d a,lt_min pd pa,min_le_right _ _,fun r hr => h r (hr.trans (min_le_left _ _))⟩

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
