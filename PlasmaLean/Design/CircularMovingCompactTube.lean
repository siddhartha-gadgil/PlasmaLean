/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlatCollar

/-! # Transferring radially compact data to a curved collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Fields CoilControl

/-- The tube radius can be chosen before the test function. The cutoff lies in
the domain of the tubular inverse and equals one throughout the smaller tube,
so it changes neither the prescribed values nor their support bound. -/
theorem compact_tube (i : CurvedFace) {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) {a : ℝ} (pa : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ d < a ∧ ∀ u : BoxPoint → ℝ, ContDiff ℝ 2 u →
      (∀ r, SmoothBoundary.Periodic (fun q => u (r,q))) →
      (∀ r : ℝ, d/2 ≤ |r| → ∀ q, u (r,q) = 0) →
      ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∀ x ∈ K, f x = 0) ∧ (∀ r : ℝ, |r| < d → ∀ q, f (i.tube (r,q)) = u (r,q)) ∧
        tsupport f ⊆ i.tube '' cellBand (d/2) := by
  obtain ⟨h,ph,ext⟩ := i.tube_extension
  let U := Kᶜ ∩ interior (i.tube '' (Ioo (-h) h ×ˢ univ))
  have op : IsOpen U := ck.isOpen_compl.inter isOpen_interior
  have inc : range i.toTestFace.map ⊆ U := by
    rintro _ ⟨q,rfl⟩
    exact ⟨disjoint_left.mp off.symm (mem_range_self q),
      mem_interior_iff_mem_nhds.mpr (i.tube_neighbourhood ph q)⟩
  obtain ⟨b,pb,near⟩ := i.small_strip op inc
  let d := min (a/2) (min h b)
  have pd : 0 < d := lt_min (half_pos pa) (lt_min ph pb)
  have dh : d ≤ h := (min_le_right _ _).trans (min_le_left _ _)
  have db : d ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have cp (t : ℝ) : IsCompact (i.tube '' cellBand t) :=
    (compact_cellBand t).image (i.tube_analytic i.normal_analytic).continuous
  have sub : i.tube '' cellBand d ⊆ U := by
    rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
    exact near r ((abs_le.mpr hr).trans db) q
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    op (cp d).isClosed sub
  have cχ : ContDiff ℝ 2 χ := by simpa using smooth
  refine ⟨d,pd,(min_le_left _ _).trans_lt (half_lt_self pa),?_⟩
  intro u cu per zero
  have desc (r) : i.Descends (fun q => u (r,q)) := i.descends (per r).first (per r).second
  obtain ⟨g,cg,eq⟩ := ext u cu desc
  have cover : Function.support (χ * g) ⊆ U := by
    rw [← supp]
    intro x hx hz
    exact hx (by simp [hz])
  have ts : tsupport (χ * g) ⊆ i.tube '' cellBand (d/2) := by
    refine closure_minimal ?_ (cp _).isClosed
    intro x hx
    obtain ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩ := interior_subset (cover hx).2
    have small : |r| < d/2 := by
      by_contra! le
      exact hx (by simp [eq r (abs_lt.mpr hr) q,zero r le q])
    obtain ⟨p,hp,e⟩ := i.tube_cell r q
    exact ⟨(r,p),⟨abs_le.mp small.le,hp⟩,e⟩
  refine ⟨χ * g,cχ.mul cg,(cp _).of_isClosed_subset (isClosed_tsupport _) ts,?_,?_,ts⟩
  · intro x hx
    by_contra ne
    exact (cover ne).1 hx
  intro r hr q
  obtain ⟨p,hp,e⟩ := i.tube_cell r q
  have oneq := (one (i.tube (r,q))).mp ⟨(r,p),⟨abs_le.mp hr.le,hp⟩,e⟩
  rw [Pi.mul_apply,oneq,one_mul,eq r (hr.trans_le dh) q]

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
