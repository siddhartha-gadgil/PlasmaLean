/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellContact

/-! # Uniform estimates on a compact collar from local boundary data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Set MeasureTheory Topology

theorem uniform_strip {r : Vec3 → ℝ} (cr : Continuous r) (hk : IsCompact {y | 0 ≤ r y})
    {P : Vec3 → Prop}
    (patch : ∀ x, r x = 0 → ∃ (s : Set Vec3) (K C : ℝ), s ∈ 𝓝 x ∧
      (∀ y ∈ s, P y) ∧ (∀ y ∈ s, 0 ≤ r y → ∃ z, r z = 0 ∧ dist y z ≤ K*r y) ∧
      ∀ h : ℝ, 0 < h → volume.real (s ∩ r ⁻¹' Icc 0 h) ≤ C*h) :
    ∃ w K C : ℝ, 0 < w ∧ 0 < K ∧
      (∀ y, r y ∈ Icc 0 w → P y) ∧
      (∀ y, r y ∈ Icc 0 w → ∃ z, r z = 0 ∧ dist y z ≤ K*r y) ∧
      ∀ h : ℝ, 0 < h → h ≤ w → volume.real (r ⁻¹' Icc 0 h) ≤ C*h := by
  classical
  choose! s k c hn hp hd hv using patch
  have cp : IsCompact {y | r y = 0} :=
    hk.of_isClosed_subset (isClosed_eq cr continuous_const) (fun _ h => ge_of_eq h)
  obtain ⟨t,ht,cov⟩ := cp.elim_nhds_subcover (fun x => interior (s x))
    (fun x h => interior_mem_nhds.mpr (hn x h))
  let U := ⋃ x ∈ t, interior (s x)
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  have width : ∃ w : ℝ, 0 < w ∧ r ⁻¹' Icc 0 w ⊆ U := by
    by_cases ne : ({y | 0 ≤ r y} \ U).Nonempty
    · obtain ⟨x,hx,hmin⟩ := (hk.diff ho).exists_isMinOn ne cr.continuousOn
      have pos : 0 < r x := lt_of_le_of_ne hx.1 (fun e => hx.2 (cov e.symm))
      refine ⟨r x / 2, by positivity, ?_⟩
      intro y hy
      by_contra out
      exact (not_lt_of_ge (hmin (show y ∈ {y | 0 ≤ r y} \ U from ⟨hy.1,out⟩)))
        (hy.2.trans_lt (half_lt_self pos))
    · exact ⟨1,zero_lt_one,fun y hy => by_contra fun out => ne ⟨y,hy.1,out⟩⟩
  obtain ⟨w,pw,hw⟩ := width
  have pick (y) (hy : r y ∈ Icc 0 w) : ∃ x ∈ t, y ∈ s x := by
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hw hy)
    exact ⟨x,hx,interior_subset h⟩
  refine ⟨w,1 + ∑ x ∈ t, |k x|,∑ x ∈ t, c x,pw,by positivity,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := pick y hy
    exact hp x (ht x hx) y h
  · intro y hy
    obtain ⟨x,hx,h⟩ := pick y hy
    obtain ⟨z,hz,d⟩ := hd x (ht x hx) y h hy.1
    have le : |k x| ≤ ∑ i ∈ t, |k i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (k i)) hx
    exact ⟨z,hz,d.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le.trans (le_add_of_nonneg_left zero_le_one))) hy.1)⟩
  · intro h ph small
    have eq : r ⁻¹' Icc 0 h = ⋃ x ∈ t, s x ∩ r ⁻¹' Icc 0 h := by
      ext y
      rw [mem_iUnion₂]
      constructor
      · intro hy
        obtain ⟨x,hx,sx⟩ := pick y ⟨hy.1,hy.2.trans small⟩
        exact ⟨x,hx,sx,hy⟩
      · rintro ⟨_,_,_,hy⟩
        exact hy
    rw [eq, Finset.sum_mul]
    exact (measureReal_biUnion_finset_le t _).trans
      (Finset.sum_le_sum fun x hx => hv x (ht x hx) h ph)

end PlasmaLean.Circular.Lorentz
