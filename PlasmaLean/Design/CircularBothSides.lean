/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFraction

/-! # Both sides of a connected locally flat surface -/

@[expose] public section
namespace PlasmaLean.Circular.Lorentz
open Set Filter Metric Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S U : Set E}

omit [NormedSpace ℝ E] in
private theorem side_fill (op : IsOpen U) (fr : frontier U ⊆ S)
    (e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
    (eq : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    {b : Set ((ℝ × ℝ) × ℝ)} (cb : Convex ℝ b) (sub : b ⊆ e.target)
    {y : E} (hy : y ∈ e.source) (by' : e y ∈ b) (yu : y ∈ U)
    {H : Set ((ℝ × ℝ) × ℝ)} (ch : Convex ℝ H) (nz : ∀ z ∈ H, z.2 ≠ 0)
    (yh : e y ∈ H) :
    ∀ z ∈ e.source, e z ∈ b → e z ∈ H → z ∈ U := by
  have pre := (cb.inter ch).isPreconnected.image e.symm
    (e.symm.continuousOn.mono (inter_subset_left.trans sub))
  have member (x) (xs : x ∈ e.source) (xb : e x ∈ b) (xh : e x ∈ H) :
      x ∈ e.symm '' (b ∩ H) := ⟨e x,⟨xb,xh⟩,e.left_inv xs⟩
  have inc : closure U ∩ e.symm '' (b ∩ H) ⊆ U := by
    rintro _ ⟨cl, z, ⟨zb,zh⟩, rfl⟩
    by_contra no
    have hit := fr (show e.symm z ∈ frontier U by rw [op.frontier_eq]; exact ⟨cl,no⟩)
    have := (eq _ (e.map_target (sub zb))).mp hit
    rw [e.right_inv (sub zb)] at this
    exact nz z zh this
  exact fun z zs zb zh => pre.subset_of_closure_inter_subset op
    ⟨y,member y hy by' yh,yu⟩ inc (member z zs zb zh)

omit [NormedSpace ℝ E] in
private theorem has_side (op : IsOpen U) (off : ∀ x ∈ U, x ∉ S) (fr : frontier U ⊆ S)
    (e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
    {x : E} (hx : x ∈ e.source)
    (eq : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (cl : x ∈ closure U) :
    (∀ᶠ y in 𝓝 x, 0 < (e y).2 → y ∈ U) ∨
      (∀ᶠ y in 𝓝 x, (e y).2 < 0 → y ∈ U) := by
  obtain ⟨r,pr,sub⟩ := isOpen_iff.mp e.open_target _ (e.map_source hx)
  have nh : e.source ∩ e ⁻¹' ball (e x) r ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx).preimage_mem_nhds
      (ball_mem_nhds _ pr))
  obtain ⟨y,⟨hy,by'⟩,yu⟩ := mem_closure_iff_nhds.mp cl _ nh
  have lin : IsLinearMap ℝ (fun p : (ℝ × ℝ) × ℝ => p.2) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have fill := @side_fill E _ S U op fr e eq _ (convex_ball _ _) sub y hy by' yu
  rcases lt_or_gt_of_ne (mt (eq y hy).mpr (off y yu)) with neg | pos
  · right
    filter_upwards [nh] with z hz
    exact fill (convex_halfSpace_lt lin 0) (fun _ h => ne_of_lt h) neg z hz.1 hz.2
  · left
    filter_upwards [nh] with z hz
    exact fill (convex_halfSpace_gt lin 0) (fun _ h => ne_of_gt h) pos z hz.1 hz.2

omit [NormedSpace ℝ E] in
private theorem side_closure
    (e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
    {x : E} (hx : x ∈ e.source) (zero : (e x).2 = 0)
    {H : ℝ → Prop} (small : ∀ r : ℝ, 0 < r → ∃ t, |t| < r ∧ H t)
    (side : ∀ᶠ y in 𝓝 x, H (e y).2 → y ∈ U) : x ∈ closure U := by
  rw [mem_closure_iff_nhds]
  intro s hs
  have c : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have n := inter_mem (e.open_target.mem_nhds (e.map_source hx))
    (c (inter_mem hs side))
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp n
  obtain ⟨t,lt,ht⟩ := small r pr
  let z := ((e x).1,t)
  have zb : z ∈ ball (e x) r := by
    rw [mem_ball,Prod.dist_eq]
    simpa [z,zero,Real.dist_eq] using lt
  obtain ⟨zt,zs,zu⟩ := sub zb
  exact ⟨e.symm z,zs,zu (by rw [e.right_inv zt]; exact ht)⟩

private theorem positive_small (r : ℝ) (p : 0 < r) : ∃ t : ℝ, |t| < r ∧ 0 < t :=
  ⟨r/2,by rw [abs_of_pos (half_pos p)]; exact half_lt_self p,half_pos p⟩

private theorem negative_small (r : ℝ) (p : 0 < r) : ∃ t : ℝ, |t| < r ∧ t < 0 :=
  ⟨-(r/2),by rw [abs_neg,abs_of_pos (half_pos p)]; exact half_lt_self p,neg_neg_of_pos (half_pos p)⟩

private theorem trace (conn : IsPreconnected S) (op : IsOpen U) (ne : U.Nonempty)
    (notall : Uᶜ.Nonempty) (off : ∀ x ∈ U, x ∉ S) (fr : frontier U ⊆ S)
    (flat : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) : S ⊆ closure U := by
  have loc : ∀ x ∈ S, x ∈ closure U → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ closure U := by
    intro x xs xu
    obtain ⟨e,hx,eq⟩ := flat x xs
    rcases has_side op off fr e hx eq xu with pos | neg
    · filter_upwards [e.open_source.mem_nhds hx,eventually_eventually_nhds.mpr pos] with y hy h
      exact fun ys => side_closure e hy ((eq _ hy).mp ys) positive_small h
    · filter_upwards [e.open_source.mem_nhds hx,eventually_eventually_nhds.mpr neg] with y hy h
      exact fun ys => side_closure e hy ((eq _ hy).mp ys) negative_small h
  have f : (frontier U).Nonempty := by
    rw [← ne_empty_iff_nonempty, ne_eq, frontier_eq_empty_iff]
    exact not_or.mpr ⟨ne.ne_empty,fun h => by simp [h] at notall⟩
  obtain ⟨z,hz⟩ := f
  intro x hx
  by_contra no
  let A := interior {y | y ∈ S → y ∈ closure U}
  have cv : S ⊆ A ∪ (closure U)ᶜ := by
    intro y hy
    by_cases h : y ∈ closure U
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (loc y hy h))
    exact Or.inr h
  have za : z ∈ A := mem_interior_iff_mem_nhds.mpr (loc z (fr hz) hz.1)
  obtain ⟨w,ws,wa,wu⟩ := conn A _ isOpen_interior isClosed_closure.isOpen_compl cv
    ⟨z,fr hz,za⟩ ⟨x,hx,no⟩
  exact wu (interior_subset wa ws)

theorem both_sides (conn : IsPreconnected S) (op : IsOpen U) (ne : U.Nonempty)
    (ext : (closure U)ᶜ.Nonempty) (off : ∀ x ∈ U, x ∉ S) (fr : frontier U ⊆ S)
    (flat : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) :
    S ⊆ closure U ∧ S ⊆ closure (closure U)ᶜ := by
  have one := trace conn op ne (ext.mono (compl_subset_compl.mpr subset_closure)) off fr flat
  refine ⟨one,trace conn isClosed_closure.isOpen_compl ext ?_
    (fun _ h s => h (one s)) ?_ flat⟩
  · rw [compl_compl]
    exact ne.mono subset_closure
  rw [frontier_compl]
  exact frontier_closure_subset.trans fr

omit [NormedSpace ℝ E] in
theorem oriented_side (op : IsOpen U) (off : ∀ x ∈ U, x ∉ S) (fr : frontier U ⊆ S)
    (one : S ⊆ closure U) (two : S ⊆ closure (closure U)ᶜ)
    (e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
    {x : E} (hx : x ∈ e.source)
    (eq : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (xs : x ∈ S) :
    (∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < (e y).2) ∨ (∀ᶠ y in 𝓝 x, y ∈ U ↔ (e y).2 < 0) := by
  have hfr : frontier (closure U)ᶜ ⊆ S := by
    rw [frontier_compl]
    exact frontier_closure_subset.trans fr
  have ext := has_side isClosed_closure.isOpen_compl (fun _ h s => h (one s))
    hfr e hx eq (two xs)
  have nz : ∀ᶠ y in 𝓝 x, y ∈ U → (e y).2 ≠ 0 := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact fun u => mt (eq _ hy).mpr (off y u)
  have dis (y) (u : y ∈ U) (v : y ∈ (closure U)ᶜ) : False := v (subset_closure u)
  rcases has_side op off fr e hx eq (one xs) with p | n <;> rcases ext with p' | n'
  · have bad := side_closure (U := ∅) e hx ((eq _ hx).mp xs) positive_small
      ((p.and p').mono fun y h t => (dis y (h.1 t) (h.2 t)).elim)
    simp at bad
  · left
    filter_upwards [p,n',nz] with y u v w
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt fun t => dis y h (v t)) (w h).symm,u⟩
  · right
    filter_upwards [n,p',nz] with y u v w
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt fun t => dis y h (v t)) (w h),u⟩
  · have bad := side_closure (U := ∅) e hx ((eq _ hx).mp xs) negative_small
      ((n.and n').mono fun y h t => (dis y (h.1 t) (h.2 t)).elim)
    simp at bad

end PlasmaLean.Circular.Lorentz
