/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftBundle
public import PlasmaLean.Design.CircularMovingGraphExtensionOrder

/-! # Choosing an ambient shift after fixing the damping strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace Vacuum PolynomialField Axis Harmonic Control Forms Contract
namespace CurvedFace
variable (i : CurvedFace)


private theorem damped_identification {p q : Plane} (eq : i.toTestFace.map p = i.toTestFace.map q)
    (r : ℝ) (v : Plane) : i.tube (r,p+v) = i.tube (r,q+v) := by
  obtain ⟨m,n,rfl⟩ := i.emb.injective p q eq
  let d : Plane := (2*π*m,2*π*n)
  have per (z) : i.toTestFace.map (z+d) = i.toTestFace.map z :=
    periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ z m n
  change i.tube (r,p+v) = i.tube (r,p+d+v)
  rw [add_right_comm p d v]
  simp only [tube,ray,per,i.per d per]

private def shiftPatch (a : ℝ) := {x : Space | ∃ D : Space → BoxPoint,
  AnalyticAt ℝ D x ∧ ∀ᶠ y in 𝓝 x, |(D y).1| < a ∧ i.tube (D y) = y}

private theorem shiftPatch_contains {a : ℝ} (pa : 0 < a) :
    range i.toTestFace.map ⊆ interior (i.shiftPatch a) := by
  rintro _ ⟨q,rfl⟩
  obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
  have base : D (i.toTestFace.map q) = (0,q) := by
    simpa [tube,ray] using left.self_of_nhds
  have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < a :=
    an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pa))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [an.eventually_analyticAt,(small.and right).eventually_nhds] with x hx hm
  exact ⟨D,hx,hm⟩

/-- An angular action translated by a radial bump, fixed outside a compact
band of arbitrarily small width disjoint from a specified closed set. -/
theorem uniform_translation_band {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) {ε : ℝ} (pe : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧
      Disjoint K (i.tube '' cellBand d) ∧
      ∀ e : Plane, ∃ P : AmbientShift,
      (∀ t x, x ∉ i.tube '' cellBand d → P.move t x = x) ∧
      (∀ t r, |r| ≤ d/2 → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+t • e)) := by
  classical
  obtain ⟨a,pa,sep⟩ := i.tube_separated
  have inc : range i.toTestFace.map ⊆ Kᶜ ∩ interior (i.shiftPatch a) :=
    subset_inter (disjoint_left.mp off.symm) (i.shiftPatch_contains pa)
  obtain ⟨b,pb,near⟩ := i.small_strip (ck.isOpen_compl.inter isOpen_interior) inc
  let d := min (ε/2) (min (a/2) b)
  have pd : 0 < d := lt_min (half_pos pe) (lt_min (half_pos pa) pb)
  have de : d < ε := (min_le_left _ _).trans_lt (half_lt_self pe)
  have da : d < a := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self pa))
  have db : d ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  let L := i.tube '' cellBand d
  have cp : IsCompact L := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  have sub : L ⊆ Kᶜ ∩ interior (i.shiftPatch a) := by
    rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
    exact near r ((abs_le.mpr hr).trans db) q
  refine ⟨d,pd,de,disjoint_left.mpr (fun _ hk hl => (sub hl).1 hk),?_⟩
  intro e
  let χ : ContDiffBump (0:ℝ) := ⟨d/2,d,half_pos pd,half_lt_self pd⟩
  let T := fun (t : ℝ) (p : BoxPoint) => i.tube (p.1,p.2+(t * χ p.1) • e)
  let Has := fun x => ∃ p : BoxPoint, |p.1| < a ∧ i.tube p = x
  let F := fun (t : ℝ) (x : Space) => if h : Has x then T t h.choose else x
  have ev (t : ℝ) (p : BoxPoint) (hp : |p.1| < a) : F t (i.tube p) = T t p := by
    have h : Has (i.tube p) := ⟨p,hp,rfl⟩
    rw [show F t (i.tube p) = T t h.choose by simp [F,h]]
    obtain ⟨hr,hq⟩ := sep _ _ h.choose_spec.1 hp h.choose.2 p.2 h.choose_spec.2
    unfold T
    rw [hr]
    exact i.damped_identification hq _ _
  have fixed (t x) (hx : x ∉ L) : F t x = x := by
    by_cases h : Has x
    · obtain ⟨⟨r,q⟩,hr,rfl⟩ := h
      have z : χ r = 0 := by
        by_contra nz
        have m : r ∈ ball (0:ℝ) d := χ.support_eq ▸ (show r ∈ Function.support χ from nz)
        obtain ⟨p,hp,hq⟩ := i.tube_cell r q
        rw [mem_ball,Real.dist_eq,sub_zero] at m
        exact hx ⟨(r,p),⟨abs_le.mp m.le,hp⟩,hq⟩
      rw [ev t _ hr]
      simp [T,z]
    simp [F,h]
  have smooth : ContDiff ℝ ∞ (Function.uncurry F) := by
    apply contDiff_iff_contDiffAt.mpr
    rintro ⟨t,x⟩
    by_cases hx : x ∈ L
    · obtain ⟨D,an,localD⟩ := (show x ∈ i.shiftPatch a from interior_subset (sub hx).2)
      have cd : ContDiffAt ℝ ∞ (fun p : ℝ × Space => D p.2) (t,x) :=
        an.contDiffAt.comp _ contDiffAt_snd
      have cχ : ContDiff ℝ ∞ χ := χ.contDiff
      have ct : ContDiffAt ℝ ∞ (fun p : ℝ × Space => T p.1 (D p.2)) (t,x) :=
        (i.tube_analytic i.normal_analytic).contDiff.contDiffAt.comp _
          (cd.fst.prodMk (cd.snd.add
            ((contDiffAt_fst.mul (cχ.contDiffAt.comp _ cd.fst)).smul contDiffAt_const)))
      apply ct.congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually localD] with p hp
      change F p.1 p.2 = T p.1 (D p.2)
      exact (congrArg (F p.1) hp.2.symm).trans (ev p.1 _ hp.1)
    · apply (show ContDiffAt ℝ ∞ Prod.snd (t,x) from contDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (cp.isClosed.isOpen_compl.mem_nhds hx)]
        with p hp
      exact fixed _ _ hp
  have zero (x) : F 0 x = x := by
    by_cases h : Has x
    · obtain ⟨p,hp,rfl⟩ := h
      rw [ev _ _ hp]
      simp [T]
    simp [F,h]
  have add (t u x) : F (t+u) x = F t (F u x) := by
    by_cases h : Has x
    · obtain ⟨⟨r,q⟩,hp,rfl⟩ := h
      rw [ev _ _ hp,ev u _ hp]
      unfold T
      rw [ev t (r,q+(u*χ r) • e) (show |r| < a from hp)]
      simp only [T,add_mul,add_smul]
      rw [add_assoc,add_comm ((u * χ r) • e)]
    simp [F,h]
  refine ⟨⟨F,smooth,zero,add,L,cp,fixed⟩,fixed,?_⟩
  intro t r hr q
  have h : χ r = 1 := χ.one_of_mem_closedBall (by simpa [mem_closedBall,Real.dist_eq,χ] using hr)
  change F t (i.tube (r,q)) = _
  rw [ev t _ (hr.trans_lt ((half_lt_self pd).trans da))]
  simp [T,h]


theorem tube_in_band {r d : ℝ} (hr : |r| ≤ d) (q : Plane) :
    i.tube (r,q) ∈ i.tube '' cellBand d := by
  obtain ⟨p,hp,hq⟩ := i.tube_cell r q
  exact ⟨(r,p),⟨abs_le.mp hr,hp⟩,hq⟩

theorem face_in_band {d : ℝ} (pd : 0 < d) :
    range i.toTestFace.map ⊆ i.tube '' cellBand d := by
  rintro _ ⟨q,rfl⟩
  simpa [tube,ray] using i.tube_in_band (r := 0) (by simpa using pd.le : |(0:ℝ)| ≤ d) q

/-- Fixed disjoint strips admitting every pair of angular velocities. -/
theorem uniform_shift_pair (o : CurvedFace) {A : Set Space} (ca : IsClosed A)
    (ai : Disjoint A (range i.toTestFace.map)) (ao : Disjoint A (range o.toTestFace.map))
    (sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    ∃ d g : ℝ, 0 < d ∧ 0 < g ∧
      Disjoint A (i.tube '' cellBand d) ∧ Disjoint A (o.tube '' cellBand g) ∧
      Disjoint (i.tube '' cellBand d) (o.tube '' cellBand g) ∧
      ∀ e f : Plane, ∃ P : AmbientShift,
        (∀ t r, |r| ≤ d/2 → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+t • e)) ∧
        (∀ t r, |r| ≤ g/2 → ∀ q, P.move t (o.tube (r,q)) = o.tube (r,q+t • f)) ∧
        (∀ t y, y ∉ (i.tube '' cellBand d) ∪ (o.tube '' cellBand g) → P.move t y = y) := by
  have co : IsClosed (range o.toTestFace.map) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨d,pd,_,sd,shift⟩ := i.uniform_translation_band (ca.union co)
    (disjoint_union_left.mpr ⟨ai,sep.symm⟩) one_pos
  have cp := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  obtain ⟨g,pg,_,sg,other⟩ := o.uniform_translation_band (ca.union cp.isClosed)
    (disjoint_union_left.mpr ⟨ao,(disjoint_union_left.mp sd).2.symm⟩) one_pos
  obtain ⟨ag,dis⟩ := disjoint_union_left.mp sg
  refine ⟨d,g,pd,pg,(disjoint_union_left.mp sd).1,ag,dis,?_⟩
  intro e f
  obtain ⟨P,fix,on⟩ := shift e
  obtain ⟨Q,out,sh⟩ := other f
  have comm := P.commute_of_separate Q fix (fun t y hy => out t y (disjoint_left.mp dis hy))
  refine ⟨P.joint Q comm,?_,?_,?_⟩
  · intro t r hr q
    change P.move t (Q.move t _) = _
    rw [out t _ (disjoint_left.mp dis (i.tube_in_band (hr.trans (half_le_self pd.le)) q)),on t r hr]
  · intro t r hr q
    change P.move t (Q.move t _) = _
    rw [comm,fix t _ (disjoint_right.mp dis (o.tube_in_band (hr.trans (half_le_self pg.le)) q)),
      sh t r hr]
  · intro t y hy
    change P.move t (Q.move t y) = _
    rw [out t y (fun h => hy (.inr h)),fix t y (fun h => hy (.inl h))]

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
